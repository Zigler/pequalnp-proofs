import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115844

/-- `IsPair p q e`: the number `e` is the index of the edge {p, q} of the complete graph (p and q are
different; the edge {i, j} with i < j has the index j * (j - 1) / 2 + i). -/
abbrev IsPair (p q e : ℕ) : Prop :=
  (p < q ∧ e = q * (q - 1) / 2 + p) ∨ (q < p ∧ e = p * (p - 1) / 2 + q)

/-- The claw with center `p` and leaves `q`, `r`, `s`: the graph whose edges are {p, q}, {p, r}, {p, s}. -/
def claw (v p q r s : ℕ) (e : Fin (v * (v - 1) / 2)) : Bool :=
  decide (IsPair p q e.val ∨ IsPair p r e.val ∨ IsPair p s e.val)

-- BEGIN idx_lt
theorem idx_lt (i j v : ℕ) (hij : i < j) (hjv : j < v) :
    j * (j - 1) / 2 + i < v * (v - 1) / 2 := by
  have h1 : (j + 1) * j = j * (j - 1) + 2 * j := by
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  have h2 : (j + 1) * j ≤ v * (v - 1) := Nat.mul_le_mul (by omega) (by omega)
  omega
-- END idx_lt

-- BEGIN idx_inj
/-- The triangular step: for `i < j < j'` the index of the pair {i, j} is below the first index of `j'`
(the fact of `idx_lt` with `v = j'`, proved here again so that `idx_inj` stands on its own). -/
theorem idx_inj_lt (i j j' : ℕ) (hij : i < j) (hjj : j < j') :
    j * (j - 1) / 2 + i < j' * (j' - 1) / 2 := by
  have h1 : (j + 1) * j = j * (j - 1) + 2 * j := by
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  have h2 : (j + 1) * j ≤ j' * (j' - 1) := Nat.mul_le_mul (by omega) (by omega)
  omega

theorem idx_inj (i j i' j' : ℕ) (hij : i < j) (hij' : i' < j')
    (h : j * (j - 1) / 2 + i = j' * (j' - 1) / 2 + i') : i = i' ∧ j = j' := by
  rcases lt_trichotomy j j' with hlt | heq | hgt
  · have := idx_inj_lt i j j' hij hlt
    omega
  · subst heq
    omega
  · have := idx_inj_lt i' j' j hij' hgt
    omega
-- END idx_inj

-- BEGIN decode
theorem decode (v : ℕ) (y : Fin (v * (v - 1) / 2) → Bool) (hy : (List.ofFn y).count true = 3)
    (a b c : ℕ) (hab : a < b) (hbc : b < c) (hcv : c < v)
    (h1 : ∀ e : Fin (v * (v - 1) / 2), e.val = b * (b - 1) / 2 + a → y e = true)
    (h2 : ∀ e : Fin (v * (v - 1) / 2), e.val = c * (c - 1) / 2 + a → y e = true)
    (h3 : ∀ e : Fin (v * (v - 1) / 2), e.val = c * (c - 1) / 2 + b → y e = true)
    (e : Fin (v * (v - 1) / 2)) (he : y e = true) :
    e.val = b * (b - 1) / 2 + a ∨ e.val = c * (c - 1) / 2 + a ∨ e.val = c * (c - 1) / 2 + b := by
  -- the three triangle indices are in range
  have hab' := idx_lt a b v hab (by omega)
  have hac' := idx_lt a c v (by omega) hcv
  have hbc' := idx_lt b c v hbc hcv
  -- y is true at each of them
  have y1 : y ⟨_, hab'⟩ = true := h1 ⟨_, hab'⟩ rfl
  have y2 : y ⟨_, hac'⟩ = true := h2 ⟨_, hac'⟩ rfl
  have y3 : y ⟨_, hbc'⟩ = true := h3 ⟨_, hbc'⟩ rfl
  -- and they are pairwise different (the index map is injective on pairs i < j)
  have d12 : (⟨_, hab'⟩ : Fin (v * (v - 1) / 2)) ≠ ⟨_, hac'⟩ := fun h => by
    have := (idx_inj a b a c hab (by omega) (congrArg Fin.val h)).2
    omega
  have d13 : (⟨_, hab'⟩ : Fin (v * (v - 1) / 2)) ≠ ⟨_, hbc'⟩ := fun h => by
    have := (idx_inj a b b c hab hbc (congrArg Fin.val h)).1
    omega
  have d23 : (⟨_, hac'⟩ : Fin (v * (v - 1) / 2)) ≠ ⟨_, hbc'⟩ := fun h => by
    have := (idx_inj a c b c (by omega) hbc (congrArg Fin.val h)).1
    omega
  -- the count of true values is the card of the set of true indices
  rw [List.count_ofFn] at hy
  have hsub : ({⟨_, hab'⟩, ⟨_, hac'⟩, ⟨_, hbc'⟩} : Finset (Fin (v * (v - 1) / 2))) ⊆
      Finset.univ.filter (fun i => y i = true) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, y1⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, y2⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, y3⟩
  have hcard : ({⟨_, hab'⟩, ⟨_, hac'⟩, ⟨_, hbc'⟩} : Finset (Fin (v * (v - 1) / 2))).card = 3 :=
    Finset.card_eq_three.mpr ⟨_, _, _, d12, d13, d23, rfl⟩
  -- a subset of card 3 of a set of card 3 is the whole set
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hy, hcard])
  have hmem : e ∈ Finset.univ.filter (fun i => y i = true) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
  rw [← heq] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h | h
  · exact Or.inl (congrArg Fin.val h)
  · exact Or.inr (Or.inl (congrArg Fin.val h))
  · exact Or.inr (Or.inr (congrArg Fin.val h))
-- END decode

-- BEGIN fourth
theorem fourth (v a b c : ℕ) (hv : 4 ≤ v) : ∃ d, d < v ∧ d ≠ a ∧ d ≠ b ∧ d ≠ c := by
  by_cases h0 : 0 ≠ a ∧ 0 ≠ b ∧ 0 ≠ c
  · exact ⟨0, by omega, h0⟩
  by_cases h1 : 1 ≠ a ∧ 1 ≠ b ∧ 1 ≠ c
  · exact ⟨1, by omega, h1⟩
  by_cases h2 : 2 ≠ a ∧ 2 ≠ b ∧ 2 ≠ c
  · exact ⟨2, by omega, h2⟩
  exact ⟨3, by omega, by omega, by omega, by omega⟩
-- END fourth

-- BEGIN claw_count
theorem claw_count (v p q r s : ℕ) (hp : p < v) (hq : q < v) (hr : r < v) (hs : s < v)
    (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) :
    (List.ofFn (claw v p q r s)).count true = 3 := by
  rw [List.count_ofFn]
  -- for a leaf t, the edge {p, t} has exactly one index u
  have key : ∀ t, t < v → p ≠ t → ∃ u : Fin (v * (v - 1) / 2),
      ∀ e : Fin (v * (v - 1) / 2), IsPair p t e.val ↔ e = u := by
    intro t ht hpt
    rcases Nat.lt_or_gt_of_ne hpt with h | h
    · refine ⟨⟨t * (t - 1) / 2 + p, idx_lt p t v h ht⟩, fun e => ?_⟩
      rw [Fin.ext_iff]
      constructor
      · rintro (⟨-, h'⟩ | ⟨h', -⟩)
        · exact h'
        · omega
      · intro h'
        exact Or.inl ⟨h, h'⟩
    · refine ⟨⟨p * (p - 1) / 2 + t, idx_lt t p v h hp⟩, fun e => ?_⟩
      rw [Fin.ext_iff]
      constructor
      · rintro (⟨h', -⟩ | ⟨-, h'⟩)
        · omega
        · exact h'
      · intro h'
        exact Or.inr ⟨h, h'⟩
  -- the edges {p, t} and {p, t'} with t, t' different never share an index
  have pair_ne : ∀ t t' : ℕ, t ≠ t' → ∀ x : ℕ, IsPair p t x → IsPair p t' x → False := by
    intro t t' htt x ht ht'
    rcases ht with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases ht' with ⟨a2, b2⟩ | ⟨a2, b2⟩ <;>
      (have := idx_inj _ _ _ _ a1 a2 (b1.symm.trans b2); omega)
  obtain ⟨u1, hu1⟩ := key q hq hpq
  obtain ⟨u2, hu2⟩ := key r hr hpr
  obtain ⟨u3, hu3⟩ := key s hs hps
  have d12 : u1 ≠ u2 := fun h => pair_ne q r hqr u1.val ((hu1 u1).mpr rfl) ((hu2 u1).mpr h)
  have d13 : u1 ≠ u3 := fun h => pair_ne q s hqs u1.val ((hu1 u1).mpr rfl) ((hu3 u1).mpr h)
  have d23 : u2 ≠ u3 := fun h => pair_ne r s hrs u2.val ((hu2 u2).mpr rfl) ((hu3 u2).mpr h)
  refine Finset.card_eq_three.mpr ⟨u1, u2, u3, d12, d13, d23, ?_⟩
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, claw, decide_eq_true_eq,
    Finset.mem_insert, Finset.mem_singleton, hu1, hu2, hu3]
-- END claw_count

-- BEGIN claw_notri
theorem claw_notri (v p q r s i j k : ℕ) (hij : i < j) (hjk : j < k) (hkv : k < v)
    (h1 : ∀ e : Fin (v * (v - 1) / 2), e.val = j * (j - 1) / 2 + i → claw v p q r s e = true)
    (h2 : ∀ e : Fin (v * (v - 1) / 2), e.val = k * (k - 1) / 2 + i → claw v p q r s e = true)
    (h3 : ∀ e : Fin (v * (v - 1) / 2), e.val = k * (k - 1) / 2 + j → claw v p q r s e = true) :
    False := by
  -- every edge of the claw contains its center p
  have mem : ∀ t a b : ℕ, a < b → IsPair p t (b * (b - 1) / 2 + a) → p = a ∨ p = b := by
    intro t a b hab hp
    rcases hp with ⟨g1, g2⟩ | ⟨g1, g2⟩
    · have hh := idx_inj p t a b g1 hab g2.symm
      omega
    · have hh := idx_inj t p a b g1 hab g2.symm
      omega
  -- the three triangle edges are edges of the claw
  have c1 := h1 ⟨j * (j - 1) / 2 + i, idx_lt i j v hij (by omega)⟩ rfl
  have c2 := h2 ⟨k * (k - 1) / 2 + i, idx_lt i k v (by omega) hkv⟩ rfl
  have c3 := h3 ⟨k * (k - 1) / 2 + j, idx_lt j k v hjk hkv⟩ rfl
  simp only [claw, decide_eq_true_eq] at c1 c2 c3
  have m1 : p = i ∨ p = j := by
    rcases c1 with h | h | h <;> exact mem _ _ _ hij h
  have m2 : p = i ∨ p = k := by
    rcases c2 with h | h | h <;> exact mem _ _ _ (by omega) h
  have m3 : p = j ∨ p = k := by
    rcases c3 with h | h | h <;> exact mem _ _ _ hjk h
  -- no vertex lies on all three edges of a triangle
  clear c1 c2 c3 mem
  omega
-- END claw_notri

end PEqualNP.Outside.L_meta_115844

theorem PEqualNP.Outside.L_meta_115844 :
  ∀ v : ℕ, 4 ≤ v → ∀ A : Finset (Fin (v * (v - 1) / 2) → Bool),
    (∀ x : Fin (v * (v - 1) / 2) → Bool, x ∈ A ↔
      (3 < (List.ofFn x).count true ∨
        ((List.ofFn x).count true = 3 ∧
          ∃ i j k : Fin v, i < j ∧ j < k ∧
            (∀ e : Fin (v * (v - 1) / 2), e.val = j.val * (j.val - 1) / 2 + i.val → x e = true) ∧
            (∀ e : Fin (v * (v - 1) / 2), e.val = k.val * (k.val - 1) / 2 + i.val → x e = true) ∧
            (∀ e : Fin (v * (v - 1) / 2), e.val = k.val * (k.val - 1) / 2 + j.val → x e = true)))) →
    ∀ y ∈ A, (List.ofFn y).count true = 3 →
      ∀ S T : Finset (Fin (v * (v - 1) / 2) → Bool),
        ((∃ i : Fin (v * (v - 1) / 2), y i = true ∧ S = Finset.univ.filter fun x : Fin (v * (v - 1) / 2) → Bool => x i = true) ∨
         (∃ j : Fin (v * (v - 1) / 2), j.val + 1 ≤ (List.ofFn y).count true ∧
           S = Finset.univ.filter fun x : Fin (v * (v - 1) / 2) → Bool => j.val + 1 ≤ (List.ofFn x).count true)) →
        ((∃ i : Fin (v * (v - 1) / 2), y i = true ∧ T = Finset.univ.filter fun x : Fin (v * (v - 1) / 2) → Bool => x i = true) ∨
         (∃ j : Fin (v * (v - 1) / 2), j.val + 1 ≤ (List.ofFn y).count true ∧
           T = Finset.univ.filter fun x : Fin (v * (v - 1) / 2) → Bool => j.val + 1 ≤ (List.ofFn x).count true)) →
        ((S \ A) ∩ (T \ A)).Nonempty := by
  intro v hv A hA y hyA hy3 S T hS hT
  obtain hgt | ⟨-, i, j, k, hij, hjk, h1, h2, h3⟩ := (hA y).mp hyA
  · omega
  have ha : i.val < v := i.isLt
  have hb : j.val < v := j.isLt
  have hc : k.val < v := k.isLt
  have hab : i.val < j.val := hij
  have hbc : j.val < k.val := hjk
  have hdec := PEqualNP.Outside.L_meta_115844.decode v y hy3 i.val j.val k.val hab hbc hc h1 h2 h3
  obtain ⟨d, hdv, hda, hdb, hdc⟩ := PEqualNP.Outside.L_meta_115844.fourth v i.val j.val k.val hv
  -- a claw with four different vertices has three edges and is not in A
  have hcount : ∀ p q r s : ℕ, p < v → q < v → r < v → s < v → p ≠ q → p ≠ r → p ≠ s → q ≠ r →
      q ≠ s → r ≠ s → (List.ofFn (PEqualNP.Outside.L_meta_115844.claw v p q r s)).count true = 3 :=
    PEqualNP.Outside.L_meta_115844.claw_count v
  have hnot : ∀ p q r s : ℕ, p < v → q < v → r < v → s < v → p ≠ q → p ≠ r → p ≠ s → q ≠ r →
      q ≠ s → r ≠ s → PEqualNP.Outside.L_meta_115844.claw v p q r s ∉ A := by
    intro p q r s hp hq hr hs hpq hpr hps hqr hqs hrs hx
    obtain hgt | ⟨-, i', j', k', hij', hjk', g1, g2, g3⟩ := (hA _).mp hx
    · rw [hcount p q r s hp hq hr hs hpq hpr hps hqr hqs hrs] at hgt
      omega
    · exact PEqualNP.Outside.L_meta_115844.claw_notri v p q r s i'.val j'.val k'.val hij' hjk' k'.isLt
        g1 g2 g3
  -- the three claws at the vertices of the triangle of y
  have hXa := hnot i.val j.val k.val d ha hb hc hdv (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  have hXb := hnot j.val i.val k.val d hb ha hc hdv (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  have hXc := hnot k.val i.val j.val d hc ha hb hdv (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  have cXa := hcount i.val j.val k.val d ha hb hc hdv (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  have cXb := hcount j.val i.val k.val d hb ha hc hdv (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  have cXc := hcount k.val i.val j.val d hc ha hb hdv (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  -- every generator holds two of the three claws
  have hgen : ∀ G : Finset (Fin (v * (v - 1) / 2) → Bool),
      ((∃ i : Fin (v * (v - 1) / 2), y i = true ∧
          G = Finset.univ.filter fun x : Fin (v * (v - 1) / 2) → Bool => x i = true) ∨
        (∃ j : Fin (v * (v - 1) / 2), j.val + 1 ≤ (List.ofFn y).count true ∧
          G = Finset.univ.filter fun x : Fin (v * (v - 1) / 2) → Bool =>
            j.val + 1 ≤ (List.ofFn x).count true)) →
      (PEqualNP.Outside.L_meta_115844.claw v i.val j.val k.val d ∈ G ∧
          PEqualNP.Outside.L_meta_115844.claw v j.val i.val k.val d ∈ G) ∨
        (PEqualNP.Outside.L_meta_115844.claw v i.val j.val k.val d ∈ G ∧
          PEqualNP.Outside.L_meta_115844.claw v k.val i.val j.val d ∈ G) ∨
        (PEqualNP.Outside.L_meta_115844.claw v j.val i.val k.val d ∈ G ∧
          PEqualNP.Outside.L_meta_115844.claw v k.val i.val j.val d ∈ G) := by
    intro G hG
    rcases hG with ⟨e, he, rfl⟩ | ⟨t, ht, rfl⟩
    · have hac : i.val < k.val := by omega
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, PEqualNP.Outside.L_meta_115844.claw,
        decide_eq_true_eq]
      rcases hdec e he with h | h | h
      · exact Or.inl ⟨Or.inl (Or.inl ⟨hab, h⟩), Or.inl (Or.inr ⟨hab, h⟩)⟩
      · exact Or.inr (Or.inl ⟨Or.inr (Or.inl (Or.inl ⟨hac, h⟩)), Or.inl (Or.inr ⟨hac, h⟩)⟩)
      · exact Or.inr (Or.inr ⟨Or.inr (Or.inl (Or.inl ⟨hbc, h⟩)), Or.inr (Or.inl (Or.inr ⟨hbc, h⟩))⟩)
    · left
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [cXa, cXb]
      omega
  have hfin : ∀ X : Fin (v * (v - 1) / 2) → Bool, X ∈ S → X ∈ T → X ∉ A → ((S \ A) ∩ (T \ A)).Nonempty :=
    fun X hXS hXT hXA => ⟨X, Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hXS, hXA⟩,
      Finset.mem_sdiff.mpr ⟨hXT, hXA⟩⟩⟩
  rcases hgen S hS with ⟨s1, s2⟩ | ⟨s1, s2⟩ | ⟨s1, s2⟩ <;>
    rcases hgen T hT with ⟨t1, t2⟩ | ⟨t1, t2⟩ | ⟨t1, t2⟩
  · exact hfin _ s1 t1 hXa
  · exact hfin _ s1 t1 hXa
  · exact hfin _ s2 t1 hXb
  · exact hfin _ s1 t1 hXa
  · exact hfin _ s1 t1 hXa
  · exact hfin _ s2 t2 hXc
  · exact hfin _ s1 t2 hXb
  · exact hfin _ s2 t2 hXc
  · exact hfin _ s1 t1 hXb
