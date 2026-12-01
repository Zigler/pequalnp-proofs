import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_5621

-- An explicit exact cover of the table by 12 axis-aligned subcubes (a cube maps each coordinate to 0, 1, or 2 = free);
-- a minimum one, found by an exact cover search over the prime subcubes. Checked by evaluation.

end PEqualNP.Outside.L_lib_5621

theorem PEqualNP.Outside.L_lib_5621 : let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 12 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1189879811 : Nat) + (4084122193 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)) := by
  intro code
  refine ⟨{![2, 0, 0, 0, 0, 0], ![1, 0, 1, 1, 0, 0], ![0, 1, 2, 2, 1, 0], ![2, 1, 0, 0, 1, 2], ![1, 2, 1, 0, 1, 0], ![1, 0, 0, 1, 1, 2], ![0, 0, 2, 0, 0, 1], ![0, 1, 1, 2, 2, 1], ![1, 0, 0, 1, 2, 1], ![2, 1, 1, 1, 2, 1], ![1, 0, 2, 2, 1, 1], ![2, 0, 2, 1, 1, 1]}, by decide +kernel, ?_⟩
  decide +kernel
