import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_123365
open PEqualNP.CircuitLowerBounds

/-- 8 gates; output wire 17 (wires 0 to 4 are the rows, 5 to 9 the columns, gate t writes wire 10 + t),
replayed on the 25 inputs with one row and one column on. -/
def circ : Circuit := ⟨[⟨GateOp.and, [3, 7]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [6, 8]⟩, ⟨GateOp.and, [8, 11]⟩, ⟨GateOp.or, [10, 11]⟩, ⟨GateOp.or, [12, 14]⟩, ⟨GateOp.not, [13]⟩, ⟨GateOp.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_123365

theorem PEqualNP.Outside.L_meta_123365 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24620395 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_123365.circ, ?_, ?_, by decide, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_123365.circ]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide
