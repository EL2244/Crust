import Moulin.ValDef
namespace Threshold.Moulin.Val
open E2E hiding Vec Head
open Lean.Grind Fields MM MM.Pg Threshold.JPf

/-- The runs of the engine: key generations; no batch without packing is admitted. -/
def KB (R : Par) : Prop := R.kind = .keygen ∨ (R.kind = .batch ∧ R.kap = 0)
theorem KB.key {R : Par} (h : KB R) (ok : R.Ok) : R.kind = .keygen := h.elim id fun b => absurd b.2 (ok.K_ok b.1).2
/-- cnt relations from t on with m products each, from product p on (after the squares). -/
def Seg (R : Par) (t p cnt m : Nat) : Prop := ∀ cs s j, j < cnt → relAt s R cs (t + j) =
  lsum (List.range m) (fun k => (prodAt s R cs (p + m * j + k)).1 * (prodAt s R cs (p + m * j + k)).2) + linAt s R cs (t + j)
end Threshold.Moulin.Val
