import LedgerRules.SealReleaseForm
import TowerBytes.NoExtraSealRow
/-! One seal a block (block1), and the test okY. -/
namespace CompiledCircuits
open LedgerRules.ChainCircuits LedgerRules.Safe TowerProofs.SliceQuantum TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes
def sealBlock (J : Im) (p : Pre) (l t : List W4) (b : LedgerRules.Bytes) : Bool := (J.block1 p (l.map encW) (t.map encW) ⟨b.toArray⟩).run TowerProofs.GSeal.ImagePinning.gB
theorem AccN.all1 {I P Hs Lb L Ck Ck' ls ch s A} (h : AccN I P Hs L Lb Ck ls ch s A) (k : ∀ q ∈ A, Ck' q = true) : AccN I P Hs L Lb Ck' ls ch s A := by
  induction h with
  | nil => exact .nil
  | cons _ a ih => have k := List.forall_mem_append.1 k; obtain ⟨a, b⟩ := (withLane_ok ..).1 a; exact .cons (ih k.2) ((withLane_ok ..).2 ⟨checkTop_ok.2 ⟨(checkTop_ok.1 a).1, k.1⟩, b⟩)
/-- the premise of nodeX and of AccN.sealed -/
theorem AccN.one {I P Hs Lb L ls ch s A cap J p} {bl : LedgerRules.Bytes → LedgerRules.Bytes} (h : AccN I P Hs L Lb (fun q => closedTop cap (sealBlock J p) (q.1, bl q.2)) ls ch s A) : AccN I P Hs L Lb (fun q => closedTop cap (sealTop J p) (q.1, bl q.2)) ls ch s A :=
  h.all1 fun q m => Bool.and_eq_true_iff.2 ((Bool.and_eq_true_iff.1 (h.acc.node.1 q m)).imp_right fun k => (Option.any_eq_true ..).2 (((Option.any_eq_true ..).1 k).imp fun _ => .imp_right (Im.block1_B _)))
namespace Cfg
variable {τ ρ : Type} (c : Cfg) (d : AdC) (y : ByteArray) (f : ℕ → AdF) (ct : Crt) (aL : ℕ → AdL τ ρ) (pin : TowerProofs.Rows.D)
def relY : Bool := (opn y).disjSeal && c.relX d y f ct aL pin
variable {c d y f ct aL pin}
attribute [local irreducible] opn Im.okX Im.disjSeal marginsX cellsX RelSeal in
theorem relY_end (Ln) (o : c.relY d y f ct aL pin = true) : (opn y).okY f ct aL pin = true ∧ c.cellsX y d = true ∧ RelSeal τ ρ c Ln y f ct pin (EndX d (c.dcK d.μ)) :=
  have ⟨a, o⟩ := Bool.and_eq_true_iff.1 o; have ⟨b, e⟩ := Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 o).2; ⟨Bool.and_eq_true_iff.2 ⟨a, e⟩, b, relX_end Ln o⟩
end Cfg
#print axioms AccN.one
#print axioms Cfg.relY_end
end CompiledCircuits
