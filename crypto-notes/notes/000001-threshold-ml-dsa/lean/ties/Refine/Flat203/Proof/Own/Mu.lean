import Refine.Flat203.Proof.Own.Reader
import Rust.FlatVerify203.Funs.BooleanLinked
/-! # The nonce before the points of link 1 -/
noncomputable section
namespace Refine.Flat203.Code
open Aeneas Aeneas.Std Result Refine.Flat aggregate_flat_verify_203
variable [X : Ext] {c : Ctx} {a k : ℕ} {tr : Reader} {s : St c} {m : Prop}

/-- The grinding value of this nonce. -/
abbrev gm : ℕ := 0
omit X in
theorem GM_val : boolean.linked.GRIND_MU.val = gm := by simp [global_simps]
theorem grind_m (h : Rep c a k tr s m) : tr.grind_subfield boolean.linked.GRIND_MU ⦃ r tr' =>
    Agrees (Rep c a (afterSub k)) m (fun _ _ => True) r tr' ((tape c).grindSub gm s) ⦄ :=
  GM_val ▸ grind_subfield_spec h _ (by rw [GM_val]; decide)

end Refine.Flat203.Code
