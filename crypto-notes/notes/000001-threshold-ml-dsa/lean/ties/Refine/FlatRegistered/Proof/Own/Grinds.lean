import Refine.FlatRegistered.Proof.Own.Reader
/-! # The nonce of a round over the primes, and the order of the state in their loops -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result Refine.Flat aggregate_flat_verify_registered
variable [X : Ext] {c : Ctx} {a : ℕ} {tr : Reader} {s : St c} {m : Prop}

/-- The grinding value of these rounds. -/
abbrev gR : ℕ := 0
theorem round_grind (h : Rep c a cap tr s m) : tr.grind pins.registered.level1.GRIND_ROUNDS ⦃ r tr' =>
    Agrees (Rep c a (dp + dq)) m (fun _ _ => True) r tr' ((tape c).grind gR s) ⦄ := by
  have e : pins.registered.level1.GRIND_ROUNDS.val = gR := by simp [pins.registered.level1.GRIND_ROUNDS]
  refine WP.spec_mono (grind_spec h _ (by rw [e]; decide)) ?_
  rintro ⟨r, tr'⟩ h
  dsimp only [WP.uncurry'] at h ⊢
  rw [e] at h
  exact h.mono (fun _ _ => id) fun _ _ h => h.mono le_rfl (by decide)
omit X in
theorem dp_le_cap : dp ≤ cap := by decide

omit X
/-- The state of the loops, and the place of the range in it. -/
abbrev packBound (it : Rust.Span) (x : Reader × primes.Bound) := (it, x.1, x.2.ring, x.2.digest, x.2.xs, x.2.ys)
@[inherit_doc packBound]
abbrev spanBound (x : Rust.Span × Reader × fq.F × primes.Carried × alloc.vec.Vec fq.F × alloc.vec.Vec fp.Fp) := x.1
@[inherit_doc packBound]
abbrev packDigits (it : Rust.Span) (x : Reader × primes.Carried × alloc.vec.Vec fp.Fp) := (it, x.1, x.2.1, x.2.2)
@[inherit_doc packBound]
abbrev spanDigits (x : Rust.Span × Reader × primes.Carried × alloc.vec.Vec fp.Fp) := x.1

end Refine.FlatRegistered.Code
