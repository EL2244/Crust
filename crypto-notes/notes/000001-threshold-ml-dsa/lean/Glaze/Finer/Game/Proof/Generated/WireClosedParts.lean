import Glaze.Finer.Game.Statement.WiredRuns
import Glaze.Finer.Game.Proof.Generated.Top
-- A copy of `Glaze.Game.Proof.Generated.WireClosedParts` for cells of 11 bits and more signers.
/-! # Counts of calls through the service, and codes for countable types -/
noncomputable section
namespace Glaze.Game.Generated
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open Gyre.Links (Nil)
namespace WireClosed

/-! ## Counts -/
section Counts
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {o : Q → Bool} {o' : Q' → Bool}
theorem calls_closed (c : Prog Empty Nil α) (m : ℕ) : (Gyre.Links.closed c : Prog Q R α).Calls o m := by
  induction c with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact x.elim
theorem after_closed (c : Prog Empty Nil α) {f : α → Prog Q R β} {m : ℕ} (h : ∀ a, Law.Calls o (f a) m) : Law.Calls o (Gyre.Links.closed c >>= f) m :=
  Law.calls_bind.2 (Law.spends_of_calls (calls_closed c 0).law (Nat.zero_le _) fun a _ l => Law.calls_mono (h a) l)
theorem calls_serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {p : Prog Q R α} {m : ℕ} (hp : Law.Calls o p m)
    (hh : ∀ x s, (h x s).Calls o' (o x).toNat) (s : σ) : Law.Calls o' (p.serve h s) m := by
  induction p generalizing m s with
  | ret a => trivial
  | draw l k ih => exact fun b e => ih b (hp b e) s
  | ask x k ih => exact Law.calls_bind.2 (Law.spends_of_calls (hh x s).law hp.1 fun r _ l => Law.calls_mono (ih r.1 (hp.2 _) r.2) l)
variable {Γ : Setting} {π : Suite Γ.ρ} {R₀ : ℕ}
/-- The service makes the calls of the two secret keys and no others. -/
theorem calls_serving {c : Service π R₀ → Bool} (C : Finset (Party Γ.ρ)) (logs S : Prop) (z : Stock π R₀) {signer opener}
    (hs : ∀ j m, (signer j m).Calls o (c (.sign j m)).toNat) (ho : ∀ l t, (opener l t).Calls o (c (.decaps l t)).toNat) (x b) :
    (serving (Q := Q) (R := R) C logs S z signer opener x b).Calls o (c x).toNat := by
  cases x with
  | sign j m => exact .ite (.pure _ _) (hs j m).map
  | verify j m s => exact .pure _ _
  | link y => exact .pure _ _
  | decaps l t =>
    refine .ite (.pure _ _) (.map ?_)
    cases z.listed C S l t
    exacts [ho l t, .pure _ _]
end Counts

/-! ## Codes -/
instance (ρ : Row) : Countable (Body ρ) := (show Injective fun b : Body ρ => (b.digest, b.digests, b.bytes, b.part, b.tag) from
  fun ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ e => by cases e; rfl).countable
instance (ρ : Row) : Countable (Ident ρ) := (show Injective fun x : Ident ρ => (x.first, x.salt, x.k, x.u) from
  fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ e => by cases e; rfl).countable
theorem exists_code (α : Type) [Countable α] : ∃ f : α → Bytes, Injective f :=
  let ⟨f, hf⟩ := exists_injective_nat α
  ⟨fun a => List.replicate (f a) 0, fun _ _ e => hf (by simpa using congrArg List.length e)⟩
end WireClosed

end Glaze.Game.Generated
