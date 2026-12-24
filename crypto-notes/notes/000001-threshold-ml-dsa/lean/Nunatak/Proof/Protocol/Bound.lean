import Nunatak.Statement.Protocol
import Common.Tools.Calls
/-! # The online forger starts at most one attempt for each signing request

The simulator asks the online game for an attempt only when an honest signer takes a message, and then once. Every other
step of the simulator calls the world or asks for a nonce or an opening, which start no attempt. -/
noncomputable section
namespace Nunatak.Protocol
variable [EarlyRule]
set_option linter.unusedSectionVars false
open Classical Common

section
variable {W : World} {M : EtaMac}

/-- The mark of the calls that start an attempt in the online game. -/
abbrev startsAttempt : W.Q ⊕ Nunatak.Ask → Bool := Sum.elim (fun _ => false) Nunatak.Ask.isAttempt

theorem calls_lift {α : Type} (p : W.Prog α) (m : ℕ) : (lift W p).Calls (startsAttempt (W := W)) m := by
  have h := Prog.Calls.via (o := fun _ : W.Q => false) (o' := startsAttempt (W := W)) (k := 0)
    (g := fun y => call (R := Two W.R Nunatak.Ask.Reply) (Sum.inl y)) (fun _ => Prog.Calls.call_zero rfl _)
    (Prog.Calls.none p 0)
  exact h.mono (Nat.zero_le _)

theorem calls_bind0 {α β : Type} {p : Online W α} {f : α → Online W β} {m : ℕ}
    (hp : p.Calls (startsAttempt (W := W)) 0) (hf : ∀ x, (f x).Calls (startsAttempt (W := W)) m) :
    (p >>= f).Calls (startsAttempt (W := W)) m := Prog.Calls.bind_le hp hf (by omega)

theorem calls_bind1 {α β : Type} {p : Online W α} {f : α → Online W β}
    (hp : p.Calls (startsAttempt (W := W)) 1) (hf : ∀ x, (f x).Calls (startsAttempt (W := W)) 0) :
    (p >>= f).Calls (startsAttempt (W := W)) 1 := Prog.Calls.bind_le hp hf (by omega)

theorem calls_ask (x : Nunatak.Ask) (m : ℕ) (h : x.isAttempt = false) :
    (askOnline W x).Calls (startsAttempt (W := W)) m :=
  Prog.Calls.call_zero (Q := W.Q ⊕ Nunatak.Ask) (R := Two W.R Nunatak.Ask.Reply) (x := Sum.inr x) h m

theorem calls_ask_one (x : Nunatak.Ask) : (askOnline W x).Calls (startsAttempt (W := W)) 1 := Prog.Calls.call_one _

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- Each step of the simulator starts at most one online attempt for a signing request, and none for another ask. -/
theorem simulator_calls (c : Corruption) (a : Rho × Mat) (tv : Vec 6 Fq) (named : Party → ModPair) (x : W.Q ⊕ Ask M)
    (z : SimState M) : (simulator W c a tv named x z).Calls (startsAttempt (W := W))
      (1 * (Sum.elim (fun _ => false) Ask.isRequest x).toNat) := by
  rcases x with y | x
  · exact Prog.Calls.map (Prog.Calls.call_zero rfl _)
  cases x <;> simp only [simulator, Sum.elim_inr, Ask.isRequest, Bool.toNat_true, Bool.toNat_false, mul_one, mul_zero]
  case batch => exact calls_bind0 (Prog.Calls.sample _ _) fun _ => Prog.Calls.pure _ _
  case nonce =>
    split
    · exact Prog.Calls.pure _ _
    · exact calls_bind0 (calls_ask _ _ rfl) fun _ => Prog.Calls.pure _ _
  all_goals repeat' (first
      | split
      | exact Prog.Calls.pure _ _
      | exact calls_lift _ _
      | refine calls_bind1 (calls_ask_one (Nunatak.Ask.attempt _ _ _)) fun _ => ?_
      | refine calls_bind0 (Prog.Calls.sample _ _) fun _ => ?_
      | refine calls_bind0 (calls_lift _ _) fun _ => ?_
      | refine calls_bind0 (calls_ask (Nunatak.Ask.nonce _ _) _ rfl) fun _ => ?_
      | refine calls_bind0 (calls_ask (Nunatak.Ask.reveal _) _ rfl) fun _ => ?_
      | refine calls_bind0 (Prog.Calls.pure _ _) fun _ => ?_
      | refine Prog.Calls.map ?_)

/-- **The online forger starts at most one attempt for each signing request.** -/
theorem attemptsBounded : AttemptsBounded := by
  intro _ W M c N B hB pk
  refine calls_bind0 (calls_lift _ _) fun r => ?_
  obtain ⟨named, x⟩ := r
  refine Prog.Calls.map ?_
  have h := Prog.Calls.serve (o := Sum.elim (fun _ => false) Ask.isRequest) (o' := startsAttempt (W := W)) (k := 1)
    (fun x s => simulator_calls c pk.1 pk.2 named x s) (hB x) (⟨⟨[], [], [], []⟩, fun _ => none, fun _ => none, 0⟩ : SimState M)
  simpa using h
end
end Nunatak.Protocol
