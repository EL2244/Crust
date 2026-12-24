import Nunatak.Band.Statement.Protocol
import Common.Tools.Calls
/-! # The online forger starts at most one attempt for each signing request

The simulator asks the online game for an attempt only when an honest signer takes a message, and then once. Every other
step of the simulator calls the world, reads or fills the table of `G`, or draws values, which start no attempt. -/
noncomputable section
namespace Nunatak.Band.Protocol
open Classical Common
open Nunatak.Protocol (Party Roles Signer lackedBy roleOf pieceOf Corruption ModPair)

section
variable {W : World} {M : Mac}

/-- A program of the world, run by the online forger, starts no attempt. -/
theorem calls_lift {α : Type} (p : W.Prog α) (m : ℕ) : (lift W p).Calls Sum.isRight m := by
  have h := Prog.Calls.via (o := fun _ : W.Q => false) (o' := (Sum.isRight : W.Q ⊕ Band.Ask → Bool)) (k := 0)
    (g := fun y => call (R := Two W.R fun _ => Shown) (Sum.inl y)) (fun _ => Prog.Calls.call_zero rfl _)
    (Prog.Calls.none p 0)
  exact h.mono (Nat.zero_le _)

/-- A read of the table of `G` starts no attempt. -/
theorem calls_lookup (T : Table) (x : Point) (m : ℕ) :
    (lookup T x : Online W (Offsets × Table)).Calls Sum.isRight m := by
  unfold lookup
  split
  · exact Prog.Calls.pure _ _
  · exact Prog.Calls.map (Prog.Calls.sample _ _)

theorem calls_bind0 {α β : Type} {p : Online W α} {f : α → Online W β} {m : ℕ}
    (hp : p.Calls Sum.isRight 0) (hf : ∀ x, (f x).Calls Sum.isRight m) :
    (p >>= f).Calls Sum.isRight m := Prog.Calls.bind_le hp hf (by omega)

theorem calls_bind1 {α β : Type} {p : Online W α} {f : α → Online W β}
    (hp : p.Calls Sum.isRight 1) (hf : ∀ x, (f x).Calls Sum.isRight 0) :
    (p >>= f).Calls Sum.isRight 1 := Prog.Calls.bind_le hp hf (by omega)

theorem calls_ask_one (x : Band.Ask) :
    (call (R := Two W.R fun _ => Shown) (Sum.inr x) : Online W Shown).Calls Sum.isRight 1 :=
  Prog.Calls.call_one _

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option maxRecDepth 8000 in
/-- Each step of the simulator starts at most one online attempt for a signing request, and none for another ask. -/
theorem simulator_calls (c : Corruption) (a : Rho × Mat) (tv : Vec 6 Fq) (named : Party → ModPair) (x : W.Q ⊕ Ask M)
    (z : SimState M) : (simulator W c a tv named x z).Calls Sum.isRight
      (1 * (Sum.elim (fun _ => false) Ask.isRequest x).toNat) := by
  rcases x with y | x
  · exact Prog.Calls.map (Prog.Calls.call_zero rfl _)
  cases x <;> simp only [simulator, Sum.elim_inr, Ask.isRequest, Bool.toNat_true, Bool.toNat_false, mul_one, mul_zero]
  all_goals repeat' (first
      | split
      | exact Prog.Calls.pure _ _
      | exact calls_lift _ _
      | exact calls_lookup _ _ _
      | refine calls_bind1 (calls_ask_one _) fun _ => ?_
      | refine calls_bind0 (Prog.Calls.sample _ _) fun _ => ?_
      | refine calls_bind0 (calls_lift _ _) fun _ => ?_
      | refine calls_bind0 (calls_lookup _ _ _) fun _ => ?_
      | refine calls_bind0 (Prog.Calls.ite (calls_lookup _ _ _) (Prog.Calls.pure _ _)) fun _ => ?_
      | refine calls_bind0 (Prog.Calls.pure _ _) fun _ => ?_
      | refine Prog.Calls.map ?_)

/-- A lazily drawn function calls nothing. -/
theorem calls_lazyAt {Q P : Type} {R : Q → Type} {o : Q → Bool} (D : P → Option Word) (p : P) (m : ℕ) :
    (lazyAt (R := R) D p).Calls o m := by
  unfold lazyAt
  split
  · exact Prog.Calls.pure _ _
  · exact Prog.Calls.map (Prog.Calls.sample _ _)

theorem calls_bind_zero {Q α β : Type} {R : Q → Type} {o : Q → Bool} {p : Prog Q R α} {f : α → Prog Q R β} {m : ℕ}
    (hp : p.Calls o 0) (hf : ∀ x, (f x).Calls o m) : (p >>= f).Calls o m := Prog.Calls.bind_le hp hf (by omega)

/-- The keys and words call nothing. -/
theorem calls_valuesAt {Q P : Type} {R : Q → Type} {o : Q → Bool} (r : DealerRequest) (point : Fin 4 → Places → P)
    (D : P → Option Word) (m : ℕ) : (valuesAt (R := R) r point D).Calls o m := by
  unfold valuesAt
  refine calls_bind_zero (calls_lazyAt _ _ 0) fun _ => calls_bind_zero (calls_lazyAt _ _ 0) fun _ => ?_
  dsimp only
  split
  · exact calls_bind_zero (calls_lazyAt _ _ 0) fun _ => calls_bind_zero (calls_lazyAt _ _ 0) fun _ => Prog.Calls.pure _ _
  · exact Prog.Calls.pure _ _

/-- What the reduction draws after an answer calls nothing. -/
theorem calls_drawn {Q : Type} {R : Q → Type} {o : Q → Bool} (r : Option DealerRequest) (D : RequestPoint → Option Word)
    (m : ℕ) : (r.elim (pure (none, D)) fun r => valuesAt (R := R) r (fun k π => (k, r.signer, r.attempt, r.ct, π)) D).Calls
      o m := by
  cases r with
  | none => exact Prog.Calls.pure _ _
  | some r => rw [Option.elim_some]; exact calls_valuesAt _ _ _ _

/-- The reduction passes each ask on once. -/
theorem answers_calls {Q : Type} {R : Q → Type} (o : Q ⊕ Ask M → Bool) (x : Q ⊕ Ask M) (D : RequestPoint → Option Word) :
    (answers (R := R) x D).Calls o (1 * (o x).toNat) := by
  rcases x with y | x
  · simp only [answers, one_mul]
    exact Prog.Calls.map (Prog.Calls.call (o := o) (.inl y))
  · simp only [answers, one_mul]
    exact Prog.Calls.bind_le (b := 0) (Prog.Calls.call (o := o) (.inr x))
      (fun _ => calls_bind_zero (calls_drawn _ _ 0) fun _ => Prog.Calls.pure _ _) le_rfl

/-- With the dealer's keys and words drawn, the forger makes as many calls of each class as before. -/
theorem answered_calls {Q α : Type} {R : Q → Type} {o : Q ⊕ Ask M → Bool} {p : Prog (Q ⊕ Ask M) (Two R Ask.Full) α} {N : ℕ}
    (hp : p.Calls o N) : (answered p).Calls o N := by
  have h := Prog.Calls.serve (k := 1) (fun x s => answers_calls (R := R) o x s) hp fun _ => none
  rw [one_mul] at h
  exact Prog.Calls.map h

/-- **The online forger starts at most one attempt for each signing request.** -/
theorem attemptsBounded : AttemptsBounded := by
  intro W M c N n B hB pk
  refine calls_bind0 (calls_lift _ _) fun r => ?_
  obtain ⟨named, x⟩ := r
  refine Prog.Calls.map ?_
  have h := Prog.Calls.serve (o := Sum.elim (fun _ => false) Ask.isRequest) (o' := (Sum.isRight : W.Q ⊕ Band.Ask → Bool))
    (k := 1) (fun x s => simulator_calls c pk.1 pk.2 named x s) (answered_calls (hB x).1)
    (⟨⟨fun _ => none, [], []⟩, fun _ => none⟩ : SimState M)
  simpa using h
end
end Nunatak.Band.Protocol
