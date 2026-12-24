import MoulinTables.Statement.Engine.Digested
import MoulinTables.Statement.Two.Engine.Digested
import MoulinTables.Statement.Quantum
import Common.OracleGames.Proof.CountLaw
import Common.Ladder.Proof.Law

/-! # The counts of calls bar no move

Each bound has a premise that counts the calls of the adversary. A count that bars a move would leave all proofs standing. Here each program with at most `n` calls of any kind meets each count at `n`. -/
noncomputable section
namespace MoulinTables.Witness.Counts
open Common Common.KeyOnly SeedEngine Opened
variable {Q α : Type} {R : Q → Type} {o : Q → Bool} {A : Prog Q R α} {n : ℕ}

theorem law (h : Law.Calls (fun _ => true) A n) : Law.Calls o A n := by
  induction A generalizing n with
  | ret a => trivial
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨(Bool.toNat_le _).trans h.1, fun r => Law.calls_mono (ih r (h.2 r)) (Nat.sub_le_sub_left (Bool.toNat_le _) _)⟩
theorem paths (h : A.Calls (fun _ => true) n) : A.Calls o n := by
  induction A generalizing n with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨(Bool.toNat_le _).trans h.1, fun r => Ladder.calls_mono (ih r (h.2 r)) (Nat.sub_le_sub_left (Bool.toNat_le _) _)⟩

/-- **In three rounds:** over the ideal steps, on messages, on the engine and on the engine as specified. -/
theorem three (p : Profile) : (∀ A : Adversary p α, Law.Calls (fun _ => true) A n → A.Calls n n) ∧
    (∀ R (A : Wire.Player (p := p) R α), Law.Calls (fun _ => true) A n → A.Calls n n n) ∧ ∀ (F : Run.Frame p) C C',
      (∀ P : F.MailPlayer C C' α, P.Calls (fun _ => true) n → Run.Frame.MailCalls P n n n n n) ∧
      ∀ (V : Build (F.setting C C')) (P : Run.Frame.KeyedPlayer V α), P.Calls (fun _ => true) n → Run.Frame.KeyedCalls P ⟨n, n, n, n, n, n, n, n, n⟩ :=
  ⟨fun _ h => ⟨law h, law h⟩, fun _ _ h => ⟨law h, law h, law h⟩, fun _ _ _ => ⟨fun _ h => ⟨paths h, paths h, paths h, paths h, paths h⟩,
    fun _ _ h => ⟨paths h, paths h, paths h, paths h, paths h, paths h, paths h, fun o => by cases o <;> exact paths h⟩⟩⟩
/-- **In two rounds.** -/
theorem two (p : Two.Profile) : (∀ A : Two.Adversary p α, Law.Calls (fun _ => true) A n → A.Calls n n) ∧
    (∀ R (A : Two.Wire.Player (p := p) R α), Law.Calls (fun _ => true) A n → A.Calls n n n) ∧ ∀ (F : Two.Run.Frame p) C C',
      (∀ P : F.MailPlayer C C' α, P.Calls (fun _ => true) n → Two.Run.Frame.MailCalls P n n n n n) ∧
      ∀ (V : Build (F.setting C C')) (P : Two.Run.Frame.KeyedPlayer V α), P.Calls (fun _ => true) n → Two.Run.Frame.KeyedCalls P ⟨n, n, n, n, n, n, n, n, n⟩ :=
  ⟨fun _ h => ⟨law h, law h⟩, fun _ _ h => ⟨law h, law h, law h⟩, fun _ _ _ => ⟨fun _ h => ⟨paths h, paths h, paths h, paths h, paths h⟩,
    fun _ _ h => ⟨paths h, paths h, paths h, paths h, paths h, paths h, paths h, fun o => by cases o <;> exact paths h⟩⟩⟩
/-- **The count of moves in the quantum claims.** -/
theorem sends (s : Setup) (A : Unit → s.Adversary) (h : Law.Calls (fun _ => true) (A ()) n) : Sends Sum.isLeft A n := fun _ => law h

end MoulinTables.Witness.Counts
