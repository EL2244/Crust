import Refine.MoulinHelped.Join.Base
open MoulinMajority MoulinHelped
/-! # What the game's steps that wait have in common -/
noncomputable section
namespace Refine.Helped
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {α γ : Type}

/-- The steps call for picks alone. -/
def Picky : PostCommit G α → Prop
  | .ask x k => (x matches .offsets ..) = true ∧ ∀ y, Picky (k y)
  | .send _ k => ∀ r l, Picky (k r l)
  | _ => True
/-- The steps of each short phase that waits call for picks alone. -/
def Waited (z : State G) : Prop := ∀ x ∈ z.fast.waits, ∀ r l, Picky (x.2 r l)
/-- The committee under which a session stores its share. -/
def newHome : MoulinHelped.Task G → Option ℕ | .keygen ρ | .reshare _ _ ρ => some ρ | .batch .. => none
/-- Resharing keeps the number of the key. -/
def KeepsOf (t : MoulinHelped.Task G) (key : KeyInfo) : Prop := ∀ S key₀ ρ, t = .reshare S key₀ ρ → key.keyNo = key₀.keyNo ∧ key.rho = key₀.rho ∧ key.t = key₀.t
/-- The numbers of a record that party i stores in the session with number no among those that passed their commit point. -/
def Stamp (ps : List (SessionId G × (Party G → OutputShares))) (t : MoulinHelped.Task G) (i : Party G) (no : ℕ) (key : KeyInfo) : Prop :=
  key.runNo = no ∧ no < ps.length ∧ (∀ ρ, t = .keygen ρ → key.keyNo = (ps.take no).countP (·.1.1 matches .keygen _)) ∧
    ∀ S key₀ ρ, t = .reshare S key₀ ρ → i ∈ G.members ρ
def Reports (key : KeyInfo) (k : Broadcast G → (Party G → Vals) → PostCommit G γ) : Prop := ∀ r l, ∃ k', k r l = .ask (.report key) k'
/-- Each store names a key of the new committee that meets P, a round and the report follow it, and the steps start no
online phase. Their value meets E. -/
def Tidy (t : MoulinHelped.Task G) (P : KeyInfo → Prop) (E : γ → Prop) : PostCommit G γ → Prop
  | .ask x k => (∀ key sh, x = .store key sh → newHome t = some key.committee ∧ ∀ y, ∃ m k', k y = .send m k' ∧ Reports key k' ∧
      (KeepsOf t key ∧ P key) ∧ ∀ o, cut (5912, 2608) (sh o) = sh o) ∧
      (∀ y, Tidy t P E (k y)) ∧ ∀ key A m, x ≠ .spend key A m
  | .send _ k => ∀ r l, Tidy t P E (k r l)
  | .done b => E b
  | .fail => True
/-- Only a batch ends with attempts. -/
def Poolless (t : MoulinHelped.Task G) (b : Option ReadyBatch) : Prop := newHome t ≠ none → b = none
def Tidied (ps : List (SessionId G × (Party G → OutputShares))) (z : State G) : Prop :=
  ∀ a ∈ z.runs, ∀ k ∈ a.wait, ∀ r l, Tidy a.transcript.task (Stamp ps a.transcript.task a.party a.own.1) (Poolless a.transcript.task) (k r l)
/-- The game's steps have drawn no table of streams and added nothing to outputs, the steps that wait are tidy,
and those of short phases call for picks alone. -/
def CoreBare (s : OnState G) : Prop := (s.1.2.2.1.tables = [] ∧ ∀ x ∈ s.1.2.2.1.committed, x.2 = 0) ∧
  Tidied s.1.2.2.1.committed s.1.2.2.2 ∧ Waited s.1.2.2.2
/-- The steps that link c points at past its commit point keep no batch. -/
def Unkept (c : ℕ) (s : OnState G) : Prop :=
  ∀ l n a, s.1.1.links[c]? = some l → l.runBelow = .inr n → s.1.2.2.2.runs[n]? = some a → a.result = none
/-- The move is a reply at a link past its commit point. -/
def LateReply (s : OnState G) : ByteMove G → Prop
  | .reply c .. => ∃ l e, s.1.1.links[c]? = some l ∧ l.runBelow = .inr e
  | _ => False
end Refine.Helped
