import MoulinTables.Statement.Vault

/-! # Frazil after a late approval: the gate

The text is section 1 of proofs/one-round-on-seeds.md. A message is *announced*, so the signers run List, and in three rounds Mask, before their
applications approve it. All code of `MoulinTables` stays as it is. The *gate* is the one new part of an honest preparer. It remembers the list
that the party has joined on a coin, and holds back each request for a message with a body or a term for a key until the application has approved
the message of this list for this list. The whole message waits, with a Mask that rides on it, and nothing changes. The adversary may ask again, also with other values, or close the list.

* The adversary admits all announcements and gives all approvals, at any time. So the claims hold for each rule of an application. Since it can approve at will, the
  bounds for `released` and `signedLate` are bounds on the game with no gate. The gate makes `approved` follow.
* Digests are ideal, so an approval names the list in place of `d₁`. The gate compares messages, where the text compares their `μ`. So two messages with one `μ`
  share an approval in the text alone. This costs about `n² 2^-513` for `n` calls of the hash and is not priced, nor are the calls that form `μ` for an approval.
  Messages are the formatted `M'`, with no test on the first byte, which only helps the adversary.
* Each key has a gate of its own, so the test on `kid` is built in. A restart keeps the memory of the gate, and spends all lists.
* One approval opens all later requests on its list and never lapses. In three rounds a party answers one Mask at most before it approves.

One gate serves the ideal steps, the messages and the engine. A *door* says how it reads their moves. -/
noncomputable section
namespace LateApproval
open Common Finset Function Classical
open MoulinTables (Profile Listing Name)
variable {p : Profile} {Q α : Type} {R : Q → Type}

/-- The application of a party approves a message for a list. -/
structure Approval (p : Profile) where (party : p.Party) (list : Listing p) (msg : Bytes)
/-- The list that a party has joined on a coin, and all approvals so far. -/
structure Gate (p : Profile) where
  joined : p.Party → Name → Option (Listing p) := fun _ _ => none
  given : Set (Approval p) := ∅
namespace Gate
variable (G : Gate p)
/-- The party has joined a list on the coin `n`, and has no approval of its message for this list. -/
def Waits (j : p.Party) (n : Name) : Prop := ∃ l ∈ G.joined j n, ⟨j, l, l.msg⟩ ∉ G.given
def join : Option (p.Party × Listing p) → Gate p
  | some (j, l) => { G with joined := update G.joined j (update (G.joined j) l.coin (some l)) }
  | none => G
/-- All honest members of one set of `T` preparers have approved the message for one list on it. These are `T - f` or more parties. -/
def Approved (C : Finset p.Party) (msg : Bytes) : Prop :=
  ∃ l : Listing p, l.msg = msg ∧ l.signers ⊆ p.preparers ∧ #l.signers = p.T ∧ ∀ j ∈ l.signers \ C, ⟨j, l, msg⟩ ∈ G.given
end Gate

/-- How the gate reads the moves `Q` of a game. -/
structure Door (p : Profile) {Q : Type} (R : Q → Type) where
  /-- The move is a List that the party has answered. -/
  joins : (x : Q) → R x → Option (p.Party × Listing p)
  /-- The move asks a party for a message with a body or a term for a key, on the list of a coin. The last part is the reply to a refused move. -/
  opens : (x : Q) → Option (p.Party × Name × R x)
/-- A program that calls the hash and makes moves. -/
abbrev Mover (R : Q → Type) := Prog (Bytes ⊕ Q) (Two (fun _ => Out) R)
/-- A program that also gives approvals. -/
abbrev Announcer (p : Profile) (R : Q → Type) := Prog (Bytes ⊕ Q ⊕ Approval p) (Two (fun _ => Out) (Two R fun _ => Unit))

namespace Door
variable (d : Door p R)
/-- One call at the gate. It passes calls of the hash, notes an approval, refuses a move that waits, and passes all other moves. -/
def step : (x : Bytes ⊕ Q ⊕ Approval p) → Gate p → Mover R (Two (fun _ => Out) (Two R fun _ => Unit) x × Gate p)
  | .inl z, G => (·, G) <$> call (R := Two (fun _ => Out) R) (.inl z)
  | .inr (.inr a), G => pure ((), { G with given := insert a G.given })
  | .inr (.inl x), G => ((d.opens x).filter fun y => G.Waits y.1 y.2.1).elim
      ((fun r => (r, G.join (d.joins x r))) <$> call (R := Two (fun _ => Out) R) (.inr x)) fun y => pure (y.2.2, G)
/-- The adversary behind the gates of the honest preparers. -/
def gated (A : Announcer p R α) : Mover R (α × Gate p) := A.serve d.step {}
/-- The same, with its result alone. -/
def shut (A : Announcer p R α) : Mover R α := Prod.fst <$> d.gated A
/-- The applications that approve at the last moment, just before a request that would wait. -/
def prompt (A : Mover R α) : Announcer p R α := let ask := call (R := Two (fun _ => Out) (Two R fun _ : Approval p => Unit))
  Prod.fst <$> A.serve (σ := Gate p) (fun
    | .inl z, G => (·, G) <$> ask (.inl z)
    | .inr x, G => do
      ((d.opens x).bind fun y => (G.joined y.1 y.2.1).map fun l => (⟨y.1, l, l.msg⟩ : Approval p)).elim (pure ()) fun a => ask (.inr (.inr a))
      (fun r => (r, G.join (d.joins x r))) <$> ask (.inr (.inl x))) {}
/-- The coordinator that asks first. Where it is held back, the application approves, and it asks again. -/
def patient (A : Mover R α) : Announcer p R α := let ask := call (R := Two (fun _ => Out) (Two R fun _ : Approval p => Unit))
  Prod.fst <$> A.serve (σ := Gate p) (fun
    | .inl z, G => (·, G) <$> ask (.inl z)
    | .inr x, G => match ((d.opens x).bind fun y => (G.joined y.1 y.2.1).map fun l => (⟨y.1, l, l.msg⟩ : Approval p)).filter (· ∉ G.given) with
      | some a => do
        let _ ← ask (.inr (.inl x)); ask (.inr (.inr a))
        (fun r => (r, Gate.join { G with given := insert a G.given } (d.joins x r))) <$> ask (.inr (.inl x))
      | none => (fun r => (r, G.join (d.joins x r))) <$> ask (.inr (.inl x))) {}
end Door
/-- The applications that never approve. -/
def silent (A : Mover R α) : Announcer p R α := let ask := call (R := Two (fun _ => Out) (Two R fun _ : Approval p => Unit))
  A.via fun | .inl z => ask (.inl z) | .inr x => ask (.inr (.inl x))
/-- A class of calls, in which approvals do not count. -/
def beside (o : Bytes ⊕ Q → Bool) : Bytes ⊕ Q ⊕ Approval p → Bool | .inl z => o (.inl z) | .inr (.inl x) => o (.inr x) | .inr (.inr _) => false

/-- **The gate adds no call,** in any class and in both ways to count. So the counts in all later claims are those of the adversary, with approvals free, but for `Keys`. -/
def AddsNoCall : Prop := ∀ (p : Profile) (Q α : Type) (R : Q → Type) (d : Door p R) (A : Announcer p R α) (o : Bytes ⊕ Q → Bool) (n : ℕ),
  (Law.Calls (beside o) A n → Law.Calls o (d.shut A) n) ∧ (A.Calls (beside o) n → (d.shut A).Calls o n)
/-- **An approval at the last moment changes no run.** So each adversary and each coordinator of `MoulinTables` plays behind the gate as it does there. -/
def Transparent : Prop := ∀ (p : Profile) (Q α : Type) (R : Q → Type) (d : Door p R) (A : Mover R α), d.shut (d.prompt A) = A

/-- **A request that has waited is served after the approval,** as if it came then. No other move falls between the refusal and the approval. -/
def Resumes : Prop := ∀ (p : Profile) (Q α : Type) (R : Q → Type) (d : Door p R) (A : Mover R α), d.shut (d.patient A) = A

/-- What excuses a message at the end of a run. The notion of proofs/one-round-on-seeds.md is `signedLate`. -/
inductive Notion
  /-- A response for it has shown. This is a notion of the ideal steps alone. -/
  | released
  /-- All honest members of a list on it have sent their first bodies on one view, also a view with a false coin or number, on which nothing opens. -/
  | signedLate
  /-- All honest members of a list on it have approved it for this list, at any time, also if nobody has joined the list. -/
  | approved

end LateApproval
