import Consensus.Statement.Cost
/-! # Honest parties that keep further duties

In the game of lists an honest key may vote twice, and then counts as faulty, and the application's test reads two
headers. A validator keeps a journal, and tests a block on its body and on the state under it. Here each call comes with
data of any type, such as bodies, and passes only if it meets the rule of the game and a further duty, which reads the
call, its data and all earlier ones. The forgers and the finder run the duty on these values as an honest party does,
so it is the price of the duty that they pay, and the test on two headers may pass every block. -/
noncomputable section
namespace Consensus.Kept
open Common Classical Finset

/-- The calls that have passed, each with its data, the newest first. -/
abbrev Moves (α : Type) := List ((Call × α) × Option Bytes)
/-- A further duty of honest parties, and the labelled data that they hash for it. -/
structure Duty (α : Type) where
  (keeps : Moves α → Call × α → Prop) (reads : Call × α → List (Bytes × Bytes))

variable {α : Type} (D : Duty α) (G : Setting) (n : ℕ) (log : Moves α)
/-- The calls of the game of lists among the moves. -/
def view : Log := log.map fun x => (x.1.1, x.2)
/-- A move passes if it meets the rule of the game and the duty. -/
def Allows (m : Call × α) : Prop := Allowed G (view log) m.1 ∧ D.keeps log m
def answer (m : Call × α) (log : Moves α) : Keyed (Option Bytes × Moves α) :=
  if Allows D G log m then do
    (m.1.shows G).forM fun k => (fun _ => ()) <$> call k
    let r ← m.1.act G
    pure (r, (m, r) :: log)
  else pure (none, log)
abbrev Adversary (α : Type) := Prog (Call × α) (fun _ => Option Bytes) Unit
def run (A : Adversary α) : Keyed (Moves α) := Prod.snd <$> A.serve (answer D G) []
def play (A : Adversary α) : Closed (Moves α) := Prod.fst <$> (run D G A).serve (store (S G) n) ([], [])
/-- All inputs that honest parties hash. -/
def inputs (log : Moves α) : List (Bytes × Bytes) := log.flatMap fun x => x.1.1.inputs ++ D.reads x.1
def finder (A : Adversary α) : Closed ((Bytes × Bytes) × (Bytes × Bytes)) := do
  let xs := inputs D (← play D G n A)
  pure (((xs ×ˢ xs).find? fun x => x.1 ≠ x.2 ∧ G.hash x.1.1 x.1.2 = G.hash x.2.1 x.2.2).getD (([], []), ([], [])))
/-- The bound of the game of lists. -/
def bound (A : Adversary α) : ℝ :=
  ∑ i ∈ range n, (S G).euf (forger (S G) n i (run D G A)) + (S G).coll (finder D G n A)

/-- An honest party kept its duty on a notarize vote for the header as a new block on its parent. -/
def Tested (h : Header) : Prop := ∃ i T j p g a r early,
  ((.vote i T j (.notarize p) g, a), r) :: early <:+ log ∧ g.block = h ∧ Link G g.parent h ∧
    D.keeps early (.vote i T j (.notarize p) g, a)
/-- Two hashed inputs, such as two bodies, have one digest. -/
def Collides : Prop := ∃ x ∈ inputs D log, ∃ y ∈ inputs D log, x ≠ y ∧ G.hash x.1 x.2 = G.hash y.1 y.2

/-- **Safety and validity under any duty.** A fork among trusted headers, evidence against an innocent member, a trusted
header other than genesis that no honest party tested, or a collision on hashed data needs a forgery under one of the n
honest keys or a collision that the finder shows. -/
def SafeAndValid : Prop := ∀ (α : Type) (D : Duty α) (G : Setting) (n : ℕ) (A : Adversary α), 2 ≤ G.length →
  chance ((fun log => Forked G (view log) ∨ Framed (view log) ∨
      (∃ h, Trusted (view log) h ∧ ¬ Did (view log) (.launch h) ∧ ¬ Tested D G log h) ∨ Collides D G log) <$>
    play D G n A) ≤ bound D G n A

/-- The duty holds a journal: a key casts no vote that conflicts with one that it has cast as this member. -/
def Duty.Journal : Prop := ∀ log i T j s g a, D.keeps log (.vote i T j s g, a) →
  ∀ s' g' e, Did (view log) (.vote i T j s' g') → ¬ Conflict e s' s
/-- All members but f list an honest key that has not leaked. -/
def Bounded (log : Log) (T : Term) : Prop :=
  #{j ∈ range T.size | ¬ ∃ i, Holds log T j i ∧ ¬ Did log (.corrupt i)} ≤ faults T.size
/-- Two accepted headers lie on no common chain, though each committee in use has at most f corrupt members. -/
def Split (log : Log) : Prop := (∀ T h, Accepted log T h → Bounded log T) ∧
  ∃ T x T' y, Accepted log T x ∧ Accepted log T' y ∧ ¬ Above G log x y ∧ ¬ Above G log y x
/-- Evidence passed against a member whose key is honest and has not leaked. -/
def Blamed (log : Log) : Prop := ∃ T j s sig s' sig' i, Did log (.accuse T j s sig s' sig') ∧ Holds log T j i ∧
  ¬ Did log (.corrupt i)

/-- **Safety in the usual form.** Let honest validators keep a journal. While each committee in use has at most f
corrupt members, all accepted headers lie on one chain, and at no time does evidence pass against a member whose key
is honest and unread, outside a forgery under one of the n honest keys or a collision. -/
def Usual : Prop := ∀ (α : Type) (D : Duty α) (G : Setting) (n : ℕ) (A : Adversary α), D.Journal → 2 ≤ G.length →
  chance ((fun log => Split G (view log) ∨ Blamed (view log)) <$> play D G n A) ≤ bound D G n A

/-- The forger asks its signer no more often than the adversary asks the honest keys for signatures. -/
def Queries : Prop := ∀ (α : Type) (D : Duty α) (G : Setting) (n i m : ℕ) (A : Adversary α) (pk : Bytes),
  A.Calls (·.1.signs) m → (forger (S G) n i (run D G A) pk).Calls Sum.isRight m

end Consensus.Kept
