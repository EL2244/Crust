import Moulin.Proof.Majority.Link.ComCoin
import Moulin.Proof.Signer.U.GSpec
import MoulinUnaided.Whole.Commit.Check
/-! # Complete attempts, and a layer that holds back the first honest party's last turn

The game after the final check and its list stay as before. Only the win changes: it marks each listed attempt anew
from the final state and counts exactly the complete attempts. An attempt is complete if the first honest party (i_0)
has a pick for it, the committee's online rounds 1, 2 and 3 went out on the first honest party's digests, and each
honest party has taken a reply to online round 3 on the first honest party's digest of that round. The replies may
differ. The layer `defer` stands in front of the game with the ideal preprocessing F_prep and holds back the first
honest party's turn on the reply to online round 3. -/
open MoulinUnaided.Whole.CheckLayer MoulinUnaided.Whole.PadLayer
noncomputable section
namespace MoulinUnaided.Whole.StrongWin
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Proof.FirmUp (Book Plea Entry)
open Common (Layer Nothing)
open Moulin.Proof.Box (X)
variable {G : Setup} {α ι Y : Type}

/-- Party `j` has a request in run `r` whose digest is the digest `L` followed by some reply to online round 3. So `j` has
taken a reply to online round 3 on `L`. -/
def Began (s : Box.State G) (r : ℕ) (L : Seen G) (j : Party G) : Prop :=
  ∃ b ∈ s.requests, b.party = j ∧ b.run = r ∧ ∃ y, b.seen = .four y :: L
/-- The attempt `e` of the first honest party's request `a` is complete. That party has a pick for `e.i` and has taken a
reply to online round 3 on `L`, and online rounds 1, 2 and 3 went out on the digests `a.start`, `L.tail` and `L`. Each
honest party of `u.parties` has also taken a reply to online round 3 on `L`. -/
def Complete (s : Box.State G) (e : Entry) : Prop := ∃ u a y L, s.led e.c = some (u, a) ∧ (a.picks e.i).isSome ∧
  a.seen = .four y :: L ∧ s.Tagged u.parties a.run a.start ∧ s.Tagged u.parties a.run L.tail ∧ s.Tagged u.parties a.run L ∧
  ∀ j ∈ u.parties \ G.C, Began s a.run L j
/-- The list `l` with the complete attempts marked as counted and every other attempt unmarked. -/
def marked (s : Box.State G) (l : Book) : Book := l.map fun e => { e with counted := Complete s e }
/-- The win of the game, computed on the list `l` with the complete attempts marked. -/
def verdict (byMsg : Bool) (o : Plea) (s : Box.State G) (l : Book) : X Bool := Moulin.Proof.FirmUp.verdict byMsg o s (marked s l)

/-- A program that sends queries with an optional tag to the game below and receives that game's replies. -/
abbrev Below (G : Setup) (ι : Type) := Prog ((Ask G × Option ι) ⊕ Empty) (Two (fun x : Ask G × Option ι => CheckLayer.Reply x.1) Nothing)
/-- Passes the query `x` with the tag `n` to the game below and returns its reply. -/
def pass (x : Ask G) (n : Option ι) : Below G ι (CheckLayer.Reply x) :=
  call (R := Two (fun x : Ask G × Option ι => CheckLayer.Reply x.1) Nothing) (Sum.inl (x, n))
/-- The query that makes the turn of request `c` on the item `y`. -/
abbrev turn (c : ℕ) (y : Item G) : Ask G := .up ⟨.turn c y, trivial⟩
/-- For each request whose turn is held back, the reply to online round 3 and the field that the layer gave. -/
abbrev Owed := ℕ → Option ((Tn → Moulin.F) × Long)
/-- The party, the run and the digest of each request in `l`, as they stand once the turns that `D` holds back are made on
their held replies. -/
def ahead (D : Owed) (l : List (Party G × ℕ × Seen G)) : List (Party G × ℕ × Seen G) :=
  l.mapIdx fun c b => (D c).elim b fun w => (b.1, b.2.1, .four w.1 :: b.2.2)
/-- The turn of request `c` on the reply `y` to online round 3. The state holds the set S of each run and the held turns.
The rule applies when the digest of `c` ends with an online round 2 entry. Then suppose `c` belongs to the first
honest party of S, and some other honest party of S does not yet have the same reply `y` on the same digest. In that
case the layer answers with a uniform field and holds the turn back. Otherwise it makes the turn below. Suppose this
is the last honest turn with the reply `y` on that digest, and a held turn with the reply `y` exists in the same run
on the same digest. Then the layer makes that held turn too and releases it. It also shifts the field of this reply by
the real field of the held turn minus the field that it gave. A turn whose digest does not end with an online round 2
entry passes below unchanged. -/
def five (c : ℕ) (y : Tn → Moulin.F) (z : List (Finset (Party G)) × Owed) :
    Below G ι (CheckLayer.Reply (turn (G := G) c (.four y)) × List (Finset (Party G)) × Owed) := do
  let v ← pass CheckLayer.look none
  let l := v.1.1.2.1
  match l[c]? with
  | some (j, r, .three x :: L) =>
    let P := z.1.getD r ∅
    let last := P \ G.C ⊆ insert j (univ.filter fun i => (i, r, .four y :: .three x :: L) ∈ ahead z.2 l)
    if lead P = some j ∧ ¬ last then
      (fun p => (((some .quiet, some p), []), z.1, update z.2 c (some (y, p)))) <$> sample (unif Long)
    else do
      let m ← pass (turn c (.four y)) none
      if h : last ∧ ∃ w : ℕ × Long, z.2 w.1 = some (y, w.2) ∧ ∃ i, l[w.1]? = some (i, r, .three x :: L) then
        let w := h.2.choose
        (fun m' => (((m.1.1, m.1.2.map (· + m'.1.2.getD 0 - w.2)), m.2), z.1, update z.2 w.1 none)) <$> pass (turn w.1 (.four y)) none
      else pure (m, z)
  | _ => (·, z) <$> pass (turn c (.four y)) none
/-- Answers one query of the layer. A look shows the digests as `ahead` gives them. A turn that is already held back gets
an empty answer, and a turn on a reply to online round 3 goes to `five`. A successful final check appends the set S of
old parties of its run, and every other query passes unchanged. -/
def host : (x : Ask G × Option ι) → List (Finset (Party G)) × Owed → Below G ι (CheckLayer.Reply x.1 × List (Finset (Party G)) × Owed)
  | (.up ⟨.look, _⟩, n), z => (fun v => ((((v.1.1.1, ahead z.2 v.1.1.2.1, v.1.1.2.2), v.1.2), v.2), z)) <$> pass CheckLayer.look n
  | (.up ⟨.turn c y, _⟩, n), z => if (z.2 c).isSome then pure (((none, none), []), z) else match y with
    | .four y => five c y z
    | y => (·, z) <$> pass (turn c y) n
  | (.gate sid a u out, n), z => (fun r => (r, if r.1.isSome then z.1 ++ [a.t.old] else z.1, z.2)) <$> pass (.gate sid a u out) n
  | (x, n), z => (·, z) <$> pass x n
/-- The layer in front of the game with the ideal preprocessing F_prep that holds back the first honest party's turns on
the reply to online round 3. Its state starts with no sets and no turns held back, and it returns the final result
unchanged. -/
def defer (G : Setup) (ι Y α : Type) : Layer (Y × Unit) (fun x : Ask G × Option ι => CheckLayer.Reply x.1) α (Y × Unit)
    (fun x : Ask G × Option ι => CheckLayer.Reply x.1) α :=
  ⟨List (Finset (Party G)) × Owed, Empty, Nothing, fun z => z.elim, fun i => pure (i, [], fun _ => none), host, fun b _ => pure b⟩
end MoulinUnaided.Whole.StrongWin
