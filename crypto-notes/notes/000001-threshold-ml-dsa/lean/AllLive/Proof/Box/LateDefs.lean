import AllLive.Proof.Box.LateLaw
/-! # The two laws that a state of the box of nonces names

A state that holds nonces stands for a law on such states, in which nonces are drawn again given what the caller has seen
of them (`lefts`), and for a law on states of the staged game, which hold images and accept bits (`rights`). A nonce that no
later step reads is kept. Any other is drawn again on its coset, given the bit that its party sent if the session is
complete and the party has flagged. The staged state of a complete session holds bits for all honest parties, and those of
a party that has not flagged are drawn from their law on the coset. -/
noncomputable section
namespace AllLive.Proof.Late
open Classical Common Common.Hop Function
open Finset hiding image
open scoped ENNReal
open Rime (Challenge)
variable {r : Row} (C : Finset r.Party) (S : Finset r.Party) (A : Mat) (x : r.Party → Pair)

def ys (c : Held.Content r) (j : r.Party) : Fin r.K → Pair := (c.y j).getD 0
/-- A nonce on the coset of `y`. -/
def coset (r : Row) (A : Mat) (y : Pair) : PMF Pair := onCoset A (nonceLaw r) (image A y)
/-- The accept bit at a nonce, under a challenge if there is one. -/
def flagAt (r : Row) (x : Pair) (ch : Option Challenge) (y : Pair) : PMF Bool := ch.elim (PMF.pure false) fun ch => flagLaw r x ch y
/-- No later step reads this nonce. -/
def Dead (c : Held.Content r) (j : r.Party) (k : Fin r.K) : Prop := c.picks = none ∧ (c.flags j).isSome ∨ c.Released C k
/-- The law of a nonce that is not kept. -/
def live (c : Held.Content r) (j : r.Party) (k : Fin r.K) : PMF Pair := match c.picks, c.flags j with
  | some p, some f => post (coset r A (ys c j k)) (flagAt r (x j) ((p k).map (·.c))) (f k)
  | _, _ => coset r A (ys c j k)
def entry (c : Held.Content r) (j : r.Party) (k : Fin r.K) : PMF Pair :=
  if Dead C c j k then PMF.pure (ys c j k) else live A x c j k
def grid (c : Held.Content r) : PMF (r.Party → Fin r.K → Pair) := each r.N fun j => each r.K (entry C A x c j)
def again (c : Held.Content r) (Y : r.Party → Fin r.K → Pair) : Held.Content r := { c with y := fun j => (c.y j).map fun _ => Y j }
/-- The nonces of a content, drawn again. -/
def leftLaw (c : Held.Content r) : PMF (Held.Content r) := (grid C A x c).map (again c)
def imgs (y : Fin r.K → Pair) : Fin r.K → Vec 6 Fq := fun k => image A (y k)
/-- A content of the staged game, before its plan. -/
def bare (c : Held.Content r) : Inner.Content r := ⟨c.mu, fun j => (c.y j).map (imgs A), none, c.spoilt, c.flags, c.asked⟩
/-- The bits of party `j` in a complete content. -/
def bits (c : Held.Content r) (p : Fin r.K → Option Pick) (j : r.Party) : PMF (Fin r.K → Bool) :=
  if j ∈ C then PMF.pure fun _ => true else (c.flags j).elim
    (each r.K fun k => (coset r A (ys c j k)).bind (flagAt r (x j) ((p k).map (·.c)))) PMF.pure
/-- The plan of the picks `p` with the bits `b`. -/
def planOf (p : Fin r.K → Option Pick) (b : r.Party → Fin r.K → Bool) (k : Fin r.K) : Inner.Plan r :=
  (p k).elim ⟨none, fun _ => false, none⟩ fun q => ⟨some q, fun j => b j k, none⟩
def view (c : Held.Content r) (p : Fin r.K → Option Pick) (b : r.Party → Fin r.K → Bool) : Inner.Content r :=
  { bare A c with plan := some (planOf p b) }
def rightLaw (c : Held.Content r) : PMF (Inner.Content r) :=
  c.picks.elim (PMF.pure (bare A c)) fun p => (each r.N (bits C A x c p)).map (view A c p)
/-- The table of a state. -/
def tab (m : Held.State r) : Table := m.g.getD fun _ => 0
/-- The staged state with the contents `l`. -/
def rightOf (m : Held.State r) (l : List (Inner.Content r)) : Both r :=
  ((tab m, m.k.x), ⟨m.k.a.1, m.k.a.2, m.k.t, image m.k.a.2 (∑ i ∈ S, m.k.x i), ∑ i ∈ Cᶜ \ S, m.k.x i, m.k.lost, l, m.set⟩)
def fill (m : Held.State r) (l : List (Held.Content r)) : Held.State r := { m with contents := l }
def lefts (m : Held.State r) : PMF (Held.State r) := (Rime.Core.Late.prodL (m.contents.map (leftLaw C m.k.a.2 m.k.x))).map (fill m)
def rights (m : Held.State r) : PMF (Both r) :=
  (Rime.Core.Late.prodL (m.contents.map (rightLaw C m.k.a.2 m.k.x))).map (rightOf C S m)

/-- What the proof reads of a content. -/
structure Ok (c : Held.Content r) : Prop where
  honest : ∀ j, (c.y j).isSome → j ∉ C
  flagged : ∀ j, (c.flags j).isSome → (c.y j).isSome
  done : c.picks.isSome → ∀ j ∉ C, (c.y j).isSome
  clean : c.spoilt = false → c.picks = none → ∀ j, c.flags j = none
  asked : ∀ j want, c.asked j = some want → ∃ f, c.flags j = some f ∧ Wanted f want
def Inv (m : Held.State r) : Prop := (∀ c ∈ m.contents, Ok C c) ∧ m.g.isSome
end AllLive.Proof.Late
