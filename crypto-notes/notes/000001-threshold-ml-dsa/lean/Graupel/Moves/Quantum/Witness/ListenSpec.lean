import Graupel.Moves.Quantum.Witness.Spec
/-! # Across resharing under adaptive corruption: a KEM whose capsule shows its key breaks the game

The control shows that the bounds need an assumption on the KEM. It does not show that the other terms of the bounds are small
for this adversary. -/
noncomputable section
namespace Graupel.Reshare.Moves.Steady.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Reshare.Moves.Control
open Graupel.Adaptive.After.Control (passes)
open Graupel.Reshare.AfterKeygen (title)
open Graupel.Reshare.AfterKeygen.Control (offsets)
open Graupel.Reshare.Control (Said Opened nonceIn capsulesIn tagsIn pointsIn)
variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) (read : kem.CT → Key)

/-- The function read gives the secret of each capsule. -/
def Readable : Prop := ∀ ek u, read (kem.encaps ek u).1 = (kem.encaps ek u).2
/-- The part of the share that old signer j deals to new party i, from the greetings y and the dealings y'. It takes three calls of
the PRF: two for the pair key under the secrets of both capsules, and one for the stream. -/
def overheard (y y' : Number → Said kem.CT) (tid rid : Digest) (T : ℕ) (i j : Party) : Prog (Query kem.CT) Query.Ans RQ := do
  let c (a b : Number) := (capsulesIn (y a) b).getD (Classical.arbitrary _)
  let a := oldNo j; let b := newNo i
  let k : Key ← call (R := Query.Ans) (.inr (read (c a b), .pair a b tid (c a b) (c b a)))
  let k' : Key ← call (R := Query.Ans) (.inr (read (c b a), .pair b a tid (c a b) (c b a)))
  let v : Point ← call (R := Query.Ans) (.inr (xor k k', .point rid a b (i ∉ low T)))
  pure ((pointsIn (y' a) i).elim v (· - v)).1
/-- Runs rounds 1 to 3 of a move from committee 0, reads all dealt points from the messages, joins them and signs. -/
def listening (y : Moves.Control.Given L kem) (name : Digest) (g : Leg L) (msg : Bytes) : Player F (Bytes × Sig) := do
  let q : Request L := ⟨0, name, g.signers, g.new⟩
  let go (n : Fin 7) (P : Number → Prop) (x : Number → Input' L kem) (z : Taken E L kem) :=
    takes F (g.falls n).toList z >>= round F y.2 q (runTo g.new) x (univ.filter P).toList
  let r ← go 0 (fun k => q.Old k ∨ q.New k) (fun _ => order y.1.pk q) fun _ => none
  let r' ← go 1 (fun k => q.Old k ∨ q.New k) (fun me => .inr (.inr (.greetings (fun k => nonceIn (r.1 k)) fun k => capsulesIn (r.1 k) me))) r.2
  let r'' ← go 2 q.Old (fun me => .inr (.inr (.tags fun k => tagsIn (r'.1 k) me))) r'.2
  let tid := F.hash (.inr (q.task fun c => F.hash (.inr (roster y.2 c)))); let rid := F.hash (.inr (.run tid fun k => nonceIn (r.1 k)))
  let x ← asks F (each 128 fun i => each 128 fun j => overheard read r.1 r''.1 tid rid (L.t g.new) i j)
  let P : Finset Party := {i | i.val < L.n g.new}
  signWith F y msg (∑ i ∈ P, lagrange P i • ∑ j ∈ g.signers, x i j)
/-- Control: if the capsule shows its key, the listener wins at each count exactly if the keys pass. It needs no corruption, and
fewer than t machines of each committee may fall. Both quantum forms of it win as often. -/
def Heard : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) S read c (d : Change) b (g : Leg L) msg j,
  Sized L → Opened kem → Readable read → d.shares = offsets L b → Misses F d → Path ∅ 0 [g] →
  (∀ r, Visits [g] r → #{j | (r, j) ∈ fallen ∅ [g]} < L.t r) →
  let A := around F S ∅ c d fun y => listening F read y (F.hash (title d.handle y.1)) g msg
  Always F S A (passes S c d) ∧ Always F S (classical F A).shadow (passes S c d) ∧ Always F S (probing F j A).shadow (passes S c d)
/-- With no fall, it makes 3 * 2 ^ 14 + 4 oracle calls and at most 770 other moves. -/
def Brief : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) S read c (d : Change) P₀ r msg, Bounded F
  (around F S ∅ c d fun y => listening F read y (F.hash (title d.handle y.1)) ⟨P₀, r, fun _ => ∅⟩ msg) (3 * 2 ^ 14 + 4) 770 (Moves.Control.twice r)
/-- Such a KEM can meet all premises of the bounds on the KEM, at the best rates. The proof takes a toy KEM, whose capsule is its key. -/
def Shown : Prop := ∃ (kem : Kem) (_ : Seeded kem) (read : kem.CT → Key), Opened kem ∧ Readable read ∧ kem.Fails 0 ∧ kem.Spread (1 / 2 ^ 256)
def Listens : Prop := Heard ∧ Brief ∧ Shown
end Graupel.Reshare.Moves.Steady.Control
