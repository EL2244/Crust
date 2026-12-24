import Stateless.Proof.Sessions.Values
/-! # What the two runs keep in step

The game of sessions with the simulator's check (`simValues`) and the simulator above the game of listed values with
its draws made at the start (`lstep`, `simulatorE`) are compared step by step. This file states what relates their
states (`InStep`) and when the first can no longer win (`Doom`: more attempts are settled than the cap allows).

The pieces: piece `J` of every nonce and attempt is `own`, the rest are the adversary's (`piecesOf`), and key piece `J`
is the key less the named pieces (`keyOf`), as in the game. -/
noncomputable section
namespace Stateless.Sessions
open Classical Finset Function Common Common.Regularity
open Nunatak (G NoncePiece View cOf ctOf dither signature)
open scoped BigOperators ENNReal

/-- The pieces of the game: the adversary's, with piece `J` from `own`. -/
def piecesOf (n : Named) (J : Party) (own : Dig → Index → NoncePiece × (Index → AttemptPiece)) : Pieces := fun l ν =>
  (update (n.pieces l ν).1 J (own l ν).1, fun i => update ((n.pieces l ν).2 i) J ((own l ν).2 i))
/-- The key pieces of the game: the adversary's, with piece `J` the key less the others. -/
def keyOf (n : Named) (J : Party) (s : Pair) : Party → KeyPiece :=
  update n.key J ((modq s.1, modq s.2) - ∑ j ∈ univ.erase J, n.key j)

section Inv
variable (H : Bytes → Out) (A : Mat) (s : Pair) (J : Party) (N : ℕ) (pk : PK) (F : Pieces)
  (Hd : Dig → Party → Item → Poly → Tag)

/-- The attempt passes (T3) on its true view. -/
def RespPass (mu : Bytes) (i : Item) : Prop := ∀ k, InResponseWindow ((trueView H A s F mu i).2.2 k)

/-- The facts that a session's list needs hold of the true values: every attempt below each interval fails (T1) or (T2),
and each unlisted nonce below a listed one fails. -/
def FactsTrue (S : Session) : Prop :=
  let mu := muOf H pk S.msg
  ∀ ν : Index, (∀ r ∈ S.items ν, ∀ a : Index, (a : ℕ) < r.1 → ¬ LowPass H A s F mu (ν, a)) ∧
    (S.items ν = none → (∃ ν' > ν, (S.items ν').isSome) → NonceFails H A s F mu ν ∨ ∀ a, ¬ LowPass H A s F mu (ν, a))

/-- Each nonce of the game of listed values stands for nonce `ν` of a label `μ` of 64 bytes. Its pieces are the true
ones, it has settled at most 1024 attempts in order, and it has found the first that passes (T1) and (T2) once one of
them has. -/
def NoncesTrue (L : Listed.State) : Prop :=
  ∀ mu ν r, L.nonces (mu, ν) = some r → mu = List.ofFn (label mu) ∧ ν < 1024 ∧ r.X = (F (label mu) (idx ν)).1 ∧
    r.count ≤ 1024 ∧ (r.found = none → ∀ a : Index, (a : ℕ) < r.count → ¬ LowPass H A s F mu (idx ν, a)) ∧
    ∀ bb, r.found = some bb → ∃ a : Index, (a : ℕ) < r.count ∧ IsStar H A s F mu (idx ν, a) ∧
      (bb = true ↔ RespPass H A s F mu (idx ν, a))

/-- The attempts that the game of listed values has settled, by label. -/
def shownSet (L : Listed.State) : Set (Dig × Item) :=
  {x | ∃ r ∈ L.nonces (List.ofFn x.1, (x.2.1 : ℕ)), (x.2.2 : ℕ) < r.count}

/-- The attempts that the count `Q_a` of the game of sessions counts. -/
def settledSet (b : Book) : Set (Dig × Item) :=
  {x : Dig × Item | ∃ S ∈ b.passed, S.label H pk = x.1 ∧
    (((∃ ν > x.2.1, (S.items ν).isSome) ∧ NoneBefore H A s F (muOf H pk S.msg) x.2) ∨ ∃ r ∈ S.items x.2.1, (x.2.2 : ℕ) < r.2)}

theorem settledCount_eq (b : Book) : settledCount H A pk s F b = (settledSet H A s pk F b).ncard := rfl

/-- The game of sessions can no longer win: more attempts are settled than the cap allows. -/
def Doom (b : Book) : Prop := N < settledCount H A pk s F b

/-- A session that passed step 5 is covered: its label has the item tags whose masks it reads, and each of its listed
attempts is settled. -/
def Covered (st : SimState) (L : Listed.State) (S : Session) : Prop :=
  (∀ i, S.Reads i → st.held (S.label H pk) i = some (hdAt Hd (S.label H pk) i)) ∧
    ∀ i, S.Lists i → ∃ r ∈ L.nonces (muOf H pk S.msg, (i.1 : ℕ)), (i.2 : ℕ) < r.count

/-- The simulator's tables hold what the game of listed values has shown, and the latter's state is true. -/
def Tables (st : SimState) (L : Listed.State) : Prop :=
  NoncesTrue H A s F L ∧
  (∀ l (ν : Index), st.g l ν = (L.nonces (List.ofFn l, (ν : ℕ))).map fun _ => gOf (F l ν).1) ∧
  (∀ l i, st.shown l i = if ∃ r ∈ L.nonces (List.ofFn l, (i.1 : ℕ)), (i.2 : ℕ) < r.count then
      some (trueShown H A s F (List.ofFn l) J i) else none) ∧
  (∀ l i, st.held l i = none ∨ st.held l i = some (hdAt Hd l i)) ∧
  L.settled = (shownSet L).ncard ∧
  (∀ x ∈ L.given, IsSignature H A s J F x.1 x.2) ∧ L.stopped = false

/-- What relates a state of the game of sessions to one of the simulator above the game of listed values. -/
def InStep (b : Book) (u : SimState × Listed.State) : Prop :=
  u.1.book = b ∧ Tables H A s J F Hd u.1 u.2 ∧ shownSet u.2 ⊆ settledSet H A s pk F b ∧
  (∀ m ∈ u.2.approved, m ∈ b.approved) ∧
  (∀ e l f, (e, l, f) ∈ b.cookies → e ≠ J → TrueFact H A s F (List.ofFn l) f) ∧
  ∀ S ∈ b.passed, S.Distinct ∧ FactsTrue H A s pk F S ∧ Covered H pk Hd u.1 u.2 S
end Inv
end Stateless.Sessions
