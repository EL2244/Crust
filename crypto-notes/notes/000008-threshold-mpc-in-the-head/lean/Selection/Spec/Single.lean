import Selection.Spec.PreGame
/-! # From public presignatures to key-only forgery (`thm:main`(b) of the paper) -/
namespace Selection.Scheme
open Faest
open Faest.Prog hiding pure bind
variable (S : Scheme)

abbrev Session := S.Row × S.Triple

def simSession (sim : S.Simulator) (pk : S.PK) : Prog S.O S.Session := do
  let R ← vec (bits S.h) S.c
  pure (R, ← sim pk (← S.sel R))

/-- What the reductions record about the last hash. -/
structure Book (S : Scheme) where
  signed : List Bits := []
  /-- the pairs `(ι, μ)` at which the last hash was called or programmed -/
  called : List (Bits × Bits) := []
  programmed : List ((Bits × Bits) × S.Row) := []
  /-- a row was programmed at a pair in `called` -/
  bad : Bool := false

def callBook : (q : S.All.Q) → Book S → Prog S.All (S.All.R q × Book S)
  | .last ι μ ctr, b => match b.programmed.lookup (ι, μ) with
    | some R => pure (R[ctr], b)
    | none => .query (.last ι μ ctr) fun y => pure (y, { b with called := (ι, μ) :: b.called })
  | q, b => .query q fun y => pure (y, b)

/-- `Fin` sets `H(ι, μ, ·) := R`. -/
def finBook (t : S.Session) (μ : Bits) (b : Book S) : Prog S.All ((S.Hidden × List S.K) × Book S) := do
  let (R, pub, a, z) := t
  let ι ← S.inp pub a
  pure ((a, z), { signed := μ :: b.signed, called := (ι, μ) :: b.called, programmed := ((ι, μ), R) :: b.programmed
                  bad := b.bad || b.called.contains (ι, μ) })

structure Programming (S : Scheme) where
  /-- sessions for the next calls of `Pre`; after them, sessions come from the simulator -/
  waiting : List S.Session
  /-- in order of creation, `none` once used -/
  sessions : List (Option S.Session) := []
  book : Book S := {}

/-- The oracles of games 1 and 2. -/
def programming (sim : S.Simulator) (pk : S.PK) :
    (q : PreQ S) → Programming S → Prog S.All (S.PreSig.R q × Programming S)
  | .fn q, s => do
    let (y, b) ← S.callBook q s.book
    pure (y, { s with book := b })
  | .pre _, s => do
    let t ← s.waiting.head?.elim (S.others (S.simSession sim pk)) pure
    pure (t.2.1, { s with waiting := s.waiting.tail, sessions := s.sessions ++ [some t] })
  | .fin j μ, s => match s.sessions.getD j none with
    | some t => do
      let (y, b) ← S.finBook t μ s.book
      pure (some y, { s with sessions := s.sessions.set j none, book := b })
    | none => pure (none, s)

/-- The key-only forger runs game 2. -/
def nmaForger (sim : S.Simulator) (A : S.PreForger) (pk : S.PK) : Prog S.All (Bits × S.Signature) := do
  pure (← (A pk).simulate (S.programming sim pk) { waiting := [] }).1

/-- Run the forger on given sessions, and test for a win or `bad`. -/
def winOrBad (sim : S.Simulator) (A : S.PreForger) (pk : S.PK) (sessions : List S.Session) : Prog S.All Bool := do
  let ((μ, σ), s) ← (A pk).simulate (S.programming sim pk) { waiting := sessions }
  let ok ← S.check pk μ σ
  pure (ok && !s.book.signed.contains μ || s.book.bad)

/-- The distinguisher samples the last hash and the `g_j` itself. -/
def distinguisher (sim : S.Simulator) (A : S.PreForger) : S.Distinguisher := fun pk sessions => do
  pure (← (S.winOrBad sim A pk sessions).simulate S.lazy {}).1

def Bounded (A : S.PreForger) (q qp : Nat) : Prop := ∀ pk, (A pk).AtMost PreQ.isHash q ∧ (A pk).AtMost PreQ.isPre qp

def guessTerm (q qp : Nat) (p : Rat) : Rat := qp * (q + qp) * (p + S.d / 2 ^ S.γ)

def Query.isLast {S : Scheme} : Query S → Bool | .last .. => true | _ => false
def Query.otherIn {S : Scheme} (P : S.O.Q → Bool) : Query S → Bool | .other q => P q | _ => false
def PreQ.calls {S : Scheme} (P : Query S → Bool) : PreQ S → Bool | .fn q => P q | _ => false

end Scheme
open Faest Scheme

/-- For each choice of the other functions, and one algorithm for presignatures. -/
def PreFromKeyOnly : Prop :=
  ∀ (S : Scheme) (f : S.Others) (sim : S.Simulator) (p : Rat), S.preOwner = S.pre → S.Unpredictable f sim p →
  ∀ (A : S.PreForger) (q qp : Nat), S.Bounded A q qp →
    S.probROM f (S.preGame A) ≤
      S.probROM f (S.nmaGame (S.nmaForger sim A)) + S.advZk f sim qp (S.distinguisher sim A) + S.guessTerm q qp p

/-- Calls of the hashes: those of the forger, of `in` once for each presignature, and of one verification. -/
def HashCalls : Prop :=
  ∀ (S : Scheme) (sim : S.Simulator) (A : S.PreForger) (q qp : Nat), S.Bounded A q qp → ∀ pk,
    (S.nmaForger sim A pk).AtMost Query.isHash (q + S.d * qp) ∧
    (S.nmaForger sim A pk).AtMost Query.isLast q ∧
    ∀ v, (∀ μ σ, (S.check pk μ σ).AtMost Query.isHash v) → ∀ sessions,
      (S.winOrBad sim A pk sessions).AtMost Query.isHash (q + S.d * qp + v)

/-- Calls of the other functions, for any class `P` of calls. -/
def OtherCalls : Prop :=
  ∀ (S : Scheme) (sim : S.Simulator) (A : S.PreForger) (pk : S.PK) (P : S.O.Q → Bool) (n qp : Nat),
    (A pk).AtMost (PreQ.calls (Query.otherIn P)) n → (A pk).AtMost PreQ.isPre qp →
    (∀ m m', (∀ R, (S.sel R).AtMost P m) → (∀ ch, (sim pk ch).AtMost P m') →
      (S.nmaForger sim A pk).AtMost (Query.otherIn P) (n + qp * (m + m'))) ∧
    ∀ v, (∀ μ σ, (S.check pk μ σ).AtMost (Query.otherIn P) v) → ∀ sessions, sessions.length = qp →
      (S.distinguisher sim A pk sessions).AtMost P (n + v)

/-- The last term at level 1. -/
def GuessTermLevel : Prop :=
  ∀ (S : Scheme) (q qp : Nat) (p : Rat), S.d ≤ 2 → 256 ≤ S.γ → p ≤ 1 / 2 ^ 256 → qp ≤ 2 ^ 64 →
    S.guessTerm q qp p ≤ (q + qp) / 2 ^ 190

end Selection
