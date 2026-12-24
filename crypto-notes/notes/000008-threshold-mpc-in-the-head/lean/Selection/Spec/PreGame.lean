import Selection.Spec.Scheme
/-! # The game with public presignatures, key-only forgery, and simulators -/
namespace Selection.Scheme
open Faest
open Faest.Prog hiding pure bind
variable (S : Scheme) {α : Type}

inductive PreQ (S : Scheme) where
  | fn (q : S.Query)
  /-- a presignature from `Pre`, or from the owner's `Pre'` -/
  | pre (owner : Bool)
  | fin (j : Nat) (μ : Bits)

abbrev PreSig : Sig := ⟨PreQ S, fun
  | .fn q => S.All.R q
  | .pre _ => S.Pub
  | .fin .. => Option (S.Hidden × List S.K)⟩

abbrev PreForger := S.PK → Prog S.PreSig (Bits × S.Signature)

structure PreState (S : Scheme) where
  /-- in order of creation -/
  presigs : List S.Presig := []
  used : List Nat := []
  signed : List Bits := []

def preOracles (pk : S.PK) (w : S.Key) : (q : PreQ S) → PreState S → Prog S.All (S.PreSig.R q × PreState S)
  | .fn q, s => .query q fun a => pure (a, s)
  | .pre owner, s => do
    let p ← S.others (S.preBy owner pk w)
    pure (p.1, { s with presigs := s.presigs ++ [p] })
  | .fin j μ, s =>
    match s.presigs[j]?, s.used.contains j with
    | some p, false => do
      let (_, ch) ← S.challenge p.1 p.2.1 μ
      pure (some (p.2.1, S.phi ch p.2.2), { s with used := j :: s.used, signed := μ :: s.signed })
    | _, _ => pure (none, s)

def preGame (A : S.PreForger) : Prog S.All Bool := do
  let (pk, w) ← S.others S.gen
  let ((μ, σ), s) ← (A pk).simulate (S.preOracles pk w) {}
  let ok ← S.check pk μ σ
  pure (ok && !s.signed.contains μ)

def PreQ.isHash {S : Scheme} : PreQ S → Bool | .fn q => q.isHash | _ => false
def PreQ.isOther {S : Scheme} : PreQ S → Bool | .fn q => !q.isHash | _ => false
def PreQ.isPre {S : Scheme} : PreQ S → Bool | .pre _ => true | _ => false

/-- Key-only forgery, on strings. -/
def nmaGame (B : S.PK → Prog S.All (Bits × S.Signature)) : Prog S.All Bool := do
  let (pk, _) ← S.others S.gen
  let (μ, σ) ← B pk
  S.check pk μ σ

/-! ## Simulators -/

abbrev Triple := S.Pub × S.Hidden × List S.K
abbrev Simulator := S.PK → Option S.Ch → Prog S.O S.Triple
abbrev Distinguisher := S.PK → List (S.Row × S.Triple) → Prog S.O Bool

/-- `n` sessions with uniform rows, whose triples come from `triple`. -/
def zkGame (triple : S.PK → S.Key → Option S.Ch → Prog S.O S.Triple) (n : Nat) (D : S.Distinguisher) : Prog S.O Bool := do
  let (pk, w) ← S.gen
  let sessions ← vec (do let R ← vec (bits S.h) S.c; pure (R, ← triple pk w (← S.sel R))) n
  D pk sessions.toList

def realTriple (pk : S.PK) (w : S.Key) (ch : Option S.Ch) : Prog S.O S.Triple := do
  let p ← S.pre pk w
  pure (p.1, p.2.1, S.phi ch p.2.2)

def advZk (f : S.Others) (sim : S.Simulator) (n : Nat) (D : S.Distinguisher) : Rat :=
  S.probOthers f (S.zkGame S.realTriple n D) - S.probOthers f (S.zkGame (fun pk _ => sim pk) n D)

open Classical in
/-- Given `pub`, each value of `a` has probability at most `p`. -/
def Unpredictable (f : S.Others) (sim : S.Simulator) (p : Rat) : Prop := ∀ pk ch pub a,
  S.probOthers f (do let t ← sim pk ch; pure (decide (t.1 = pub ∧ t.2.1 = a))) ≤
    p * S.probOthers f (do let t ← sim pk ch; pure (decide (t.1 = pub)))

end Selection.Scheme
