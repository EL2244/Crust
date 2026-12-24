import Selection.Spec.Hidden
/-! # Hidden calls, for sessions of several kinds that are requested one at a time (`simulators:mqom` (c), step 5) -/
namespace Selection
open Faest
open Faest.Prog hiding pure bind
variable {κ n : Nat}

namespace Scheme
variable (S : Scheme) {Kind : Type}

abbrev withPre (pre : S.PK → S.Key → Prog S.O S.Presig) : Scheme := { S with pre := pre }

inductive AskQ (O : Sig) (Kind : Type) where
  | fn (q : O.Q)
  | session (k : Kind)

abbrev AskQ.Answer {O : Sig} (Session : Type) : AskQ O Kind → Type
  | .fn q => O.R q
  | .session _ => Option Session

abbrev AskSig (Kind : Type) : Sig := ⟨AskQ S.O Kind, AskQ.Answer (S.Row × S.Triple)⟩

abbrev Asker (Kind : Type) := S.PK → Prog (S.AskSig Kind) Bool

def askOracles (triple : Kind → Option S.Ch → Prog S.O S.Triple) :
    (q : AskQ S.O Kind) → (left : Nat) → Prog S.O ((S.AskSig Kind).R q × Nat)
  | .fn q, left => .query q fun a => pure (a, left)
  | .session _, 0 => pure (none, 0)
  | .session k, left + 1 => do
    let R ← vec (bits S.h) S.c
    pure (some (R, ← triple k (← S.sel R)), left)

/-- The first `qp` requests for sessions are served. -/
def askGame (triple : Kind → S.PK → S.Key → Option S.Ch → Prog S.O S.Triple) (qp : Nat) (D : S.Asker Kind) :
    Prog S.O Bool := do
  let (pk, w) ← S.gen
  pure (← (D pk).simulate (S.askOracles fun k => triple k pk w) qp).1

def advAsk (f : S.Others) (pre : Kind → S.PK → S.Key → Prog S.O S.Presig) (sim : S.Simulator) (qp : Nat)
    (D : S.Asker Kind) : Rat :=
  S.probOthers f (S.askGame (fun k => (S.withPre (pre k)).realTriple) qp D) -
    S.probOthers f (S.askGame (fun _ pk _ => sim pk) qp D)

/-- Serve the requests from sessions that were drawn in advance. -/
def inAdvance (D : S.Asker Kind) : S.Distinguisher := fun pk sessions => do
  let serve : (q : AskQ S.O Kind) → List (S.Row × S.Triple) → Prog S.O ((S.AskSig Kind).R q × List (S.Row × S.Triple))
    | .fn q, l => .query q fun a => pure (a, l)
    | .session _, l => pure (l.head?, l.tail)
  pure (← (D pk).simulate serve sessions).1

end Scheme

/-- Another signer with the same ideal sessions. -/
structure Transcripts.Variant {S : Scheme} (T : Transcripts S κ n) where
  Coins : Type
  coins : Option S.Ch → Prog Sig.empty Coins
  real : S.PK → S.Key → Option S.Ch → Coins → Prog S.O S.Triple
  hidden : S.PK → S.Key → T.Seen → T.Further → List (Call κ n)
  roots : S.PK → S.Key → T.Seen → T.Further → Coins

def Transcripts.vary {S : Scheme} (T : Transcripts S κ n) (V : T.Variant) (pre) : Transcripts (S.withPre pre) κ n :=
  { T with Coins := V.Coins, coins := V.coins, real := V.real, hidden := V.hidden, roots := V.roots }

/-- `T` lists the hidden calls of all kinds. -/
def HiddenCallsKinds : Prop :=
  ∀ (S : Scheme) κ n (C : CipherIn S.O κ n) (T : Transcripts S κ n) (sim : S.Simulator) (Kind : Type)
    (pre : Kind → S.PK → S.Key → Prog S.O S.Presig) (V : Kind → T.Variant),
    (∀ k, (T.vary (V k) (pre k)).Fit C sim) → (∀ k pk w v β, ((V k).hidden pk w v β).Sublist (T.hidden pk w v β)) →
  ∀ (qp : Nat) (D : S.Asker Kind),
    let adv := icm fun E => S.advAsk (C.fns E) pre sim qp D
    let clash := icm fun E => T.clashProb C E qp (S.inAdvance D)
    adv ≤ clash ∧ -adv ≤ clash

/-- Serving from a list costs no calls. -/
def InAdvanceCalls : Prop :=
  ∀ (S : Scheme) (Kind : Type) (D : S.Asker Kind) (P : S.O.Q → Bool) pk sessions q,
    (D pk).AtMost (S := S.AskSig Kind) (fun | .fn x => P x | .session _ => false) q → (S.inAdvance D pk sessions).AtMost P q

/-- With one kind, and all requests at the start, this is the game of `advZk`. -/
def AskFirst : Prop :=
  ∀ (S : Scheme) (f : S.Others) (sim : S.Simulator) (qp : Nat) (D : S.Distinguisher),
    S.advAsk f (fun () => S.pre) sim qp (fun pk => do
      let sessions ← vec (ask (S := S.AskSig Unit) (.session ())) qp
      (D pk (sessions.toList.filterMap id)).lift fun q => ask (S := S.AskSig Unit) (.fn q)) = S.advZk f sim qp D

/-- The second of two requests is served if `qp ≥ 2`, and a list serves its sessions in order. -/
def ServedInOrder : Prop :=
  ∀ (S : Scheme) (f : S.Others) (test : Option (S.Row × S.Triple) → Option (S.Row × S.Triple) → Bool),
    let D (test) : S.Asker Unit := fun _ => .query (.session ()) fun r => .query (.session ()) fun r' => .pure (test r r')
    (∀ triple qp, S.probOthers f (S.askGame triple qp (D fun _ r => r.isSome)) = if 2 ≤ qp then 1 else 0) ∧
    ∀ pk sessions, S.inAdvance (D test) pk sessions = .pure (test sessions[0]? sessions[1]?)

end Selection
