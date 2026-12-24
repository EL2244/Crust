import Selection.Spec.PreGame
import Selection.Spec.Cipher
/-! # Hidden calls of an ideal cipher (`simulators:ratio` of the paper) -/
namespace Selection
open Faest
open Faest.Prog hiding pure bind
variable {κ n : Nat}

/-- How the sessions of a scheme use the cipher. -/
structure Transcripts (S : Scheme) (κ n : Nat) where
  /-- `i*`, the salt and the roots -/
  Coins : Type
  /-- `i*`, the salt, `z`, `c` and `θ` -/
  Seen : Type
  /-- `β` -/
  Further : Type
  coins : Option S.Ch → Prog Sig.empty Coins
  /-- the signer, after its coins -/
  real : S.PK → S.Key → Option S.Ch → Coins → Prog S.O S.Triple
  seen : Option S.Ch → Prog Sig.empty Seen
  further : Seen → Prog Sig.empty Further
  /-- the signer with given values on the hidden paths -/
  hybrid : S.PK → S.Key → Option S.Ch → Seen → Prog S.O S.Triple
  hidden : S.PK → S.Key → Seen → Further → List (Call κ n)
  /-- the coins that a transcript prescribes -/
  roots : S.PK → S.Key → Seen → Further → Coins

namespace Transcripts
variable {S : Scheme} (T : Transcripts S κ n) (C : CipherIn S.O κ n)

/-- A transcript of the ideal world whose hidden calls hold. -/
def Holds (E : Cipher κ n) (pk : S.PK) (w : S.Key) (ch : Option S.Ch) (v : T.Seen) (β : T.Further) : Prop :=
  0 < mass (T.seen ch) v ∧ 0 < mass (T.further v) β ∧ E.Holds (T.hidden pk w v β)

section
variable (sim : S.Simulator) (E : Cipher κ n) (pk : S.PK) (w : S.Key) (ch : Option S.Ch)

abbrev RealLaw : Prop := SameLaw (withFns (C.fns E) (S.realTriple pk w ch))
  (withFns (C.fns E) (coinsOnly (T.coins ch) >>= T.real pk w ch))

abbrev IdealLaw : Prop := SameLaw (withFns (C.fns E) (sim pk ch))
  (withFns (C.fns E) (coinsOnly (T.seen ch) >>= T.hybrid pk w ch))

/-- With the prescribed coins, the signer yields the values of the transcript. -/
abbrev Yields : Prop := ∀ v β, T.Holds E pk w ch v β →
  SameLaw (withFns (C.fns E) (T.real pk w ch (T.roots pk w v β))) (withFns (C.fns E) (T.hybrid pk w ch v))

abbrev Unique : Prop := ∀ v β v' β', T.Holds E pk w ch v β → T.Holds E pk w ch v' β' →
  T.roots pk w v β = T.roots pk w v' β' → (v, β) = (v', β')

/-- The transcript has as many uniform blocks as there are roots and hidden calls, or more. -/
abbrev Count : Prop := ∀ v β, T.Holds E pk w ch v β →
  mass (T.seen ch) v * mass (T.further v) β * 2 ^ (n * (T.hidden pk w v β).length) ≤
    mass (T.coins ch) (T.roots pk w v β)

/-- The suppositions of the lemma, for one cipher, key pair and challenge. -/
structure FitAt : Prop where
  real : T.RealLaw C E pk w ch
  ideal : T.IdealLaw C sim E pk w ch
  yields : T.Yields C E pk w ch
  unique : T.Unique E pk w ch
  count : T.Count E pk w ch

end

def Fit (sim : S.Simulator) : Prop :=
  ∀ E pk w ch, E.Valid → 0 < mass (withFns (C.fns E) S.gen) (pk, w) → T.FitAt C sim E pk w ch

def idealSession (pk : S.PK) (w : S.Key) : Prog S.O ((S.Row × S.Triple) × T.Seen) := do
  let R ← vec (bits S.h) S.c
  let ch ← S.sel R
  let v ← coinsOnly (T.seen ch)
  pure ((R, ← T.hybrid pk w ch v), v)

def idealWorld (qp : Nat) (D : S.Distinguisher) : Prog S.O (S.PK × S.Key × List T.Seen) := do
  let (pk, w) ← S.gen
  let sessions ← vec (T.idealSession pk w) qp
  let _ ← D pk (sessions.toList.map (·.1))
  pure (pk, w, sessions.toList.map (·.2))

def allHidden (pk : S.PK) (w : S.Key) (vs : List T.Seen) : Prog Sig.empty (List (Call κ n)) := do
  pure (← mapList (fun v => do pure (T.hidden pk w v (← T.further v))) vs).flatten

/-- In the ideal world, a hidden call clashes with another one or with a call that was made. -/
def clashProb (E : Cipher κ n) (qp : Nat) (D : S.Distinguisher) : Rat := Prog.prob do
  let ((pk, w, vs), Q) ← withFns (C.fns E) (C.logged (T.idealWorld qp D))
  pure (clashes (← T.allHidden pk w vs) Q)

end Transcripts

def HiddenCalls : Prop :=
  ∀ (S : Scheme) κ n (C : CipherIn S.O κ n) (T : Transcripts S κ n) (sim : S.Simulator), T.Fit C sim →
  ∀ (qp : Nat) (D : S.Distinguisher),
    let adv := icm fun E => S.advZk (C.fns E) sim qp D
    let clash := icm fun E => T.clashProb C E qp D
    adv ≤ clash ∧ -adv ≤ clash

end Selection
