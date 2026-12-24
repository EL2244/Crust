import Refine.Ogive.Statement.Session
import Refine.Ogive.Statement.Stage
/-! # Three signers on agreeing states (sections 10 and 12)

These claims are on the specification alone, and no claim shows that a run sets up their premises. Place p leads group p and holds group p + 2, modulo 3. -/
noncomputable section
namespace Refine.Ogive
open Classical Common
open AllLive (shift)

/-- Three pools and lists at the places 0 to 2, in one stage: one digest and one list of places, and each place holds the link,
the values o and the verdict pieces of the group that the place before it leads. -/
structure Scoring (ρ : Row) (a : ℕ → Pool) (l : ℕ → Listing) : Prop where
  place : ∀ p < 3, (a p).p = p
  stage : ∀ p < 3, (l p).stage.d = (l 0).stage.d ∧ (l p).stage.places = (l 0).stage.places ∧ (l p).opened = (l 0).opened
  link : ∀ p < 3, (a p).links[1]! = (a ((p + 2) % 3)).links[0]!
  held : ∀ p < 3, ∀ k < (l 0).stage.places.length, ((l p).stage.o[k]!).1 < ρ.G ∧
    ((l p).stage.o[k]!).2 = ((l ((p + 2) % 3)).stage.o[k]!).1 ∧
    ((l p).stage.kits[k]!).bits.2 = ((l ((p + 2) % 3)).stage.kits[k]!).bits.1
/-- The verdict of place k: the xor of the three pieces at the sum of the three values and lo. -/
def verdict (ρ : Row) (l : ℕ → Listing) (k : ℕ) : Bool :=
  let v := (((l 0).stage.o[k]!).1 + ((l 1).stage.o[k]!).1 + ((l 2).stage.o[k]!).1 + ρ.lo) % ρ.G
  ((l 0).stage.kits[k]!).bits.1.testBit v ^^ ((l 1).stage.kits[k]!).bits.1.testBit v ^^ ((l 2).stage.kits[k]!).bits.1.testBit v
/-- The coordinator reads each value o from the tables of Score. The word of the stage is 0 if no verdict is 1, and else its
lowest set bit is the first place whose verdict is 1. -/
def Opens : Prop := ∀ φ ρ a l kit, Scoring ρ a l →
  let n := (l 0).stage.places.length
  let r := upTo 3 fun p => tables φ ρ (a p) (l p) kit
  (∀ g < 3, ∀ k < n, Session.value r ρ n g k = ((l g).stage.o[k]!).1) ∧
  ((∀ k < n, verdict ρ l k = false) → Session.word r ρ n = 0) ∧
  ∀ k < n, verdict ρ l k → (∀ j < k, verdict ρ l j = false) → Session.word r ρ n ≠ 0 ∧ sInf {e | (Session.word r ρ n).testBit e} = k

/-- The nonce of own group m at place k of the stage, and the response of the led group. -/
def Listing.nonce (l : Listing) (k m : ℕ) : Pair := ((l.attempts[l.stage.places[k]!]!).drawn[m]!).y
def ledResponse (a : Pool) (l : Listing) (k : ℕ) : List ℕ := respond (l.nonce k 0) (shift (l.stage.picks[k]!).c a.shares[0]!) 699049
/-- Three places at a call of place k: one challenge and one common key, and each place holds the nonce and the share of the group
that the place before it leads. -/
structure Releasing (a : ℕ → Pool) (l : ℕ → Listing) (k : ℕ) : Prop where
  place : ∀ p < 3, (a p).p = p
  common : ∀ p < 3, (a p).common = (a 0).common ∧ ((l p).stage.picks[k]!).c = ((l 0).stage.picks[k]!).c
  held : ∀ p < 3, (l p).nonce k 1 = (l ((p + 2) % 3)).nonce k 0 ∧ (a p).shares[1]! = (a ((p + 2) % 3)).shares[0]!
/-- On one digest lb, the three parts of Release before their seals add to the sum of the three responses modulo p'. -/
def Adds : Prop := ∀ φ a l k lb, Releasing a l k →
  let y := addHalves .three P fun p => coded φ (a p) (l p) k lb
  y.1 ++ y.2 = upTo 1280 fun j =>
    ((ledResponse (a 0) (l 0) k)[j]! + (ledResponse (a 1) (l 1) k)[j]! + (ledResponse (a 2) (l 2) k)[j]!) % P
/-- The premises hold on a stage of two places, made by hand at a row of the table, where the first verdict is 0 and the second is 1. -/
def ScoringMet : Prop := ∃ ρ ∈ rows, ∃ a l, Scoring ρ a l ∧ Releasing a l 1 ∧ (l 0).stage.places.length = 2 ∧
  verdict ρ l 0 = false ∧ verdict ρ l 1 = true
end Refine.Ogive
