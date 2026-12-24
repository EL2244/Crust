import MoulinHelped.Adaptive.Proof.Plan
import MoulinHelped.Adaptive.Static.Proof.Redraw.Plan
/-! # What the patch of one session does -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Patch
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
variable {G : Setup} (D : Finset (Party G)) (j : Party G) (X : Scene G)

section
variable (S : SessionView G) (d : Transcript G) (κ : PrepResult G)
/-- The move keeps all entries of lists and the audit, and moves the outputs by total. -/
def Solves (total : OutputShares) (δ : Bool → Vals) : Prop := ∀ i ∈ d.task.parties \ D, ∀ T e, let T' := T + shift D j d δ
  (∀ n, (speech D S d T' e i n).entry = (speech D S d T e i n).entry) ∧ (speech D S d T' e i 4).toCoordinator = (speech D S d T e i 4).toCoordinator ∧
  (i ∈ d.task.holders → κ.out i (holds D S d T' e i) = κ.out i (holds D S d T e i) +
    (zeroOn D d.task.committee i - zeroOn (insert j D) d.task.committee i) • total)
end
/-- The sizes of the outputs of a key generation or batch, in both fields. -/
def size (x : Output) : ℕ × ℕ := if X.d.task.attempts = 0 then
    (match x with | .key => (2944, 0) | .quotient => (1536, 0) | .testBits => (2, 0) | .tieMask => (21, 1301) | .seedCoin => (12, 0) | .macKeys => (2968, 1328) | .tagTest => (56, 112) | _ => 0)
  else match x with
    | .keyMask => (2816, 0) | .macKeys => X.d.task.macCount | .nonce τ => if (X.κ.revealed τ).isSome then (2816, 2816) else 0
    | .cross τ => if (X.κ.revealed τ).isSome then (256, 0) else 0 | .noise τ => if (X.κ.revealed τ).isSome then (121, 0) else 0 | _ => 0
/-- The move lies on the outputs. -/
def Reach (total : OutputShares) : Prop := ∀ x, total x = cut (size X x) (total x)
/-- A key generation or batch at its first commit, seen with D corrupt, and a party j of its committee that may fall next. -/
structure Due : Prop where
  fit : G.Fit ∧ j ∉ D ∧ G.Bears (insert j D) ∧ G.committee j = X.d.task.committee
  plan : X.P = X.d.task.plan ∧ X.d.task.receivers = ∅
  ended : letI := Bad.of D; X.Ended ∨ X.Packed
  dither : ∀ i, ¬ (i ∈ X.d.task.rounders ∧ X.d.task.attempts ≠ 0) → (X.own i).2 = 0
/-- The written move solves the linear system. -/
def Solvable (kind : ∀ {G : Setup}, Task G → Prop) : Prop := ∀ (G : Setup) D j (X : Scene G) total, Due D j X → kind X.d.task → Reach X total →
  Solves D j X.crew X.d X.κ total (delta X.d total)
variable (y : Moved G) (ω ω' : Coins G)
/-- What the draws ω' keep of the draws ω, and what they move. -/
structure Kept : Prop where
  same : ω'.π = ω.π ∧ ω'.u = ω.u ∧ ω'.R = ω.R
  rows : ∀ a b, a ∉ X.d.task.parties \ D ∨ b ∉ X.d.task.parties \ D → ω'.T a b = ω.T a b
  dith : ∀ i (c : Fin 64), ω'.dith i c = if Live X.d c then ω.dith (source D j X.d i) c else ω.dith i c
  speech : ∀ i ∈ X.d.task.parties \ D, ∀ n, speech D X.crew X.d ω'.T ω'.dith i n = speech D X.crew X.d ω.T ω.dith i n
  out : ∀ i ∈ X.d.task.holders \ D, X.κ.out i (holds D X.crew X.d ω'.T ω'.dith i) = X.κ.out i (holds D X.crew X.d ω.T ω.dith i) +
    (zeroOn D X.d.task.committee i - zeroOn (insert j D) X.d.task.committee i) • y.total
  share : ∀ i ∈ X.d.task.rounders \ D, ∀ n < 2816 * X.d.task.candidates, X.P.additiveShare X.d.task i (holds D X.crew X.d ω'.T ω'.dith i) n =
    let i' := if Live X.d (n / 2816) then source D j X.d i else i
    X.P.additiveShare X.d.task i' (holds D X.crew X.d ω.T ω.dith i') n
  pad : letI := Bad.of D; let t := X.d.task; ∀ h : Party G, (t.holders \ insert j D).min = h → ∀ i ∈ t.holders \ D,
    let v := cut (2 ^ 21, 2 ^ 21) (((1, -1) : Twin) • (wideOf (ω.wide h) - y.own))
    padOver i t.holders (holds D X.crew X.d ω'.T ω'.dith i).streams .online + padOver i (t.holders \ insert j D) (fun k => (ω.π i k, ω.π k i)) .online =
      padOver i t.holders (holds D X.crew X.d ω.T ω.dith i).streams .online + padOver i (t.holders \ D) (fun k => (ω.π i k, ω.π k i)) .online +
        if t.attempts = 0 ∧ t.IsLeader j then (if i = j then v else if i = h then -v else 0) else 0
  wide : letI := Bad.of D; ∀ h : Party G, (X.d.task.holders \ insert j D).min = h →
    ω'.wide = if X.d.task.attempts = 0 ∧ X.d.task.IsLeader j then ω.wide ∘ Equiv.swap j h else ω.wide
/-- The points of the parties outside D move by polynomials of the degree of the deal, which are 0 on D and at the places of secrets. -/
def Bent : Prop := letI := Bad.of D; let t := X.d.task; ∀ b, ∃ c : ℕ → Vals, let f := if t.slots = 0 then t.f else Packed.degree t b
  (∀ i ∈ G.members t.committee ∩ D, curve f c (G.point i) = 0) ∧ (∀ s, s = 0 ∨ b = false ∧ s < t.slots → curve f c (Packed.slotAt s) = 0) ∧
  ∀ i ∈ (if t.slots = 0 then t.dealtTo b else Packed.dealtTo t b), i ∉ D →
    (if t.slots = 0 then X.points (ω'.T, ω'.dith) b i else X.pointsK (ω'.T, ω'.dith) b i) =
      (if t.slots = 0 then X.points (ω.T, ω.dith) b i else X.pointsK (ω.T, ω.dith) b i) + curve f c (G.point i)
/-- The patch is a bijection that keeps mass. It bends the points, and on sound draws it keeps all messages. -/
def Works (kind : ∀ {G : Setup}, Task G → Prop) : Prop := ∀ (G : Setup) D j (X : Scene G) (y : Moved G), Due D j X → kind X.d.task →
  Solves D j X.crew X.d X.κ y.total (delta X.d y.total) → let f := coins D j X.crew X.d X.κ y
  Bijective f ∧ ∀ ω, coinLaw G (f ω) = coinLaw G ω ∧ Bent D X ω (f ω) ∧ ((letI := Bad.of D; X.Sound (ω.T, ω.dith)) → Kept D j X y ω (f ω))
def SolvableMake : Prop := Solvable (· matches .keygen _)
def SolvableBatch : Prop := Solvable fun t => t.attempts ≠ 0 ∧ t.slots = 0
def SolvablePacked : Prop := Solvable (·.slots ≠ 0)
def WorksPlain : Prop := Works (·.slots = 0)
def WorksPacked : Prop := Works (·.slots ≠ 0)
/-- All that the comparison of two simulators needs of the patch. -/
def Patches : Prop := SolvableMake ∧ SolvableBatch ∧ SolvablePacked ∧ WorksPlain ∧ WorksPacked
end MoulinHelped.Adaptive.Patch
