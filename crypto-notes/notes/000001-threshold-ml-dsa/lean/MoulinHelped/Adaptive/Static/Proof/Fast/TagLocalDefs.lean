-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.TagLocalDefs`.
import MoulinHelped.Adaptive.Static.Model.Claims
open MoulinMajority MoulinMajority.Check
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Tags
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open scoped ENNReal

abbrev Elt := Kp × Kq
def row (x : ℕ → Elt) : Vals := cut (64, 128) fun k => (nth (coords (x (k / 8)).1) (k % 8), nth (coordsq (x (k / 16)).2) (k % 16))
def recGap (tk v₀ : Elt) (v : Vals) : Vals := cat (2944, 1280) 0 (cat (8, 16) (narrow v₀) (cat (8, 16) (narrow tk)
  (byCoef (369, 81) fun b => (if b = 0 then v₀ else shareBlock v b) * tk)))
def errors (x v : Vals) (ε : Elt) : Vals := cat (5912, 2608) (x - v) (narrow ε)
def Dirty4 (e : Vals) : Prop := ∃ g, (e g).1 ≠ 0
def Dirty8 (e : Vals) : Prop := ∃ g, (e g).2 ≠ 0
def xOf (tk v₀ : Elt) (v e : Vals) (r : Elt) : Elt := let y := v + recGap tk v₀ v + e
  wide (skip (5912, 2608) e) + combineBy r fun b => shareBlock y b * tagKey y - tagAt y b
def Root (e : Vals) (r : Elt) : Prop := let B := combineBy r (shareBlock e); let c := wide (skip (5912, 2608) e) - combineBy r (tagAt e)
  Dirty4 e ∧ (r.1 = 0 ∨ B.1 = 0 ∧ (tagKey e).1 = 0 ∧ c.1 = 0) ∨ Dirty8 e ∧ (r.2 = 0 ∨ B.2 = 0 ∧ (tagKey e).2 = 0 ∧ c.2 = 0)
def Fitted {ι : Type} (x : ι → ℕ) (s : Finset ι) (f : ℕ) (m : ι → Vals) : Prop := ∃ c, ∀ j ∈ s, cut (5960, 2704) (m j) = curve f c (x j)
def Hidden {ι : Type} (x : ι → ℕ) (s : Finset ι) (f : ℕ) (m : ι → Vals) (r : Elt) : Prop :=
  ¬ Fitted x s f m ∧ ∃ y, ∀ j ∈ s, fitSum (5960, 2704) r (m j) = curve f y (x j)
def more (r : Elt) (o : OutputShares) : Vals := fitSum (5960, 2704) r (cat (5912, 2608) (o .keyMask) (o .tagTest))
def picked (hand : Prop) (k : ℕ) (e u : Vals) : Vals := let p (n : ℕ) := if k = 3 then n < 2 ∨ n = 6 ∧ hand else n = k
  only (fun n => (p n ∧ (k = 5 → Dirty4 e), p n ∧ (k = 5 → Dirty8 e))) u
def noted (hand : Prop) (k : ℕ) (r : Elt) (e u : Vals) : Vals := let u := picked hand k e u
  if hand ∧ k ≠ 3 then u - cat (48, 96) 0 (fitSum (5960, 2704) r (cat (5912, 2608) 0 u)) else u

def makeGap (tk v₀ : Elt) (τ : Vals) (o : OutputShares) : OutputShares := Pi.single .macKeys (skip (2944, 1280) (recGap tk v₀ (cut (2944, 1280) (keyWithMasks o)))) + Pi.single .tagTest τ
end MoulinHelped.Adaptive.Tags
