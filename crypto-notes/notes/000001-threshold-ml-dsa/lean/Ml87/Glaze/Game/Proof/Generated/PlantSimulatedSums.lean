import Ml87.Glaze.Game.Proof.Generated.PlantPlan
import Ml87.Glaze.Game.Proof.Generated.PickView
import Ml87.Glaze.Game.Proof.Generated.PickNoise
import Ml87.Glaze.Common.Tools.Product
import Ml87.Glaze.Common.Tools.Given
import Ml87.Glaze.Common.Tools.Ring
-- A copy of `Glaze.Game.Proof.Generated.PlantSimulatedSums` at the constants of ML-DSA-87.
/-! # The draws, and the two sums of the honest openings -/
noncomputable section
namespace Glaze.Game.Generated.Plant.Simulating
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} (C : Finset (Party Γ.ρ))

theorem indep_total {ι β : Type} [Fintype ι] [AddCommMonoid β] (p : PMF β) (S : Finset ι) (g : β → ℝ≥0∞) :
    mean (indep fun _ : ι => p) (fun ψ => g (∑ l ∈ S, ψ l)) = mean (Pick.total #S p) g := by
  induction S using Finset.induction_on generalizing g with
  | empty => simp [Pick.total_zero]
  | insert j S hj ih =>
    rw [card_insert_of_notMem hj, Pick.total_succ, Pick.mean_conv, indep_update _ j]
    simp only [mean_bind, mean_map, sum_insert hj, update_self, ← ih]
    rw [mean_comm]
    refine mean_congr _ fun a _ => mean_congr _ fun y _ => ?_
    rw [sum_congr rfl fun l hl => update_of_ne (ne_of_mem_of_not_mem hl hj) a y]
theorem fullDraw_fst : (fullDraw C).map (·.1) = drawing (summed Γ.ρ #Cᶜ) := ext_mean fun g => by
  simp only [fullDraw, drawing, summed, mean_bind', mean_pure', mean_map]
  refine mean_congr _ fun a _ => mean_congr _ fun d _ => ?_
  rw [mean_comm]
  exact (indep_total (ownNoise Γ.ρ) Cᶜ fun y => mean (Common.unif (PairKeys Γ.ρ)) fun K =>
    g (a, ⟨d.piece, update d.estimate ∅ (if Γ.ρ.α₀ = none then 0 else ∑ U, d.piece U + y)⟩, K)).trans (mean_map ..)
theorem draws_eq (R : ℕ) : (each R fun _ => fullDraw C).map (fun X r => (X r).1) = draws C R := by
  rw [draws, ← fullDraw_fst, ← Subgaussian.pi_eq_each, ← Subgaussian.pi_eq_each, Subgaussian.pi_map]
/-- `u₀` holds the pieces and the noises of the honest parties. -/
def Formed (x : Full Γ) : Prop := x.1.2.1.estimate ∅ = if Γ.ρ.α₀ = none then 0 else ∑ U, x.1.2.1.piece U + ∑ l ∈ Cᶜ, x.2 l
theorem formed {R : ℕ} {X} (h : X ∈ (each R fun _ => fullDraw C).support) (r) : Formed C (X r) := by
  have h' : X r ∈ (fullDraw C).support := fun z => h (by rw [each_apply]; exact prod_eq_zero (mem_univ r) z)
  obtain ⟨x, -, h'⟩ := (PMF.mem_support_bind_iff ..).1 h'
  obtain ⟨ψ, -, h'⟩ := (PMF.mem_support_bind_iff ..).1 h'
  rw [(PMF.mem_support_pure_iff ..).1 h']
  simp only [Formed, update_self]
theorem trim_trim (x : Part) : trim Γ.ρ (trim Γ.ρ x) = trim Γ.ρ x := by unfold trim; split <;> rfl
theorem trim_sum {ι : Type} (S : Finset ι) (f : ι → Part) : trim Γ.ρ (∑ l ∈ S, f l) = ∑ l ∈ S, trim Γ.ρ (f l) := by
  unfold trim; split
  · exact Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum])
  · rfl
/-- What the honest openings sum to, for the masks `M` shared with corrupt parties. -/
def goal (x : Full Γ) (M : Part) : Part := let σ := ∑ l ∈ Cᶜ, ∑ U with Deals l U, x.1.2.1.piece U
  trim Γ.ρ ((modPair (σ + ∑ l ∈ Cᶜ, x.2 l), image x.1.1.2 σ) + M)
/-- `u₀` less the pieces that corrupt parties deal. -/
def rest₀ (e : Early Γ.ρ) : Pair := e.2.1 - ∑ l ∈ C, ∑ U with Deals l U, (e.2.2 l).elim 0 (·.1.piece U)
def first (e : Early Γ.ρ) (c : Part) : Residue := (trim Γ.ρ (modPair (rest₀ C e) + c.1, 0)).1
/-- The shift that the simulator names. -/
def named (e : Early Γ.ρ) (c : Part) : Pair := centredPair (first C e c) - rest₀ C e - (0, centred c.2)
variable {C}
theorem not_mem_of_deals {l : Party Γ.ρ} {U : PieceSet Γ.ρ} (h : Deals l U) : l ∉ U.1 := mem_compl.1 (mem_of_min h)
/-- Each piece has one dealer. -/
theorem sum_deals (lt : Γ.ρ.T < Γ.ρ.N) (f : PieceSet Γ.ρ → Pair) : ∑ l, ∑ U with Deals l U, f U = ∑ U, f U := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun U _ => ?_
  have ne : U.1ᶜ.Nonempty := card_pos.1 (by rw [card_compl, U.2, Fintype.card_fin]; omega)
  obtain ⟨a, ha⟩ := min_of_nonempty ne
  rw [sum_eq_single a (fun b _ hb => if_neg fun e => hb (WithTop.coe_injective (e.symm.trans ha))) (fun h => (h (mem_univ a)).elim)]
  exact if_pos ha
theorem rest₀_early (x : Drawn Γ.ρ) : rest₀ C (early C x) = x.2.1.estimate ∅ - ∑ l ∈ C, ∑ U with Deals l U, x.2.1.piece U := by
  refine congrArg (_ - ·) (sum_congr rfl fun l hl => sum_congr rfl fun U hU => ?_)
  simp only [early, if_pos hl, Option.elim, Deal.heldBy, if_neg (not_mem_of_deals (mem_filter.1 hU).2)]
theorem sums {x : Full Γ} (h : Formed C x) (lt : Γ.ρ.T < Γ.ρ.N) {y : Part} (hy : trim Γ.ρ y = y) (M : Part) :
    let e := early C x.1; let c := y + trim Γ.ρ M
    (first C e c, (begun₃ x.1 (named C e c)).1.1.2 + image e.1.2 (centredPair (first C e c))) = goal C x M + y := by
  intro e c
  have all := (sum_add_sum_compl C _).trans (sum_deals lt x.1.2.1.piece)
  have last : image x.1.1.2 (0, centred c.2) = c.2 := by simp [image, modq_zero, app_zero, modq_centred]
  have key : (shift x.1.2.1 (named C e c)).secret =
      ∑ l ∈ Cᶜ, ∑ U with Deals l U, x.1.2.1.piece U - centredPair (first C e c) + (0, centred c.2) := by
    simp only [Deal.secret, shift, update_self, named, e, rest₀_early, ← all]; abel
  refine Prod.ext ?_ ?_
  · simp only [first, e, rest₀_early, c, goal, trim] at hy ⊢
    rw [h]
    split
    · next z => rw [if_pos z] at hy; rw [← hy]; simp
    · rw [← all, add_assoc, add_sub_cancel_left]; simp only [Prod.fst_add]; abel
  · show image x.1.1.2 (shift x.1.2.1 (named C e c)).secret + image x.1.1.2 _ = _
    rw [key, image_add, image_sub, last]
    simp only [c, goal, trim]
    split <;> simp only [Prod.snd_add] <;> abel
/-- Openings with a given sum exist, so each draw has the sum. -/
theorem given_sum {i : Party Γ.ρ} (hi : i ∉ C) (z : Part) {p} (hp : p ∈ (given (Common.unif (Party Γ.ρ → Part)) fun p =>
    (∀ l, trim Γ.ρ (p l) = p l) ∧ ∑ l ∈ Cᶜ, p l = trim Γ.ρ z).support) : (∀ l, trim Γ.ρ (p l) = p l) ∧ ∑ l ∈ Cᶜ, p l = trim Γ.ρ z := by
  refine given_passes (test := fun p : Party Γ.ρ → Part => (∀ l, trim Γ.ρ (p l) = p l) ∧ ∑ l ∈ Cᶜ, p l = trim Γ.ρ z)
    (event_ne_zero_iff.2 ⟨Pi.single i (trim Γ.ρ z), And.intro (fun l => ?_) ?_, PMF.mem_support_uniformOfFintype _⟩) hp
  · rw [Pi.single_apply]; split
    · exact trim_trim z
    · unfold trim; split <;> rfl
  · rw [sum_pi_single', if_pos (mem_compl.2 hi)]
theorem clear_iff (h : Unweighted Γ.Δ) (test) (d : Deal Γ.ρ) (u : Pair) (i) :
    Clear Γ.Δ test (shift ⟨(d.heldBy i).piece, update (d.heldBy i).estimate ∅ 0⟩ u) i = Clear Γ.Δ test d i := by
  have e (S) : Γ.Δ.rest ⟨(d.heldBy i).piece, update (d.heldBy i).estimate ∅ 0⟩ S i = Γ.Δ.rest d S i := by
    have : Deal.heldBy ⟨(d.heldBy i).piece, update (d.heldBy i).estimate ∅ 0⟩ i =
        ⟨(d.heldBy i).piece, update (d.heldBy i).estimate ∅ 0⟩ := by
      simp only [Deal.heldBy, Deal.mk.injEq]
      refine ⟨funext fun U => by split <;> rfl, funext fun G => ?_⟩
      by_cases z : G = ∅
      · subst z; simp
      · by_cases a : i ∈ G <;> simp [z, a]
    rw [Dealer.rest, this, h]; rfl
  rw [Pick.clear_shift h]; simp only [Clear, e]

end Glaze.Game.Generated.Plant.Simulating
