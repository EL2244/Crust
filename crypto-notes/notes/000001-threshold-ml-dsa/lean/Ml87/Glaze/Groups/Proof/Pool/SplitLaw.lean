import Ml87.Glaze.Common.Ladder.Proof.Each
import Ml87.Glaze.Groups.Proof.Pool.SplitCell
-- A copy of `Ml87.Glaze.Joined.Proof.Pool.SplitLaw` for keys on small groups.
/-! # The distribution of the padded shares, given the links -/
noncomputable section
namespace Glaze.Game.Joined.Hybrid.Apart
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Glaze.Game.Hybrid.Apart
open Finset hiding image
variable {Γ : Setting}

/-- A link that was sent: the honest members, the sender, the columns and the value. -/
abbrev Seen (Γ : Setting) := Finset (Party Γ.ρ) × Party Γ.ρ × Columns × Four
/-- The pads, given the links. -/
def posterior : List (Seen Γ) → PMF (Pads Γ)
  | [] => Common.unif _
  | x :: h => given (posterior h) fun m => linking x.2.2.1 (padded x.1 m x.2.1) = x.2.2.2
theorem given_keeps {G : Type} [AddCommGroup G] {μ : PMF G} {test : G → Prop} (δ : G) (hμ : μ.map (· + δ) = μ)
    (h : ∀ a, test (a + δ) ↔ test a) : (given μ test).map (· + δ) = given μ test := by
  have back (p : PMF G) (b : G) : p.map (· + δ) b = p (b - δ) := by
    rw [PMF.map_apply, tsum_eq_single (b - δ) fun a ha => if_neg fun e => ha (by rw [e]; abel), if_pos (by abel)]
  by_cases z : μ.toOuterMeasure {x | test x} = 0
  · rw [given_of_null z, hμ]
  · refine PMF.ext fun b => ?_
    rw [back, given_apply z, given_apply z, ← h (b - δ), sub_add_cancel, ← back μ, hμ]
theorem padded_add (H : Finset (Party Γ.ρ)) (m e : Pads Γ) (i : Party Γ.ρ) : padded H (m + e) i = padded H m i + padded H e i := by
  simp only [padded, signed, ← sum_add_distrib, Pi.add_apply]
  exact sum_congr rfl fun l _ => by split_ifs <;> abel
theorem posterior_shift {h : List (Seen Γ)} {lam : Columns} (all : ∀ x ∈ h, x.2.2.1 = lam) (e : Pads Γ) (he : ∀ c, linking lam (e c) = 0) :
    (posterior h).map (· + e) = posterior h := by
  induction h with
  | nil => exact unif_map_equiv (Equiv.addRight e)
  | cons x h ih =>
    refine given_keeps e (ih fun y hy => all y (.tail _ hy)) fun m => ?_
    have : linking lam (padded x.1 e x.2.1) = 0 := by simp only [padded, signed, map_sum, apply_ite (linking lam), map_neg, he, neg_zero, ite_self, sum_const_zero]
    rw [all x (.head _), padded_add, map_add, this, add_zero]
theorem padded_fst {H : Finset (Party Γ.ρ)} (m : Pads Γ) {i : Party Γ.ρ} (hi : i ∈ H) :
    (padded H m i).1 = Shares.padOf H (fun c => (m c).1) i := by
  rw [padded, signed, Prod.fst_sum, Shares.padOf, ← add_sum_erase _ _ hi]
  simp only [lt_irrefl, if_false, zero_add]
  refine sum_congr rfl fun j hj => ?_
  rcases lt_or_gt_of_ne (ne_of_mem_erase hj) with a | a
  · simp [a, a.not_gt, a.le]
  · simp [a, a.le]
theorem parts_eq (H : Finset (Party Γ.ρ)) (u : Party Γ.ρ → Four) (m : Pads Γ) :
    parts H u m = (fun i => if i ∈ H then u i else 0) + Shares.padsOf H fun c => (m c).1 := by
  funext i
  by_cases c : i ∈ H
  · simp only [parts, Shares.padsOf, Pi.add_apply, c, if_true, padded_fst m c]
  · simp only [parts, Shares.padsOf, Pi.add_apply, c, if_false, add_zero]
/-- The padded shares from the shares of the four coins. -/
def Lot.built (d : Lot Γ) (r : Fin 4 → Party Γ.ρ → Score) (i : Party Γ.ρ) : Four := if i ∈ d.crew then (r · i) else 0
variable {d : Lot Γ} {last : Party Γ.ρ} (hd : last ∈ d.crew) (named : Party Γ.ρ → Four)
theorem level_law : Level d.crew ((each 4 d.sharing).map d.built) := by
  refine ⟨fun a ha i hi => ?_, fun δ z s => ?_⟩
  · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 ha
    exact if_neg hi
  · have one (q : Fin 4) : (d.sharing q).map (· + (δ · q)) = d.sharing q := by
      refine (PMF.map_bind ..).trans (congrArg _ (funext fun E => given_shift _ fun a => ?_))
      simp only [Pi.add_apply, sum_add_distrib, ← Finset.sum_apply, s, Pi.zero_apply, add_zero]
    conv_rhs => rw [← funext one, Ladder.each_map]
    simp only [PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun r => funext fun i => ?_)
    simp only [comp_apply, Lot.built, Pi.add_apply]
    split_ifs with c
    exacts [rfl, by rw [z i c, add_zero]]
include hd
theorem sum_parts (E : Four) (m : Pads Γ) : ∑ i ∈ d.crew, parts d.crew (d.shares last named E) m i = E - d.due := by
  rw [sum_congr rfl fun i hi => show parts d.crew (d.shares last named E) m i = d.shares last named E i + Shares.padOf d.crew (fun c => (m c).1) i by
    rw [parts, if_pos hi, padded_fst m hi], sum_add_distrib, Shares.sum_padOf, add_zero, ← add_sum_erase _ _ hd,
    sum_congr rfl fun i hi => show d.shares last named E i = named i from update_of_ne (ne_of_mem_erase hi) .., Lot.shares, update_self, sub_add_cancel]
theorem sum_law : (((each 4 d.sharing).map d.built).map fun a => ∑ i ∈ d.crew, a i) = d.line.quartet.map (·.1 - d.due) := by
  have one (q : Fin 4) : ((d.sharing q).map fun u => ∑ i ∈ d.crew, u i) = (d.line.coin.map fun E => (E.1 : Score)).map (· - d.due q) := by
    rw [PMF.map_comp]
    refine (PMF.map_bind ..).trans (congrArg _ (funext fun E => ?_))
    refine (bind_congr_support _ fun r hr => ?_).trans (PMF.bind_const ..)
    exact congrArg PMF.pure (given_passes (event_ne_zero_iff.2 ⟨Pi.single last (E.1 - d.due q), by simp [sum_pi_single', hd], by simp⟩) hr)
  have : ((fun a => ∑ i ∈ d.crew, a i) ∘ d.built) = fun r q => ∑ i ∈ d.crew, r q i := by
    funext r q
    simp only [comp_apply, Finset.sum_apply]
    exact sum_congr rfl fun i hi => by rw [Lot.built, if_pos hi]
  rw [PMF.map_comp, this, ← Ladder.each_map 4 d.sharing fun _ u => ∑ i ∈ d.crew, u i, funext one, Ladder.each_map]
  refine ext_mean fun φ => ?_
  simp only [Line.quartet, mean_map, mean_bind', mean_pure', mean_const]
  rfl
/-- **Given links on one set of columns, the padded shares are those of four coins apart.** -/
theorem parts_law {h : List (Seen Γ)} {lam : Columns} (all : ∀ x ∈ h, x.2.2.1 = lam) :
    ((posterior h).bind fun m => d.line.quartet.map fun x => parts d.crew (d.shares last named x.1) m) = (each 4 d.sharing).map d.built := by
  refine Level.eq hd ⟨fun a ha i hi => ?_, fun δ z s => ?_⟩ level_law ?_
  · obtain ⟨m, -, ha⟩ := (PMF.mem_support_bind_iff ..).1 ha
    obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 ha
    exact if_neg hi
  · obtain ⟨e, rfl⟩ := Shares.padsOf_onto hd ⟨z, s⟩
    conv_rhs => rw [← posterior_shift all (fun c => (e c, -linkOf lam (e c) 0)) fun c => by simp [linking, linkOf]]
    simp only [PMF.map_bind, PMF.bind_map, PMF.map_comp, comp_def, parts_eq, add_assoc, ← Shares.padsOf_add]
    rfl
  · simp only [sum_law hd, PMF.map_bind, PMF.map_comp, comp_def, sum_parts hd, PMF.bind_const]
end Glaze.Game.Joined.Hybrid.Apart
