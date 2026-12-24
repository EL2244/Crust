import Glaze.Game.Proof.Generated.PlantPlan
import JointTest.Proof.Shares
import Common.Tools.Coupled
import Common.Tools.Ring
/-! # Masked contributions are uniform under their sum

Uniform tables may be drawn again in parts. Under uniform masks for all honest pairs, the honest contributions are uniform among the vectors with their sum. -/
noncomputable section
namespace Glaze.Game.Generated.Plant.Masking
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal

section Tables
variable {ι V : Type} [Fintype ι] [DecidableEq ι] [Fintype V] [Nonempty V]
/-- A place of a uniform table and a uniform value may change roles. -/
theorem mean_swap (r : ι) (Φ : (ι → V) → V → ℝ≥0∞) : mean (Common.unif (ι → V)) (fun W => mean (Common.unif V) (Φ W)) =
    mean (Common.unif V) fun u => mean (Common.unif (ι → V)) fun W => Φ (update W r u) (W r) := by
  let e : (ι → V) × V ≃ (ι → V) × V := Involutive.toPerm (fun z => (update z.1 r z.2, z.1 r)) fun z => by simp
  rw [mean_comm (Common.unif V), ← mean_unif_prod fun z => Φ z.1 z.2, ← mean_unif_equiv e, mean_unif_prod]; rfl
theorem mean_redraw (r : ι) (Ψ : (ι → V) → ℝ≥0∞) : mean (Common.unif (ι → V)) Ψ =
    mean (Common.unif V) fun x => mean (Common.unif (ι → V)) fun W => Ψ (update W r x) := by
  rw [mean_comm, mean_swap r fun W x => Ψ (update W r x)]; simp
theorem mean_mix (P : ι → Prop) [DecidablePred P] (Ψ : (ι → V) → ℝ≥0∞) : mean (Common.unif (ι → V)) Ψ =
    mean (Common.unif (ι → V)) fun a => mean (Common.unif (ι → V)) fun b => Ψ fun c => if P c then a c else b c := by
  let e : (ι → V) × (ι → V) ≃ (ι → V) × (ι → V) := Involutive.toPerm
    (fun z => (fun c => if P c then z.1 c else z.2 c, fun c => if P c then z.2 c else z.1 c)) fun z => by
      ext c <;> dsimp only <;> split_ifs <;> rfl
  have := mean_unif_equiv e fun z => Ψ z.1
  rw [mean_unif_prod, mean_unif_prod] at this
  simp only [mean_const] at this
  exact this.symm
end Tables

/-- Two distributions that lie evenly on one set are equal. -/
theorem eq_of_even {β : Type} {S : β → Prop} {μ μ' : PMF β} (h : ∀ f ∈ μ.support, S f) (e : ∀ f f', S f → S f' → μ f = μ f')
    (h' : ∀ f ∈ μ'.support, S f) (e' : ∀ f f', S f → S f' → μ' f = μ' f') : μ = μ' := by
  obtain ⟨f₀, h₀⟩ := μ.support_nonempty
  have key {ν ν' : PMF β} (a : ∀ f ∈ ν.support, S f) (b : ∀ f f', S f → S f' → ν f = ν f') (b' : ∀ f f', S f → S f' → ν' f = ν' f')
      (l : ν f₀ ≤ ν' f₀) : ν = ν' :=
    Shares.pmf_eq_of_le fun f => by
      by_cases c : S f
      · rw [b f f₀ c (h _ h₀), b' f f₀ c (h _ h₀)]; exact l
      · rw [(PMF.apply_eq_zero_iff ..).2 fun m => c (a f m)]; exact zero_le
  rcases le_total (μ f₀) (μ' f₀) with l | l
  exacts [key h e e' l, (key h' e' e l).symm]

variable {Γ : Setting} {ρ : Row}
theorem trim_add (x y : Part) : trim ρ (x + y) = trim ρ x + trim ρ y := by unfold trim; split_ifs <;> simp
theorem trim_trim (x : Part) : trim ρ (trim ρ x) = trim ρ x := by unfold trim; split_ifs <;> simp
/-- `trim` as an additive map. -/
def trimming (ρ : Row) : Part →+ Part := AddMonoidHom.mk' (trim ρ) trim_add
theorem trim_sum {ι : Type} (s : Finset ι) (x : ι → Part) : trim ρ (∑ i ∈ s, x i) = ∑ i ∈ s, trim ρ (x i) := map_sum (trimming ρ) x s
theorem trim_sub (x y : Part) : trim ρ (x - y) = trim ρ x - trim ρ y := map_sub (trimming ρ) x y
theorem trim_zero : trim ρ 0 = 0 := map_zero (trimming ρ)
theorem signed_pad {H : Finset (Party Γ.ρ)} {i} (hi : i ∈ H) (w : Party Γ.ρ × Party Γ.ρ → Part) :
    signed H i (fun l => w (min i l, max i l)) = Shares.padsOf H w i := by
  rw [Shares.padsOf, if_pos hi, Shares.padOf, ← add_sum_erase _ _ hi, signed]
  simp only [lt_irrefl, if_false, zero_add]
  refine sum_congr rfl fun j hj => ?_
  rcases lt_or_gt_of_ne (ne_of_mem_erase hj) with c | c
  · simp [c, c.not_gt, c.le]
  · simp [c, c.le]
theorem signed_split (C : Finset (Party Γ.ρ)) (i) (r : Party Γ.ρ → Part) : signed univ i r = signed C i r + signed Cᶜ i r := by
  unfold signed
  rw [← sum_union (disjoint_of_subset_left (erase_subset ..) (disjoint_of_subset_right (erase_subset ..) disjoint_compl_right)),
    ← erase_union_distrib, union_compl]
theorem signed_congr (S : Finset (Party Γ.ρ)) (i) {r r' : Party Γ.ρ → Part} (h : ∀ l ∈ S, l ≠ i → r l = r' l) : signed S i r = signed S i r' :=
  sum_congr rfl fun l hl => by rw [h l (mem_of_mem_erase hl) (ne_of_mem_erase hl)]

/-- **Masked contributions are uniform under their sum.** -/
theorem parts_coupled (C : Finset (Party Γ.ρ)) {j} (hj : j ∉ C) (b : Party Γ.ρ → Part) :
    Coupled (fun (w : Party Γ.ρ × Party Γ.ρ → Part) (p : Party Γ.ρ → Part) =>
        ∀ i ∉ C, trim Γ.ρ (b i + signed Cᶜ i fun l => w (min i l, max i l)) = p i) 1 0 (Common.unif _)
      (given (Common.unif (Party Γ.ρ → Part)) fun p => (∀ l, trim Γ.ρ (p l) = p l) ∧ ∑ l ∈ Cᶜ, p l = trim Γ.ρ (∑ l ∈ Cᶜ, b l)) := by
  set test : (Party Γ.ρ → Part) → Prop := fun p => (∀ l, trim Γ.ρ (p l) = p l) ∧ ∑ l ∈ Cᶜ, p l = trim Γ.ρ (∑ l ∈ Cᶜ, b l) with ht
  let φ (w : Party Γ.ρ × Party Γ.ρ → Part) (i) : Part := if i ∈ C then 0 else trim Γ.ρ (b i + Shares.padsOf Cᶜ w i)
  let ψ (p : Party Γ.ρ → Part) (i) : Part := if i ∈ C then 0 else p i
  let S (f : Party Γ.ρ → Part) : Prop := (∀ l ∈ C, f l = 0) ∧ test f
  have inS (w) : S (φ w) := by
    refine ⟨fun l hl => if_pos hl, fun l => ?_, ?_⟩
    · simp only [φ]; split_ifs; exacts [trim_zero, trim_trim _]
    · rw [sum_congr rfl fun l hl => if_neg (mem_compl.1 hl), ← trim_sum, sum_add_distrib,
        sum_congr (f := Shares.padsOf Cᶜ w) (g := Shares.padOf Cᶜ w) rfl fun l hl => if_pos hl, Shares.sum_padOf, add_zero]
  have mass : (Common.unif (Party Γ.ρ → Part)).toOuterMeasure {p | test p} ≠ 0 :=
    event_ne_zero_iff.2 ⟨φ 0, (inS 0).2, by simp [unif_apply]⟩
  have gap {f f'} (a : S f) (a' : S f') : Shares.Sums Cᶜ 0 (f - f') :=
    ⟨fun l hl => by simp [a.1 l (by simpa using hl), a'.1 l (by simpa using hl)], by simp [sum_sub_distrib, a.2.2, a'.2.2]⟩
  have law : (Common.unif _).map φ = (given (Common.unif _) test).map ψ := by
    refine eq_of_even (S := S) (fun f hf => ?_) (fun f f' a a' => ?_) (fun f hf => ?_) fun f f' a a' => ?_
    · obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hf
      exact inS w
    · obtain ⟨e, he⟩ := Shares.padsOf_onto (mem_compl.2 hj) (gap a a')
      rw [← mean_ind_eq, ← mean_ind_eq, mean_map, mean_map, ← mean_unif_equiv (Equiv.addRight e)]
      refine mean_congr _ fun w _ => ind_congr ?_
      have : φ (w + e) = φ w + (f - f') := funext fun i => by
        simp only [φ, Shares.padsOf_add, he, Pi.add_apply, Pi.sub_apply]
        split_ifs with c
        · simp [a.1 i c, a'.1 i c]
        · rw [← add_assoc, trim_add, trim_sub, a.2.1, a'.2.1]
      rw [Equiv.coe_addRight, this]
      exact ⟨fun h => by rw [eq_sub_of_add_eq h]; abel, fun h => by rw [h]; abel⟩
    · obtain ⟨p, hp, rfl⟩ := (PMF.mem_support_map_iff ..).1 hf
      have t := given_passes mass hp
      refine ⟨fun l hl => if_pos hl, fun l => ?_, (sum_congr rfl fun l hl => if_neg (mem_compl.1 hl)).trans t.2⟩
      simp only [ψ]; split_ifs; exacts [trim_zero, t.1 l]
    · rw [← mean_ind_eq, ← mean_ind_eq, mean_map, mean_map]
      refine (ENNReal.mul_right_inj mass (event_ne_top _ _)).1 ?_
      rw [mul_mean_given, mul_mean_given, ← mean_unif_equiv (Equiv.addRight (f - f'))]
      refine mean_congr _ fun p _ => ?_
      have t : test (p + (f - f')) ↔ test p := by
        simp only [ht, Pi.add_apply, Pi.sub_apply, trim_add, trim_sub, a.2.1, a'.2.1, add_left_inj, sum_add_distrib, sum_sub_distrib,
          a.2.2, a'.2.2, sub_self, add_zero]
      have : ψ (p + (f - f')) = ψ p + (f - f') := funext fun i => by
        simp only [ψ, Pi.add_apply, Pi.sub_apply]
        split_ifs with c
        · simp [a.1 i c, a'.1 i c]
        · rfl
      simp only [Equiv.coe_addRight, this, t]
      rw [ind_congr (p' := ψ p = f') ⟨fun h => by rw [eq_sub_of_add_eq h]; abel, fun h => by rw [h]; abel⟩]
      congr
  refine (Coupled.of_eq law).of_map.mono (fun w p e i hi => ?_) le_rfl le_rfl
  have := congrFun e i
  simp only [φ, ψ, if_neg hi] at this
  rwa [signed_pad (mem_compl.2 hi)]

end Glaze.Game.Generated.Plant.Masking
