import Ml87.Glaze.Centred.Game.Proof.Pool.SplitCell
-- A copy of `Glaze.Centred.Game.Proof.Pool.SplitLaw` at the constants of ML-DSA-87.
/-! # The distribution of the padded shares -/
noncomputable section
namespace Glaze.Game.Hybrid.Apart
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} (C : Finset (Party Γ.ρ))

/-- Shares of the key and of the five MACs. -/
abbrev Macs := Ext × Ext × (Fin 4 → Ext)
/-- The part of the MACs that is the key times the value. -/
def shear (Δ : Ext) : Score × Four →+ Macs :=
  .mk' (fun z => (0, z.1 • Δ, fun j => z.2 j • Δ)) fun a b => by ext <;> simp [add_mul]
def build (Δ : Ext) (e : Score) (μ : Four) (g : Macs) : Coin := (e, μ, g + shear Δ (e, μ))
/-- The sum of the shares that are named for the coordinator and the cheaters. -/
def Lot.off (d : Lot Γ) : Coin := d.named d.last + ∑ l ∈ d.set ∩ C, d.named l
/-- The sum of the shares that read neither `E` nor `μ`. -/
def Lot.target (d : Lot Γ) (Δ : Ext) : Macs := (Δ, 0, 0) + shear Δ ((d.off C).1, (d.off C).2.1) - (d.off C).2.2
def Lot.built (d : Lot Γ) (Δ : Ext) (r : Party Γ.ρ → Score) (μ : Party Γ.ρ → Four) (g : Party Γ.ρ → Macs) (j : Party Γ.ρ) : Coin :=
  if j ∈ d.set \ C then build Δ (d.moved C r j) (μ j) (g j) else 0

theorem signed_eq (H : Finset (Party Γ.ρ)) (m : Pads Γ) {i : Party Γ.ρ} (hi : i ∈ H) :
    (signed H i fun l => m (min i l, max i l)) = Shares.padOf H m i := by
  rw [signed, Shares.padOf, ← add_sum_erase _ _ hi]
  simp only [lt_irrefl, if_false, zero_add]
  refine sum_congr rfl fun j hj => ?_
  rcases lt_or_gt_of_ne (ne_of_mem_erase hj) with a | a
  · simp [a, a.not_gt, a.le]
  · simp [a, a.le]
theorem parts_eq (d : Lot Γ) (u : Party Γ.ρ → Coin) (m : Pads Γ) :
    parts C d u m = (fun i => if i ∈ d.set \ C then u i else 0) + Shares.padsOf (d.set \ C) m := by
  funext i
  by_cases c : i ∈ d.set \ C
  · simp only [parts, Shares.padsOf, Pi.add_apply, c, if_true, signed_eq _ m c]
  · simp only [parts, Shares.padsOf, Pi.add_apply, c, if_false, add_zero]
variable {C} {d : Lot Γ} (hd : d.last ∈ d.set \ C)
theorem sum_split {G : Type} [AddCommGroup G] (S : Finset (Party Γ.ρ)) (f : Party Γ.ρ → G) :
    ∑ l ∈ S, f l = ∑ l ∈ S \ C, f l + ∑ l ∈ S ∩ C, f l := by
  rw [← sum_union (disjoint_sdiff_inter S C), sdiff_union_inter]
include hd
theorem sum_parts (x : Coin) (m : Pads Γ) : ∑ i ∈ d.set \ C, parts C d (d.shares x) m i = x - d.off C := by
  have a : ∑ i ∈ d.set, d.shares x i = x - d.named d.last := by
    rw [← add_sum_erase _ _ (mem_sdiff.1 hd).1, sum_congr rfl fun i hi => show d.shares x i = d.named i from
      update_of_ne (ne_of_mem_erase hi) .., Lot.shares, update_self, ← add_sum_erase _ d.named (mem_sdiff.1 hd).1]; abel
  have b : ∑ i ∈ d.set ∩ C, d.shares x i = ∑ i ∈ d.set ∩ C, d.named i := sum_congr rfl fun i hi =>
    update_of_ne (fun e : i = d.last => (mem_sdiff.1 hd).2 (e ▸ (mem_inter.1 hi).2)) ..
  rw [sum_congr rfl fun i hi => show parts C d (d.shares x) m i = d.shares x i + Shares.padOf (d.set \ C) m i by
    rw [parts, if_pos hi, signed_eq _ m hi], sum_add_distrib, Shares.sum_padOf, add_zero, Lot.off, ← b, ← sub_sub, eq_sub_iff_add_eq, ← sum_split, a]
theorem sum_moved (r : Party Γ.ρ → Score) : ∑ i ∈ d.set \ C, d.moved C r i = ∑ i ∈ d.set, r i - (d.off C).1 := by
  obtain ⟨j, hj⟩ := min_of_mem hd
  simp only [Lot.moved, hj, WithTop.coe_eq_coe, sum_sub_distrib, sum_ite_eq, if_pos (mem_of_min hj), Lot.off, Prod.fst_add, Prod.fst_sum]
  rw [sum_split (C := C) d.set r]; abel
theorem level_parts : Level (d.set \ C) ((Common.unif (Pads Γ)).bind fun m => (Γ.row d.order.row).values.map fun x => parts C d (d.shares x) m) := by
  refine ⟨fun a ha i hi => ?_, fun δ z s => ext_mean fun φ => ?_⟩
  · obtain ⟨m, -, ha⟩ := (PMF.mem_support_bind_iff ..).1 ha
    obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 ha
    exact if_neg hi
  · obtain ⟨e, rfl⟩ := Shares.padsOf_onto hd ⟨z, s⟩
    simp only [mean_map, mean_bind]
    rw [← mean_unif_equiv (Equiv.addRight e) fun m => mean (Γ.row d.order.row).values fun x => φ (parts C d (d.shares x) m)]
    simp only [Equiv.coe_addRight, parts_eq, Shares.padsOf_add, add_assoc]
omit hd in
theorem sharing_shift (S : Finset (Party Γ.ρ)) {r : ℕ} (δ : Party Γ.ρ → Score) (h : ∑ i ∈ S, δ i = 0) : (sharing S r).map (· + δ) = sharing S r := by
  refine (PMF.map_bind ..).trans (congrArg _ (funext fun E => given_shift δ fun a => ?_))
  simp only [Pi.add_apply, sum_add_distrib, h, add_zero]
/-- The padded shares from the four draws. -/
def Lot.law (C : Finset (Party Γ.ρ)) (d : Lot Γ) : PMF (Party Γ.ρ → Coin) :=
  (Common.unif Ext).bind fun Δ => (Common.unif (Party Γ.ρ → Macs)).bind fun f => (sharing d.set d.order.row).bind fun r =>
    (Common.unif (Party Γ.ρ → Four)).map fun μ => d.built C Δ r μ (mend (d.set \ C) d.last (d.target C Δ) f)
theorem level_law : Level (d.set \ C) (d.law C) := by
  refine ⟨fun a ha i hi => ?_, fun δ z s => ext_mean fun φ => ?_⟩
  · simp only [Lot.law, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at ha
    obtain ⟨_, -, _, -, _, -, _, -, rfl⟩ := ha
    exact if_neg hi
  · simp only [Lot.law, mean_map, mean_bind]
    refine mean_congr _ fun Δ _ => ?_
    let δ' (j) : Macs := (δ j).2.2 - shear Δ ((δ j).1, (δ j).2.1)
    have z' : ∀ j ∉ d.set \ C, δ' j = 0 := fun j hj => by simp only [δ', z j hj]; exact sub_eq_zero.2 (map_zero _).symm
    have s' : ∑ j ∈ d.set \ C, δ' j = 0 := by
      simp only [δ', sum_sub_distrib, ← map_sum, ← prod_mk_sum, ← Prod.fst_sum, ← Prod.snd_sum, s]; exact sub_eq_zero.2 (map_zero _).symm
    have c : ∀ l ∈ d.set ∩ C, (δ l).1 = 0 := fun l hl => by rw [z l fun h => (mem_sdiff.1 h).2 (mem_inter.1 hl).2]; rfl
    have s₁ : ∑ j ∈ d.set, (δ j).1 = 0 := by rw [sum_split (C := C), sum_eq_zero c, ← Prod.fst_sum, s]; exact add_zero _
    refine Eq.trans ?_ (mean_unif_equiv (Equiv.addRight δ') _)
    refine mean_congr _ fun f _ => ?_
    conv_rhs => rw [← sharing_shift d.set _ s₁, mean_map]
    refine mean_congr _ fun r _ => Eq.trans ?_ (mean_unif_equiv (Equiv.addRight fun j => (δ j).2.1) _)
    refine mean_congr _ fun μ _ => congrArg φ (funext fun j => ?_)
    have m := mend_add hd (d.target C Δ) f z'
    rw [s', add_zero] at m
    have e : d.moved C (r + fun j => (δ j).1) j = d.moved C r j + (δ j).1 := by
      simp only [Lot.moved, Pi.add_apply]
      rw [sum_congr rfl fun l hl => by rw [c l hl, add_zero]]; abel
    simp only [Equiv.coe_addRight, m, Lot.built, Pi.add_apply, e]
    split_ifs with h
    · refine Prod.ext rfl (Prod.ext rfl ?_)
      simp only [build, Prod.snd_add, δ', ← Prod.mk_add_mk, map_add]; abel
    · rw [z j h, add_zero]
theorem sum_law : ((d.law C).map fun a => ∑ i ∈ d.set \ C, a i) = (Γ.row d.order.row).values.map (· - d.off C) := by
  refine ext_mean fun φ => ?_
  have pass (E : Score) : ∀ r ∈ (given (Common.unif (Party Γ.ρ → Score)) fun u => ∑ l ∈ d.set, u l = E).support, ∑ l ∈ d.set, r l = E :=
    fun r hr => given_passes (event_ne_zero_iff.2 ⟨Pi.single d.last E, by
      simp [sum_pi_single', (mem_sdiff.1 hd).1], by simp⟩) hr
  have total (Δ r μ f) : ∑ i ∈ d.set \ C, d.built C Δ r μ (mend (d.set \ C) d.last (d.target C Δ) f) i =
      build Δ (∑ i ∈ d.set, r i) (∑ i ∈ d.set \ C, μ i + (d.off C).2.1) (Δ, 0, 0) - d.off C := by
    rw [sum_congr rfl fun i hi => show d.built C Δ r μ _ i = _ from if_pos hi]
    simp only [build, ← prod_mk_sum, sum_add_distrib, ← map_sum, sum_mend hd, sum_moved hd, Lot.target]
    refine Prod.ext rfl (Prod.ext (add_sub_cancel_right ..).symm ?_)
    have : ((∑ i ∈ d.set, r i), ∑ i ∈ d.set \ C, μ i + (d.off C).2.1) =
      (∑ i ∈ d.set, r i - (d.off C).1, ∑ i ∈ d.set \ C, μ i) + ((d.off C).1, (d.off C).2.1) := by simp
    simp only [Prod.snd_sub, this, map_add]; abel
  have one (Δ : Ext) (E : Score) : (mean (Common.unif (Party Γ.ρ → Four)) fun μ =>
      φ (build Δ E (∑ i ∈ d.set \ C, μ i + (d.off C).2.1) (Δ, 0, 0) - d.off C)) =
      mean (Common.unif Four) fun μ => φ (build Δ E μ (Δ, 0, 0) - d.off C) := by
    rw [← unif_sum hd (d.off C).2.1, mean_map]
  simp only [Lot.law, mean_map, mean_bind, total, mean_const, sharing, Row.values, mean_bind', mean_pure', one]
  rw [mean_comm]
  refine mean_congr _ fun E _ => ?_
  rw [mean_comm (Common.unif Four)]
  refine mean_congr _ fun Δ _ => (mean_congr _ fun r hr => by rw [pass _ r hr]).trans ((mean_const ..).trans ?_)
  refine mean_congr _ fun μ _ => congrArg φ ?_
  simp [build, shear]
/-- **The padded shares are made of the four draws.** -/
theorem parts_law : ((Common.unif (Pads Γ)).bind fun m => (Γ.row d.order.row).values.map fun x => parts C d (d.shares x) m) = d.law C := by
  refine (level_parts hd).eq hd (level_law hd) ?_
  simp only [sum_law hd, PMF.map_bind, PMF.map_comp, comp_def, sum_parts hd, PMF.bind_const]
end Glaze.Game.Hybrid.Apart
