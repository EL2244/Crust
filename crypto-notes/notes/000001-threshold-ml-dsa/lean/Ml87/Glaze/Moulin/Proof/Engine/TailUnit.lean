import Ml87.Glaze.Moulin.Engine.Rules
import Ml87.Glaze.Moulin.Proof.Engine.RulesSpec
import Ml87.Glaze.Moulin.Proof.Engine.FactsPrime
import Ml87.Glaze.Moulin.Proof.Engine.TailDefs
import Ml87.Glaze.Moulin.Proof.Engine.TailUnitMass
import Ml87.Glaze.Moulin.Proof.Engine.TailUnitPoly
-- A copy of `Moulin.Proof.Engine.TailUnit`, cut to what is used here, with no constant changed.
open Common Common.Subgaussian Moulin.Base
noncomputable section
namespace Moulin.Engine.Tail
open Classical Finset Polynomial
open scoped ENNReal
open _root_.Common (gauss)
open Common.Subgaussian (pi)
variable {ι : Type} [Fintype ι]

theorem factor_tail {p n D : ℕ} [Fact p.Prime] (hDn : D ≤ n) {g : (ZMod p)[X]} (hD : D ≤ g.natDegree) (a : ι) :
    mean (Subgaussian.pi fun _ : ι × Fin n => gauss 4.2 0) (fun x => if g ∣ polyOf (fun i => x (a, i)) then 1 else 0) ≤
      (15 / 16) ^ D := by
  let j : Fin D ↪ ι × Fin n := ⟨fun i => (a, i.castLE hDn), fun i i' h => Fin.castLE_injective _ (Prod.mk.inj h).2⟩
  have h := mean_fixed (gauss 4.2 0) (fun b : ℤ => (b : ZMod p)) (c := 15 / 16)
    (fun r => by convert residue_le r) (univ.map j)
    (fun x => g ∣ polyOf (fun i => x (a, i))) fun x y hx hy hxy i hi => by
      obtain ⟨i, -, rfl⟩ := mem_map.1 hi
      refine low_fixed hD hx hy (fun k hk => hxy _ fun hm => ?_) _
      obtain ⟨m, -, hm⟩ := mem_map.1 hm
      have : m.val = k.val := congrArg (·.2.val) hm
      omega
  rwa [card_map, card_univ, Fintype.card_fin] at h

theorem factors_tail {p n D : ℕ} [Fact p.Prime] (hn : n ≠ 0) (hDn : D ≤ n)
    (hD : ∀ g : (ZMod p)[X], Irreducible g → g ∣ X ^ n + 1 → D ≤ g.natDegree) (a : ι) :
    mean (Subgaussian.pi fun _ : ι × Fin n => gauss 4.2 0) (fun x => if ∃ u z : AdjoinRoot (cyc n),
      (∑ i, x (a, i) • AdjoinRoot.root (cyc n) ^ i.val) * u - 1 = (p : ℤ) • z then 0 else 1) ≤ n * (15 / 16) ^ D := by
  set t := UniqueFactorizationMonoid.factors (X ^ n + 1 : (ZMod p)[X])
  calc _ ≤ mean (Subgaussian.pi fun _ : ι × Fin n => gauss 4.2 0) fun x =>
        ∑ g ∈ t.toFinset, if g ∣ polyOf (fun i => x (a, i)) then 1 else 0 := Base.mean_mono _ fun x _ => ?_
    _ ≤ ∑ _g ∈ t.toFinset, (15 / 16 : ℝ≥0∞) ^ D := by
      rw [Base.mean_sum]
      refine sum_le_sum fun g hg => factor_tail hDn (hD g ?_ ?_) a
      · exact UniqueFactorizationMonoid.irreducible_of_factor _ (Multiset.mem_toFinset.1 hg)
      · exact UniqueFactorizationMonoid.dvd_of_mem_factors (Multiset.mem_toFinset.1 hg)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      gcongr
      exact_mod_cast (Multiset.toFinset_card_le t).trans (card_factors_le hn)
  split_ifs with h
  · exact zero_le
  · obtain ⟨g, hg, hx⟩ := factor_of_not_unit hn (fun i => x (a, i)) h
    exact (if_pos hx).ge.trans (single_le_sum (f := fun g => if g ∣ polyOf (fun i => x (a, i)) then (1 : ℝ≥0∞) else 0)
      (fun _ _ => zero_le) (Multiset.mem_toFinset.2 hg))

theorem count_le : ((16384 : ℕ) : ℝ≥0∞) * (15 / 16) ^ 2048 ≤ pow2 (-140) := by
  have h : (16384 : ℝ) * (15 / 16) ^ 2048 ≤ 2 ^ (-140 : ℝ) := by
    have h1 : (15 / 16 : ℝ) ^ 2048 ≤ ((15 / 16) ^ 11) ^ 154 := by
      rw [← pow_mul]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num)
    have h2 : ((15 / 16 : ℝ) ^ 11) ^ 154 ≤ (1 / 2) ^ 154 := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    rw [Real.rpow_neg (by norm_num)]
    generalize (15 / 16 : ℝ) ^ 2048 = y at h1 ⊢
    generalize ((15 / 16 : ℝ) ^ 11) ^ 154 = w at h1 h2
    norm_num at h2 ⊢
    linarith
  refine le_of_eq_of_le ?_ (ENNReal.ofReal_le_ofReal h)
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num)]
  simp

theorem unit_tail (a : ι) : mean (Subgaussian.pi fun _ : ι × Fin 16384 => gauss 4.2 0) (fun x => if Unit0 (elems x a) then 0 else 1) ≤
    pow2 (-140) := by
  have : Fact π0.Prime := ⟨prime_π0⟩
  have h := factors_tail (p := π0) (n := 16384) (D := 2048) (by norm_num) (by norm_num)
    (fun g hg hd => factor_degree (k := 14) (by norm_num) order_π0 hg (by rwa [show 2 ^ 14 = 16384 by norm_num])) a
  refine le_trans (le_of_eq (Base.mean_congr _ fun x _ => ?_)) (h.trans count_le)
  rw [elems_eq]
  exact if_congr (exists_congr fun u => exists_congr fun z => by rw [zsmul_eq_mul, Int.cast_natCast]; rfl) rfl rfl
end Moulin.Engine.Tail
