import Glaze.Joined.Proof.Check.Listing
import Common.Tools.GaussMass
/-! # A deal that passes all tests of the specification -/
noncomputable section
namespace Glaze.Game.Joined.Check
open Common hiding Vec
open Common.KeyOnly JointTest Classical Row
open Finset hiding image
open Centred (waves_cancel wave_zero)
variable {L : Line} {ρ : Row}

/-- A rest with one entry in each part. -/
def spike (a b : ℤ) : Pair := (Pi.single 0 a, Pi.single 0 b)
theorem poly_spike (a b : ℤ) (j : Fin 11) : polyOf (spike a b) j = Pi.single 0 (if j = 0 then a else if j = 5 then b else 0) := by
  funext k
  have := j.2
  simp only [polyOf, spike, Pi.single_apply, Fin.ext_iff, finProdFinEquiv_apply_val, Fin.val_zero]
  split_ifs <;> first | rfl | (exfalso; simp at *; omega)
theorem square_single (v : ℤ) : polyMul (Pi.single 0 v) (conjugate (Pi.single 0 v)) = (Pi.single 0 (v ^ 2) : Fin 256 → ℤ) := by
  rw [show conjugate (Pi.single 0 v) = Pi.single 0 v from funext fun k => by by_cases h : k = 0 <;> simp [conjugate, h]]
  exact funext fun t => by simp [polyMul, Pi.single_apply, sq]
/-- Step 1 on such a rest, and the one target of step 3. -/
def level (L : Line) (a b : ℤ) : ℤ :=
  (a ^ 2 * ((L.reduced 0).2 * 2 ^ 64)).tdiv ((L.reduced 0).1 * L.D ^ 2) + (b ^ 2 * ((L.reduced 1).2 * 2 ^ 64)).tdiv ((L.reduced 1).1 * L.D ^ 2)
def aim (L : Line) (g : ℤ) : ℤ := L.follow.scale / 2 ^ 20 * (max ((g * L.cover + 2 ^ 63) / 2 ^ 64) (2 ^ 44) * 2 ^ 64).sqrt / 2 ^ 76
theorem gamma_spike (a b : ℤ) : L.gamma (spike a b) = Pi.single 0 (level L a b) := by
  funext t
  simp only [gamma, poly_spike, square_single, sum_filter, Fin.sum_univ_three]
  by_cases h : t = 0
  · subst h; simp [Fin.sum_univ_succ, Row.sort, level]
  · have : Fin.castLE (show 128 ≤ 256 by norm_num) t ≠ 0 := fun e => h (Fin.ext (by simpa using congrArg Fin.val e))
    simp [Pi.single_eq_of_ne this, Pi.single_eq_of_ne h]
theorem spike_passes {a b : ℤ} (r : 0 ≤ room L (Pi.single 0 (level L a b))) (c0 : 0 ≤ aim L (level L a b) ∧ aim L (level L a b) ≤ 2 ^ 46)
    (fit : 49 * (aim L (level L a b) / 2 ^ 32 + 2) ^ 2 ≤ L.follow.b ^ 2) : (L.keyCheck (spike a b)).isSome := by
  rw [check_eq, gamma_spike]
  generalize level L a b = g at *
  have tg (z) : target L (Pi.single 0 g) z = aim L g := by
    rw [target, show atRoot (Pi.single 0 g) z = 2 ^ 48 * g by
      rw [atRoot, sum_eq_zero fun t ht => by rw [Pi.single_eq_of_ne (mem_filter.1 ht).2, zero_mul]]; simp, Int.mul_ediv_cancel_left _ (by norm_num), aim]
  have z0 : ∑ t : Fin 128 with t ≠ 0, (Pi.single 0 g : Fin 128 → ℤ) t ^ 2 = 0 := sum_eq_zero fun t ht => by rw [Pi.single_eq_of_ne (mem_filter.1 ht).2]; rfl
  generalize aim L g = c at tg c0 fit
  generalize (Pi.single 0 g : Fin 128 → ℤ) = G at *
  have ct {t} (z : t ≠ 0) : clipped L G t = 0 := by
    have a := waves_cancel z
    have b : |c * ∑ z, cosine t z| ≤ 2 ^ 46 * 2 ^ 12 := by rw [abs_mul, abs_of_nonneg c0.1]; gcongr; exact c0.2
    simp only [clipped, tg, ← mul_sum, if_neg z]
    rw [abs_le] at b
    omega
  have cz : clipped L G 0 = (128 * (c * 2 ^ 48) + 2 ^ 86) / 2 ^ 87 := by simp [clipped, tg, wave_zero]
  have ar (z) : atRoot (clipped L G) z = 2 ^ 48 * clipped L G 0 := by
    rw [atRoot, sum_eq_zero fun t ht => by rw [ct (mem_filter.1 ht).2, zero_mul], mul_zero, add_zero]
  have k0 : 0 ≤ kappa L.toRow L.follow.scale G 0 ∧ kappa L.toRow L.follow.scale G 0 ≤ c / 2 ^ 32 + 2 := by
    simp only [kappa_eq, if_true, ar, tg, inf'_const, cz]; omega
  have kg : selfAdjoint (kappa L.toRow L.follow.scale G) = Pi.single 0 (kappa L.toRow L.follow.scale G 0) := funext fun i => by
    have z {t} (z : t ≠ 0) : kappa L.toRow L.follow.scale G t = 0 := by rw [kappa_eq, if_neg z, ct z]
    by_cases e : i = 0
    · subst e; rfl
    · have e' : i.val ≠ 0 := fun e' => e (Fin.ext e')
      rw [Pi.single_eq_of_ne e, selfAdjoint]
      split_ifs
      exacts [z fun h => e' (congrArg Fin.val h), rfl, neg_eq_zero.2 (z fun h => by have : 256 - i.val = 0 := congrArg Fin.val h; omega)]
  rw [kg, if_pos]
  · rfl
  generalize kappa L.toRow L.follow.scale G 0 = k at k0
  have kk := pow_le_pow_left₀ k0.1 k0.2 2
  have one (v : ℤ) : ∑ t : Fin 256, (Pi.single 0 v : Fin 256 → ℤ) t ^ 2 = v ^ 2 := by simp [Pi.single_apply]
  have two : polyMul (Pi.single 0 k) (Pi.single 0 k) = (Pi.single 0 (k ^ 2) : Fin 256 → ℤ) := funext fun t => by
    simp [polyMul, Pi.single_apply, sq]
  refine ⟨⟨r, by rw [z0]; simpa using r⟩, by rw [abs_le]; omega, ?_⟩
  rw [K3, two, one, one, sub_self, mul_zero]
  exact ⟨by omega, sq_nonneg _⟩

/-- The estimates of single parties in the deal, by the threshold, and the rest that they give. -/
def sizes (T : ℕ) : ℤ × ℤ := if T = 7 then (-1835, -412) else if T = 13 then (-3860, -866) else (-5270, -1183)
def left (L : Line) (v : ℤ) : ℤ := -((L.D * (L.beta L.T' 1 0 * v) + 2 ^ 29) / 2 ^ 30)
def witness (ρ : Row) : Deal ρ := ⟨0, fun G => if #G = 1 then spike (sizes ρ.T).1 (sizes ρ.T).2 else 0⟩
theorem numbers : ∀ L ∈ lines, let a := left L (sizes L.T).1; let b := left L (sizes L.T).2; let g := level L a b
    0 ≤ 2 * L.follow.half - 2 ^ 72 / 10 ^ 6 - 2 ^ 12 - 49 * g ∧ (0 ≤ aim L g ∧ aim L g ≤ 2 ^ 46) ∧ 49 * (aim L g / 2 ^ 32 + 2) ^ 2 ≤ L.follow.b ^ 2 ∧
    (let v : ℤ := (List.lookup (L.T, L.N, L.T') [((7, 10, 7), 1856), ((13, 19, 13), 2246), ((17, 25, 17), 2402), ((17, 25, 25), 353)]).getD 1000;
      256 * 5 * (⌊1000 * L.width.1⌋ * L.D) ^ 2 * v / 10 ^ 9 / 2 ≤ a ^ 2 ∧ 256 * 6 * (⌊1000 * L.width.2⌋ * L.D) ^ 2 * v / 10 ^ 9 / 2 ≤ b ^ 2) ∧
    1 < L.m ∧ ∃ a ∈ L.groups[0]?, 0 < L.variance L.width.1 a ∧ 0 < L.variance L.width.2 a := by decide +kernel
theorem rest_witness (m : 1 < ρ.m) (S : Finset (Party ρ)) {i} (r) (s : #S = (lineAt ρ r).T') (h : i ∈ S) :
    ((witness ρ).heldBy i).share S i - ρ.cut S i ((witness ρ).heldBy i).estimate = spike (left (lineAt ρ r) (sizes ρ.T).1) (left (lineAt ρ r) (sizes ρ.T).2) := by
  have acc : ∑ G with i ∈ G ∧ #G < ρ.m, ρ.beta #S #G (#(G ∩ S) - 1) • ((witness ρ).heldBy i).estimate G = ρ.beta #S 1 0 • spike (sizes ρ.T).1 (sizes ρ.T).2 := by
    rw [sum_eq_single_of_mem {i} (by simpa using m)]
    · simp [Deal.heldBy, witness, h]
    · intro G hG ne
      have : #G ≠ 1 := fun e => by
        obtain ⟨j, rfl⟩ := card_eq_one.1 e
        exact ne (by rw [mem_singleton.1 (mem_filter.1 hG).2.1])
      simp [Deal.heldBy, witness, this]
  rw [show ((witness ρ).heldBy i).share S i = 0 by simp [Deal.share, Deal.heldBy, witness], zero_sub, Row.cut, acc, s]
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_) <;> by_cases e : k = 0 <;> simp [spike, left, e] <;> rfl
theorem witness_mem (g : ∃ a ∈ ρ.groups[0]?, 0 < ρ.variance ρ.width.1 a ∧ 0 < ρ.variance ρ.width.2 a) : witness ρ ∈ (deal ρ).support := by
  obtain ⟨a, ha, v1, v2⟩ := g
  refine (PMF.mem_support_bind_iff ..).2 ⟨0, ?_, (PMF.mem_support_bind_iff ..).2 ⟨(witness ρ).estimate, ?_, (PMF.mem_support_pure_iff ..).2 rfl⟩⟩
  all_goals rw [PMF.mem_support_iff, indep_apply]
  · exact prod_ne_zero_iff.2 fun _ _ => Centred.wide_zero ρ _
  · refine prod_ne_zero_iff.2 fun G _ => ?_
    by_cases e : #G = 1
    · have ne : G ≠ ∅ := fun z => by simp [z] at e
      have n : ρ.noise G = some a := by rw [Row.noise, if_neg ne, e]; exact ha
      rw [n]
      refine (PMF.mem_support_map_iff ..).2 ⟨(witness ρ).estimate G, ?_, by simp⟩
      rw [PMF.mem_support_iff, Game.wide, Gauss.gauss₂_apply]
      simp only [Row.var, n, if_neg ne, Option.getD_some]
      exact mul_ne_zero (prod_ne_zero_iff.2 fun _ _ => (Gauss.gauss_pos (Real.sqrt_pos.2 (by exact_mod_cast v1)).ne' ..).ne')
        (prod_ne_zero_iff.2 fun _ _ => (Gauss.gauss_pos (Real.sqrt_pos.2 (by exact_mod_cast v2)).ne' ..).ne')
    · rw [show (witness ρ).estimate G = 0 from if_neg e]
      cases ρ.noise G with
      | none => exact (PMF.mem_support_pure_iff ..).2 rfl
      | some a => exact (PMF.mem_support_map_iff ..).2 ⟨0, Centred.wide_zero ρ _, by simp⟩
theorem testsMet : TestsMet := by
  intro ρ h L c heavy
  have n (r) := numbers _ (lineAt_mem h c r)
  have m : 1 < ρ.m := (n 0).2.2.2.2.1
  refine ⟨_, sound_of h c (mul_inv_cancel₀ (ENNReal.toReal_pos (fun e => Set.disjoint_left.1 ((PMF.toOuterMeasure_apply_eq_zero_iff ..).1 e) (witness_mem (ρ := ρ) (n 0).2.2.2.2.2) ?_)
    (ne_top_of_le_ne_top ENNReal.one_ne_top (((deal ρ).toOuterMeasure.mono (Set.subset_univ _)).trans_eq
      ((PMF.toOuterMeasure_apply_eq_one_iff ..).2 (Set.subset_univ _))))).ne')⟩
  refine ⟨fun S r s _ i m' => ?_, fun S r s _ i m' => ?_, fun S r _ _ i _ => ?_, ?_, ?_⟩
  · rw [rest_witness m S r s m']; exact spike_passes (n r).1 (n r).2.1 (n r).2.2.1
  · rw [rest_witness m S r s m']
    have := (n r).2.2.2.1
    rw [show (lineAt ρ r).T = ρ.T from rfl] at this
    simpa [Line.Long, spike, Pi.single_apply, show (lineAt ρ r).T = ρ.T from rfl] using this
  all_goals simp [Deal.share, Deal.secret, witness]

end Glaze.Game.Joined.Check
