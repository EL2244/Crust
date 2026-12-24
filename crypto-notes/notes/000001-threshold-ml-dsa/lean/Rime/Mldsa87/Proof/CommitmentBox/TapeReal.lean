import Rime.Mldsa87.Proof.CommitmentBox.Tape
import Rime.Mldsa87.Proof.Commitments.RowA
import Rime.Mldsa87.Proof.Figures.Samp
open Rime.Lemmas.Binding Rime.Lemmas.OneRound Rime.Mldsa87.Constants
noncomputable section
namespace Rime.Mldsa87.Tokens
open Classical Finset Function Common
open Shared.Games Shared.GamesRime
open scoped ENNReal
open Rime.Lemmas.GadgetBinding (piPMF prodPMF)
open Rime.Lemmas.Binding (Ex ind Ex_bind Ex_map Ex_pure Ex_comm Ex_mono Ex_sum Ex_const Ex_mul_left Ex_le_const Ex_add Ex_prod)
variable {ρ : Row} {α β : Type}
theorem low_seed {wb : ℕ} (h : wb ≤ 32) (s : Seed) : low wb s = true ↔ Rime.le s ≡ 0 [MOD 2 ^ wb] := by
  have e : Rime.le s = Rime.le (Rime.B.take 4 s) + 2 ^ wb * (2 ^ (32 - wb) *
      ∑ i : Fin 44, (s (Fin.natAdd 4 i)).val * 256 ^ i.val) := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' h, Finset.mul_sum]
    refine (Fin.sum_univ_add (a := 4) (b := 44) fun i => (s i).val * 256 ^ i.val).trans (congrArg₂ (· + ·) ?_ ?_)
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hi : 0 + i.val < 48 := by omega
      simp only [Rime.B.take, Rime.B.slice, dif_pos hi, Fin.val_castAdd]
      congr 3; exact Fin.ext (by simp)
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.val_natAdd, pow_add]; ring
  rw [low, decide_eq_true_iff, Nat.ModEq, Nat.zero_mod, e, Nat.add_mul_mod_self_left]
theorem bool_ext {p q : PMF Bool} (h : p true = q true) : p = q := by
  have s (r : PMF Bool) : r false + r true = 1 := by rw [add_comm]; simpa [tsum_fintype] using r.tsum_coe
  ext b; cases b
  · rw [ENNReal.eq_sub_of_add_eq (PMF.apply_ne_top _ _) (s p), ENNReal.eq_sub_of_add_eq (PMF.apply_ne_top _ _) (s q), h]
  · exact h
theorem abort_eq (h : ρ.eb ≤ 32) : Box.abortLaw ρ = Tok.bias (1 / 2 ^ ρ.eb) := by
  refine bool_ext ?_
  have hc := Tok.card_le_modEq 48 (2 ^ ρ.eb) (2 ^ (8 * 48 - ρ.eb)) (by positivity) (Tok.pow_bytes (by omega))
  have card : (univ.filter fun s : Seed => low ρ.eb s = true).card = 2 ^ (8 * 48 - ρ.eb) := by
    simp only [low_seed h]; exact hc
  rw [Box.abortLaw, PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, Tok.bias, Lemmas.Hybrids.coin, PMF.ofFintype_apply, if_true]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  simp only [eq_comm (a := true)]
  rw [card, Tok.card_bytes, Tok.pow_bytes (k := 48) (w := ρ.eb) (by omega)]
  rw [min_eq_left (ENNReal.ofReal_le_one.2 (by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)))]
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  push_cast
  rw [ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by simp)), ← mul_assoc, mul_comm _ ((2 : ℝ≥0∞) ^ ρ.eb)⁻¹, mul_assoc,
    ENNReal.mul_inv_cancel (by simp) (by simp), mul_one, one_div]

theorem Ex_pi_append {a b : ℕ} (p : Fin (a + b) → PMF α) (F : (Fin (a + b) → α) → ℝ≥0∞) :
    Lemmas.Binding.Ex (piPMF p) F = Lemmas.Binding.Ex (piPMF fun i => p (Fin.castAdd b i)) fun u => Lemmas.Binding.Ex (piPMF fun j => p (Fin.natAdd a j)) fun v =>
                     F (Fin.append u v) := by
  simp only [Lemmas.Binding.Ex, Lemmas.GadgetBinding.piPMF_apply, ← ENNReal.tsum_mul_left]
  rw [← (Fin.appendEquiv a b).tsum_eq, ENNReal.tsum_prod' (f := fun c : (Fin a → α) × (Fin b → α) =>
    (∏ i, p i (Fin.appendEquiv a b c i)) * F (Fin.appendEquiv a b c))]
  refine tsum_congr fun u => tsum_congr fun v => ?_
  simp only [Fin.appendEquiv_apply, Fin.prod_univ_add, Fin.append_left, Fin.append_right]
  ring_nf; rfl
variable (gad : Mat → Cols ρ) (A : Mat)
theorem bodies_Ex (f : Body ρ → ℝ≥0∞) : Lemmas.Binding.Ex (bodies ρ true) f = Lemmas.Binding.Ex (Tok.scheme ρ gad A).Px fun x =>
    Lemmas.Binding.Ex (Tok.scheme ρ gad A).Pg fun g => Lemmas.Binding.Ex (Tok.scheme ρ gad A).PR fun R => f ⟨x, g, R⟩ := by
  rw [bodies, Ex_map, each_pi, Ex_pi_append, Ex_pi_append (a := ρ.K)]
  simp only [Tok.scheme, if_true]
  have l1 : (piPMF fun i : Fin ρ.K => gaussAt √(ρ.width (Fin.castAdd ρ.m (Fin.castAdd ρ.K i))).1
      √(ρ.width (Fin.castAdd ρ.m (Fin.castAdd ρ.K i))).2 0) = piPMF fun _ => gauss₂ √(32 * ρ.V) √ρ.V := by
    congr 1; funext i
    simp only [Row.width, Fin.coe_castAdd, i.2, if_true, gaussAt_zero]; push_cast; rfl
  have l2 : (piPMF fun i : Fin ρ.K => gaussAt √(ρ.width (Fin.castAdd ρ.m (Fin.natAdd ρ.K i))).1
      √(ρ.width (Fin.castAdd ρ.m (Fin.natAdd ρ.K i))).2 0) = piPMF fun _ => gauss₂ √ρ.vx1 √ρ.vx2 := by
    congr 1; funext i
    have h1 : ¬ (ρ.K + i.val < ρ.K) := by omega
    have h2 : ρ.K + i.val < ρ.K + ρ.K := by omega
    simp only [Row.width, Fin.coe_castAdd, Fin.coe_natAdd, h1, h2, if_false, if_true, gaussAt_zero]
  have l3 : (piPMF fun j : Fin ρ.m => gaussAt √(ρ.width (Fin.natAdd (ρ.K + ρ.K) j)).1
      √(ρ.width (Fin.natAdd (ρ.K + ρ.K) j)).2 0) = piPMF fun _ => gauss₂ √ρ.vc1 √ρ.vc2 := by
    congr 1; funext j
    have h1 : ¬ (ρ.K + ρ.K + j.val < ρ.K) := by omega
    have h2 : ¬ (ρ.K + ρ.K + j.val < ρ.K + ρ.K) := by omega
    simp only [Row.width, Fin.coe_natAdd, h1, h2, if_false, gaussAt_zero]
  rw [l1, l2, l3]
  refine congrArg _ (funext fun x => congrArg _ (funext fun g => congrArg _ (funext fun R => congrArg f ?_)))
  congr 1
  · funext k; rw [Fin.append_left, Fin.append_left]
  · funext k; rw [Fin.append_left, Fin.append_right]
  · funext k; rw [Fin.append_right]
end Rime.Mldsa87.Tokens
