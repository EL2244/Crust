import MoulinTracked.Proof.Game.Tie
import MoulinTracked.Proof.Game.Units
import MoulinTracked.Proof.Lines18.Block
import Shared.Gauss.Lemmas.GadgetFresh
open MoulinTracked.Proof.Lines18 MoulinTracked.Rejection
open Finset
noncomputable section
namespace MoulinTracked.Proof.Game.P18
open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad MoulinTracked.Proof.Signs MoulinTracked.Lines Moulin

theorem point_eq (l : Fin 670400) (k : Fin 97) : p18.point l k = point l k := rfl
theorem runs_eq (l : Fin 670400) : p18.runs l = runs (lineType l) := by
  have hl : l.val < 670400 := l.2
  have e : (193 : ℕ) ^ 2 = 37249 := by norm_num
  have ty : lineType l = if l.val < 422512 then 0 else if l.val < 445897 then 1 else 2 := by
    simp only [lineType, lineOf, typeOf, e]
    generalize hm : (if l.val < 12 * 37249 - 82 then l.val else l.val + 82) = m
    have h1 : (l.val < 446906 ∧ m = l) ∨ (446906 ≤ l.val ∧ m = l + 82) := by split_ifs at hm <;> omega
    have h2 : 193 * (m % 37249 / 193) + m % 37249 % 193 = m % 37249 := Nat.div_add_mod _ _
    rw [h2]
    split_ifs <;> omega
  rw [ty]
  dsimp only
  split_ifs <;> rfl
theorem weight_eq (l : Fin 670400) (k : ℕ) : p18.weight l k = weight (lineType l) k := by
  rw [Profile.weight, runs_eq, List.flatMap_def]; rfl
theorem mixer_eq (i j : Fin 670400) : p18.mixer i j = U i j := by
  unfold Profile.mixer U
  rw [show p18.lines - 1 = 670399 from rfl, ← jacobiSym.legendreSym.to_jacobiSym, legendreSym]
  push_cast
  rfl
theorem even_weights : ∀ t < 3, Even (22 + ∑ k : Fin 97 with 4 ≤ k.val, weight t k) := by decide +kernel
theorem four : ∑ k : Fin 97 with k.val < 4, (1 : ℤ) = 4 := by decide +kernel
theorem value_eq (A : p18.Public) (s : p18.Secret) (l : Fin 670400) : (Profile.value A s l : ℝ) = phi ℝ A s l := by
  have ht : lineType l < 3 := by
    have h := (lineOf_kept l l.2).2.2.2.1
    unfold lineType typeOf at *
    split_ifs at h ⊢ <;> omega
  rw [value_cast A s l four (by simpa only [weight_eq] using even_weights _ ht)]
  unfold phi F1 F2
  simp only [sum_filter, Profile.read, weight_eq, point_eq, sign_cast, Int.cast_mul, ← not_lt, ite_not, mul_assoc]
  rfl
theorem mixed_eq (A : p18.Public) (s : p18.Secret) (v : Fin 670400) : (Profile.mixed A s v : ℝ) = x ℝ A s v := by
  unfold Profile.mixed x
  have e (l : Fin 670400) : ((p18.mixer v l * Profile.value A s l : ℤ) : ℝ) = (U v l : ℝ) * phi ℝ A s l := by
    rw [Int.cast_mul, mixer_eq, value_eq]
  exact cast_mixed _ _ _ _ e
theorem scale_eq : rho / √(477308375200 : ℝ) = sc := by
  refine (pow_left_inj₀ (div_pos rho_pos (by positivity)).le sc_pos.le two_ne_zero).1 ?_
  rw [div_pow, rho_sq, Real.sq_sqrt (by norm_num), sc, inv_pow,
    Real.sq_sqrt (by unfold ALPHA; positivity)]
  norm_num [ALPHA]
theorem tie : Tie (H := 670400) source18 law rho Profile.mixed where
  fits := by norm_num
  var_pos := by norm_num [source18]
  split_pos := by norm_num [source18]
  rho_pos := rho_pos
  rho_sq := by rw [rho_sq]; norm_num [source18]
  u _ _ := rfl
  w _ _ _ := rfl
  x A s g := by rw [mixed_eq, show source18.variance = 477308375200 from rfl, scale_eq]; rfl
  nonce _ _ _ := rfl
end MoulinTracked.Proof.Game.P18
