import AllLive.Witness.RateCount
import AllLive.Witness.Statement
import AllLive.Proof.Facts.Splits
import Rime.Proof.Functions
/-! # At the stock row for 3 of 5, nine draws of a piece in ten pass the test -/
noncomputable section
namespace AllLive.Witness
namespace Pass
open Classical Common Function
open Finset hiding image
open AllLive.Proof (Digits key_eq)
open AllLive.Proof.Rate (Pl lags times_conj Q_σd sg)

/-- The digits of a key, by polynomial and place. -/
def digits : (J → Fin 9) ≃ Digits where
  toFun ω := (fun j => ω (Fin.castAdd 6 j.divNat, j.modNat), fun j => ω (Fin.natAdd 5 j.divNat, j.modNat))
  invFun u p := Fin.addCases (m := 5) (n := 6) (fun l => u.1 (finProdFinEquiv (l, p.2))) (fun l => u.2 (finProdFinEquiv (l, p.2))) p.1
  left_inv ω := by
    funext ⟨l, a⟩
    have d {n : ℕ} (l : Fin n) : (finProdFinEquiv (l, a)).divNat = l := congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (l, a))
    have e {n : ℕ} (l : Fin n) : (finProdFinEquiv (l, a)).modNat = a := congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (l, a))
    refine Fin.addCases (m := 5) (n := 6) (fun l => ?_) (fun l => ?_) l
    · simp only [Fin.addCases_left, d, e]
    · simp only [Fin.addCases_right, d, e]
  right_inv u := by
    have d {n : ℕ} (j : Fin (n * 256)) : finProdFinEquiv (j.divNat, j.modNat) = j := finProdFinEquiv.apply_symm_apply j
    exact Prod.ext (funext fun j => by simp only [Fin.addCases_left, d]) (funext fun j => by simp only [Fin.addCases_right, d])
variable (i : stock3of5.Party) (ω : J → Fin 9)
def piece : Pair := stock3of5.window i (digits ω).key
theorem draws_iff (j : ℕ) : stock3of5.Draws i j ↔ (i.val + 1 + j) % 5 < 3 := Iff.rfl
theorem part_one (l : Fin 5) (a : Pl) : (part (piece i ω).1 l a : ℝ) = value (mask (i.val + 1)) ω (Fin.castAdd 6 l, a) := by
  have d : (finProdFinEquiv (l, a)).divNat = l := congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (l, a))
  have e : (finProdFinEquiv (l, a)).modNat = a := congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (l, a))
  have v : (finProdFinEquiv (l, a)).val = 256 * l.val + a.val := by simp [finProdFinEquiv]; omega
  simp only [part, piece, Row.window, Digits.key, digits, Equiv.coe_fn_mk, d, e, v, draws_iff, value, mask, Fin.val_castAdd]
  split_ifs <;> push_cast <;> ring
theorem part_two (l : Fin 6) (a : Pl) : (part (piece i ω).2 l a : ℝ) = value (mask (i.val + 1)) ω (Fin.natAdd 5 l, a) := by
  have d : (finProdFinEquiv (l, a)).divNat = l := congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (l, a))
  have e : (finProdFinEquiv (l, a)).modNat = a := congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (l, a))
  have v : 1280 + (finProdFinEquiv (l, a)).val = 256 * (5 + l.val) + a.val := by simp [finProdFinEquiv]; omega
  simp only [part, piece, Row.window, Digits.key, digits, Equiv.coe_fn_mk, d, e, v, draws_iff, value, mask, Fin.val_natAdd]
  split_ifs <;> push_cast <;> ring
/-- The sums that the test reads are the quadratic forms. -/
theorem sums_eq (d : Pl) : ((∑ l, Rime.times (part (piece i ω).1 l) (Rime.conj (part (piece i ω).1 l)) d +
    32 * ∑ l, Rime.times (part (piece i ω).2 l) (Rime.conj (part (piece i ω).2 l)) d : ℤ) : ℝ) = Q (σJ d) (value (mask (i.val + 1)) ω) := by
  have w1 (l : Fin 5) : w (Fin.castAdd 6 l) = 1 := if_pos l.2
  have w2 (l : Fin 6) : w (Fin.natAdd 5 l) = 32 := if_neg (by simp)
  rw [Q_σJ, Fin.sum_univ_add (a := 5) (b := 6)]
  simp only [times_conj, Q_σd, w1, w2]; push_cast
  simp only [part_one, part_two, mul_sum, one_mul, mul_assoc]
theorem Q_zero (c : J → ℝ) : Q (σJ 0) c = A c := by
  have s (a : Pl) : sg 0 a = 1 := if_pos a.2
  simp only [Q_σJ, A, s, add_zero, sq, Int.cast_one, mul_one]
theorem small (x : Pair) (h1 : ∀ j, (x.1 j).natAbs ≤ 4) (h2 : ∀ j, (x.2 j).natAbs ≤ 4) : size x.1 ≤ 4 ∧ size x.2 ≤ 4 :=
  ⟨Finset.sup_le fun j _ => h1 j, Finset.sup_le fun j _ => h2 j⟩
theorem passes (h : κ₀ * G (value (mask (i.val + 1)) ω) + ν₀ * A (value (mask (i.val + 1)) ω) ≤ edge) : stock3of5.Passes (piece i ω) := by
  have g0 : 0 ≤ G (value (mask (i.val + 1)) ω) := sum_nonneg fun _ _ => sq_nonneg _
  have a0 := (sums_eq i ω 0).trans (Q_zero _)
  have c : ((32 * (stock3of5.bnd : ℤ) ^ 2 * (stock3of5.V - V₀) : ℤ) : ℝ) = 1533254404968000 := by norm_num [stock3of5, V₀]
  norm_num [κ₀, ν₀, edge] at h
  refine ⟨?_, ?_, small _ (fun j => ?_) fun j => ?_⟩
  · rw [← Int.cast_le (R := ℝ), Int.cast_sub, Int.cast_mul (49 * 10 ^ 8), c, a0]; push_cast; linarith
  · rw [← Int.cast_le (R := ℝ), Int.cast_pow, Int.cast_sub, Int.cast_mul (49 * 10 ^ 8), c, a0, Int.cast_mul, Int.cast_sum]
    simp only [Int.cast_pow, sums_eq]
    change _ * G _ ≤ _
    push_cast
    generalize G _ = g at *; generalize A _ = a at *
    nlinarith [sq_nonneg (53000 * g - 5 * 10 ^ 19 / (4 * 53000))]
  · simp only [piece, Row.window, Digits.key]; have := ((digits ω).1 j).2; split_ifs <;> omega
  · simp only [piece, Row.window, Digits.key]; have := ((digits ω).2 j).2; split_ifs <;> omega
theorem share_le {α : Type} [Fintype α] [Nonempty α] {P : α → Prop} {S : Set α} (h : ∀ a, P a → a ∈ S) :
    (∑ a, if P a then 1 else 0 : ℝ) / Fintype.card α ≤ ((unif α).toOuterMeasure S).toReal := by
  rw [PMF.toOuterMeasure_uniformOfFintype_apply, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast, sum_boole,
    Fintype.card_subtype]
  exact div_le_div_of_nonneg_right (Nat.cast_le.2 (card_le_card fun a e => mem_filter.2 ⟨mem_univ _, h a (mem_filter.1 e).2⟩))
    (Nat.cast_nonneg _)
theorem pieceLaw_eq : stock3of5.pieceLaw i = (unif (J → Fin 9)).map (piece i) := by
  show Stock.key.map _ = _
  rw [key_eq, ← Rime.unif_map_equiv digits, PMF.map_comp, PMF.map_comp]; rfl
theorem rate : 9 / 10 ≤ ((stock3of5.pieceLaw i).toOuterMeasure {x | stock3of5.Passes x}).toReal := by
  rw [pieceLaw_eq, PMF.toOuterMeasure_map_apply]
  exact (share (i.val + 1)).trans (share_le (passes i))
end Pass
theorem passRate : PassRate := have : Nonempty stock3of5.Party := ⟨⟨0, by decide⟩⟩; le_ciInf Pass.rate
end AllLive.Witness
