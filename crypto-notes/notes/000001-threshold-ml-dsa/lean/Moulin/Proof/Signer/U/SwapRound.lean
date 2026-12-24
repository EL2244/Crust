import Quantum.Proof.BaseServe
import Shared.Games.Ring.Law
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Chain.DitherEval
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Signer.U.Spec
open Common Shared.Games.Lifted
noncomputable section
namespace Moulin.Proof.Firm.Swap
open Classical Function Shared.Games Common Moulin.Proof.Box Moulin.Proof.Chain Moulin.Proof.Chain.Dither
open Shared.Gauss (Chal)
open Shared.Gauss.Numbers (gaussAt)
open scoped ENNReal
attribute [local irreducible] least moved first

theorem one_of (a : Option (Fin 16)) (f : Option (Fin 16) → ℝ≥0∞) (x : ℝ≥0∞) :
    mean (unif (Option (Fin 16))) (fun J => if a = J then f J else x) = .ofReal (1 / 17) * f a + .ofReal (16 / 17) * x := by
  have e : ENNReal.ofReal (1 / 17) = (17 : ℝ≥0∞)⁻¹ := by rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
  have e' : ENNReal.ofReal (16 / 17) = 16 * (17 : ℝ≥0∞)⁻¹ := by
    rw [← e, ← ENNReal.ofReal_ofNat 16, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
  have c : ((Fintype.card (Option (Fin 16)) : ℕ) : ℝ≥0∞) = 17 := by simp
  rw [e, e', mean, tsum_fintype, ← Finset.add_sum_erase _ _ (Finset.mem_univ a), if_pos rfl,
    Finset.sum_congr rfl (g := fun _ => 17⁻¹ * x) fun J hJ => by
      rw [if_neg (Finset.ne_of_mem_erase hJ).symm, PMF.uniformOfFintype_apply, c]]
  rw [PMF.uniformOfFintype_apply, c, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a), nsmul_eq_mul, mul_assoc]
  simp
theorem mean_update {α : Type} [Fintype α] [Nonempty α] (j : Fin 16) (φ : (Fin 16 → α) → ℝ≥0∞) :
    mean (unif α) (fun v => mean (unif (Fin 16 → α)) fun o => φ (update o j v)) = mean (unif (Fin 16 → α)) φ := by
  let e : α × (Fin 16 → α) ≃ α × (Fin 16 → α) := Involutive.toPerm (fun p => (p.2 j, update p.2 j p.1)) fun p => by simp
  have a (ψ : α × (Fin 16 → α) → ℝ≥0∞) : mean (unif _) ψ = mean (unif α) fun v => mean (unif _) fun o => ψ (v, o) := by
    simp only [mean, PMF.uniformOfFintype_apply, Fintype.card_prod, Nat.cast_mul, ← ENNReal.tsum_mul_left, ← mul_assoc]
    rw [ENNReal.tsum_prod', ENNReal.mul_inv (.inr (by simp)) (.inl (by simp))]
  have b : mean (unif _) (fun p => φ (e p).2) = mean (unif (α × (Fin 16 → α))) fun p => φ p.2 := by
    simp only [mean, PMF.uniformOfFintype_apply]; exact e.tsum_eq fun p => _ * φ p.2
  rw [a, a] at b; exact b.trans (mean_const (unif α) (mean (unif _) φ))
theorem mean_three {α β γ δ : Type} (p₀ : PMF δ) (p : PMF α) (q : PMF β) (u : PMF γ) (X : α → β → γ → ℝ≥0∞) :
    mean p₀ (fun _ => mean p fun a => mean q fun b => mean u fun c => X a b c) =
      mean u fun c => mean p fun a => mean q fun b => X a b c :=
  (mean_const _ _).trans ((mean_congr _ fun _ _ => mean_comm q u _).trans (mean_comm p u _))
variable (g : Bytes → Out)
theorem fixed_draws (n : ℕ) : fixed g (each n fun _ => (sample (unif Out) : Common.P Out)) = unif (Fin n → Out) := by
  have : fixed g (each n fun _ => (sample (unif Out) : Common.P Out)) = each n fun _ => unif Out := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [each, fixed_bind', fixed_sample', ih]; rfl
  rw [this]; ext v; simp [Ring.each_pmf_apply, PMF.uniformOfFintype_apply, ENNReal.inv_pow]
variable (r : Row) (A : Mat) (T : Vec 6 Fq) (τ : Attempt) (aw : Fin 768 → Fp) (sh : Digits) (set : Cover)
def chals (o : Fin 16 → Out) (j : Fin 16) : Chal := sampleInBall (rd g set (take 48 (o j)))
def keep (k : ℕ) (J : Option (Fin 16)) (w : Vec 6 Fq) (Z : Pair) (o : Fin 16 → Out) : Kept :=
  ⟨w, Z, o, chals g set o, fun j => if J = some j then none else some (.ofNat _ (16 * k + j))⟩
def target (acc : Bool) (Ψ : Option (Fin 16) → Vec 6 Fq → Pair → (Fin 16 → Out) → ℝ≥0∞) : ℝ≥0∞ :=
  mean (unif (Fin 16 → Out)) fun o => mean (gaussAt (width r.d1) (width r.d2) (centre r τ)) fun Z =>
    mean ((if acc then first (chals g set o) else none).elim (unif _) fun j => PMF.pure (image A Z - scale (chals g set o j) T))
      fun w => Ψ (if acc then first (chals g set o) else none) w Z o
abbrev draws : Side → Common.P Out := fun _ => sample (unif Out)
theorem look_call : look (R := fun _ => Out) call set = Chain.read set := rfl
theorem round_eq (acc k) (Φ : Option Kept → ℝ≥0∞) : mean (fixed g (round call draws r A T τ aw sh set acc k)) Φ =
    mean (if acc then unif (Option (Fin 16)) else pure none) fun J => mean (unif (Fin 16 → Out)) fun o =>
      mean (gaussAt (width r.d1) (width r.d2) (centre r τ)) fun Z =>
        mean (J.elim (unif _) fun j => PMF.pure (image A Z - scale (chals g set o j) T)) fun w =>
          Φ (if acc → first (chals g set o) = J then some (keep g set k J w Z o) else none) := by
  simp only [round, look_call, fixed_bind', fixed_map', fixed_sample', fixed_pure', Dither.fixed_read, fixed_balls, fixed_elim,
    fixed_draws, mean_bind, mean_map, mean_pure, mean_pure']
  refine mean_congr _ fun J _ => ?_
  cases J with
  | none =>
    simp only [Option.elim_none]
    exact mean_three _ _ _ _ fun Z w o => Φ (if acc → first (chals g set o) = none then some (keep g set k none w Z o) else none)
  | some j =>
    simp only [Option.elim_some, mean_pure]
    rw [← mean_update j]
    refine mean_congr _ fun v _ => (mean_comm _ _ _).trans (mean_congr _ fun o _ => mean_congr _ fun Z _ => ?_)
    simp only [keep, chals, update_self]; rfl
theorem round_false (k) (Φ : Option Kept → ℝ≥0∞) : mean (fixed g (round call draws r A T τ aw sh set false k)) Φ =
    target g r A T τ set false fun J w Z o => Φ (some (keep g set k J w Z o)) := by
  simp only [round_eq, target, Bool.false_eq_true, if_false, mean_pure', false_imp_iff, if_true, Option.elim_none]
theorem round_true (k) (Φ : Option Kept → ℝ≥0∞) : mean (fixed g (round call draws r A T τ aw sh set true k)) Φ =
    .ofReal (1 / 17) * (target g r A T τ set true fun J w Z o => Φ (some (keep g set k J w Z o))) + .ofReal (16 / 17) * Φ none := by
  simp only [round_eq, target, if_true, true_imp_iff]
  rw [mean_comm, ← mean_mul, ← mean_const (unif (Fin 16 → Out)) (_ * Φ none), ← mean_add]
  refine mean_congr _ fun o _ => Eq.trans (mean_congr _ fun J _ => ?_) (one_of (first (chals g set o)) (fun J =>
    mean (gaussAt (width r.d1) (width r.d2) (centre r τ)) fun Z =>
      mean (J.elim (unif _) fun j => PMF.pure (image A Z - scale (chals g set o j) T)) fun w => Φ (some (keep g set k J w Z o))) _)
  split_ifs
  · rfl
  · simp only [mean_const]
theorem again_succ {β : Type} (f : ℕ → Common.P (Option β)) (n k) (Ψ : Option β → ℝ≥0∞) : mean (fixed g (again f (n + 1) k)) Ψ =
    mean (fixed g (f k)) fun z => z.elim (mean (fixed g (again f n (k + 1))) Ψ) fun y => Ψ (some y) := by
  rw [again, fixed_bind', mean_bind]
  exact mean_congr _ fun z _ => by cases z; exacts [rfl, mean_pure _ _]
theorem miss_lt : (16 / 17 : ℝ) ^ 1024 < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by norm_num)
theorem one_le_looped : 1 ≤ looped :=
  (one_le_div (sub_pos.2 miss_lt)).2 (sub_le_self _ (pow_nonneg (by norm_num) _))
variable {g r A T τ set}
theorem again_le {acc : Bool} {a c : ℝ≥0∞} {Ψ : Option Kept → ℝ≥0∞}
    (h : ∀ k, a ≤ c * target g r A T τ set acc fun J w Z o => Ψ (some (keep g set k J w Z o))) (k : ℕ) :
    a ≤ c * .ofReal looped * mean (fixed g (again (round call draws r A T τ aw sh set acc) 1024 k)) Ψ := by
  cases acc
  · rw [again_succ _ _ 1023, round_false]
    exact (h k).trans (mul_le_mul_left (le_mul_of_one_le_right' (ENNReal.one_le_ofReal.2 one_le_looped)) _)
  have all (n k : ℕ) : .ofReal (1 - (16 / 17) ^ n) * a ≤
      c * mean (fixed g (again (round call draws r A T τ aw sh set true) n k)) Ψ := by
    induction n generalizing k with
    | zero => simp
    | succ n ih =>
      have p : (0 : ℝ) ≤ 1 - (16 / 17) ^ n := sub_nonneg.2 (pow_le_one₀ (by norm_num) (by norm_num))
      rw [again_succ, round_true, show (1 : ℝ) - (16 / 17) ^ (n + 1) = 1 / 17 + 16 / 17 * (1 - (16 / 17) ^ n) by ring,
        ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_mul (by norm_num), add_mul, mul_add, mul_left_comm c,
        mul_left_comm c, mul_assoc]
      exact add_le_add (mul_le_mul_right (h k) _) (mul_le_mul_right (ih _) _)
  have e : ENNReal.ofReal looped * .ofReal (1 - (16 / 17) ^ 1024) = 1 := by
    rw [← ENNReal.ofReal_mul (zero_le_one.trans one_le_looped), looped, one_div_mul_cancel (sub_pos.2 miss_lt).ne',
      ENNReal.ofReal_one]
  rw [mul_comm c, mul_assoc, ← one_mul a, ← e, mul_assoc]
  exact mul_le_mul_right (all 1024 k) _
end Moulin.Proof.Firm.Swap
