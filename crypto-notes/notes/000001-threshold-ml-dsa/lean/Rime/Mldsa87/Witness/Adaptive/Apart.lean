import Common.Hops.Proof.Table
import Rime.Mldsa87.Witness.Adaptive.Seize
open Common.Hop Rime.Mldsa87.MaskedForm.Model Rime.Mldsa87.MaskedForm.Model.Adaptive
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Witness.Adaptive
open Classical Finset Function Shared.Games Shared.GamesRime Common
open scoped ENNReal

section
variable {α β ι K : Type}
theorem avg_swap (p : PMF α) (q : PMF β) (F : α → β → ℝ≥0∞) :
    avg p (fun a => avg q (F a)) = avg q fun b => avg p (F · b) := by
  unfold avg
  simp only [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun b => tsum_congr fun a => mul_left_comm ..
theorem avg_sum (p : PMF α) (l : Finset ι) (F : ι → α → ℝ≥0∞) : avg p (fun a => ∑ i ∈ l, F i a) = ∑ i ∈ l, avg p (F i) := by
  unfold avg
  simp only [mul_sum]
  exact Summable.tsum_finsetSum fun _ _ => ENNReal.summable
theorem avg_plus (p : PMF α) (F F' : α → ℝ≥0∞) : avg p (fun a => F a + F' a) = avg p F + avg p F' := by
  unfold avg
  simp only [mul_add]
  exact ENNReal.tsum_add
theorem pair_le [Fintype K] [Nonempty K] [DecidableEq ι] [Fintype (ι → K)] (i j : ι) :
    avg (unif (ι → K)) (fun f => if i ≠ j ∧ f i = f j then 1 else 0) ≤ (Fintype.card K : ℝ≥0∞)⁻¹ := by
  by_cases e : i = j
  · simp [e, avg]
  let φ : {f : ι → K // f i = f j} × K ≃ (ι → K) :=
    { toFun := fun y => update y.1.1 i y.2
      invFun := fun f => (⟨update f i (f j), by rw [update_self, update_of_ne (Ne.symm e)]⟩, f i)
      left_inv := fun ⟨⟨f, h⟩, a⟩ => by simp [update_of_ne (Ne.symm e), ← h]
      right_inv := fun f => by simp }
  have c : Fintype.card (ι → K) = #{f : ι → K | f i = f j} * Fintype.card K := by
    rw [← Fintype.card_congr φ, Fintype.card_prod, Fintype.card_subtype]
  have k0 : (Fintype.card K : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have m0 : (#{f : ι → K | f i = f j} : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 fun z => Fintype.card_ne_zero (α := ι → K) (by rw [c, z, zero_mul])
  unfold avg
  simp only [PMF.uniformOfFintype_apply, tsum_fintype, ne_eq, e, not_false_eq_true, true_and, ← mul_sum, sum_boole]
  rw [c, Nat.cast_mul, ENNReal.mul_inv (.inl m0) (.inl (ENNReal.natCast_ne_top _)), mul_right_comm,
    ENNReal.inv_mul_cancel m0 (ENNReal.natCast_ne_top _), one_mul]
theorem both_le [Fintype K] [Nonempty K] [Fintype (K → K)] (n : ℕ) [Fintype (Fin n → K)] :
    avg (unif (K → K)) (fun G => avg (unif (Fin n → K)) fun s => indB (decide (¬ Injective (G ∘ s)))) ≤
      n ^ 2 * (2 * (Fintype.card K : ℝ≥0∞)⁻¹) := by
  refine (avg_le_avg fun G _ => avg_le_avg (F' := fun s : Fin n → K => ∑ y : Fin n × Fin n, ((if y.1 ≠ y.2 ∧ s y.1 = s y.2 then 1 else 0) +
    if s y.1 ≠ s y.2 ∧ G (s y.1) = G (s y.2) then 1 else 0)) fun s _ => ?_).trans ?_
  · by_cases h : Injective (G ∘ s)
    · simp [h, indB]
    · obtain ⟨i, j, e, ne⟩ := not_injective_iff.1 h
      refine le_trans ?_ (single_le_sum (f := fun y : Fin n × Fin n => ((if y.1 ≠ y.2 ∧ s y.1 = s y.2 then 1 else 0) +
        if s y.1 ≠ s y.2 ∧ G (s y.1) = G (s y.2) then 1 else 0 : ℝ≥0∞)) (fun _ _ => zero_le) (mem_univ (i, j)))
      by_cases c : s i = s j
      · simp [h, indB, ne, c]
      · simp [h, indB, c, show G (s i) = G (s j) from e]
  · simp only [avg_sum, avg_plus, avg_const]
    refine (sum_le_card_nsmul _ _ (2 * (Fintype.card K : ℝ≥0∞)⁻¹) fun y _ => ?_).trans (by simp [sq])
    rw [two_mul, avg_swap]
    exact add_le_add (pair_le ..) ((avg_le_avg fun s _ => pair_le (s y.1) (s y.2)).trans (avg_const ..).le)
theorem lazy_whole {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (g : (z : Z) → V z) (p : Prog Z V α) :
    lazy ν p (fun z => some (g z)) = fixed g p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask z k ih => exact ih _
theorem fixed_sample {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (p : PMF α) (f : α → Prog Z V β) :
    fixed g (sample p >>= f) = p.bind fun a => fixed g (f a) := rfl
def twice' (K : Type) [Nonempty K] (n : ℕ) [Fintype (Fin n → K)] : Prog K (fun _ => K) Bool :=
  sample (unif (Fin n → K)) >>= fun s => each n (fun j => call (s j)) >>= fun v => pure (decide (¬ Injective v))
theorem twice_le [Fintype K] [Nonempty K] (n : ℕ) [Fintype (Fin n → K)] :
    lazy (fun _ => unif K) (twice' K n) (fun _ => none) true ≤ n ^ 2 * (2 * (Fintype.card K : ℝ≥0∞)⁻¹) := by
  rw [Moment.tables.2.2.2 K K K Bool id _ injective_id, bind_true]
  refine le_of_eq_of_le (congrArg _ (funext fun G => ?_)) (both_le n)
  have e : (fun z => if h : ∃ f, id f = z then some (G h.choose) else none) = fun z => some (G z) := funext fun z => by
    have h : ∃ f, id f = z := ⟨z, rfl⟩
    rw [dif_pos h, show h.choose = z from h.choose_spec]
  rw [e, lazy_whole, twice', fixed_sample, bind_true]
  refine congrArg (avg _) (funext fun s => ?_)
  rw [fixed_bind, fixed_each G _ (G ∘ s) fun _ => rfl, PMF.pure_bind, fixed_pure, ← avg_true, avg_pure]
end

variable {ρ : Row} {W : World ρ.n}
theorem fixed_opening (g : (z : Ora (signer ρ W)) → z.Ans) : fixed g (opening (W := W)) = (unif (Fin ρ.n → Key)).map fun seed =>
    let vk : Model.Keys ρ W := fun j => some (W.identity.gen (g (.h (.identity (seed j))))).1
    (vk, ⟨seed, vk, none, [], [], fun _ => ⟨fun _ => false, fun _ => none, fun _ => none⟩, []⟩, ⟨∅, fun _ => []⟩) := by
  unfold opening
  rw [fixed_sample]
  refine congrArg (unif (Fin ρ.n → Key)).bind (funext fun seed => ?_)
  rw [fixed_bind, fixed_each g _ (fun j => some (g (.h (.identity (seed j))))) fun _ => rfl, PMF.pure_bind]
  rfl
theorem apart : Apart := fun ρ W inj => by
  have := Small.ora_countable (ρ := ρ) (W := W)
  let r (k : Key) : X (signer ρ W) Key := id <$> call (Ora.h (.identity k))
  have one := lazy_le Ora.law ((fun y => decide (¬ Injective y.1)) <$> opening (W := W)) ((twice' Key ρ.n).via r) (pure false) 1 0
    fun g => by
      rw [one_mul, add_zero]
      refine le_trans (le_of_eq ?_) le_self_add
      rw [fixed_map, map_true, fixed_opening, avg_map, twice', Hop.via_bind,
        show (sample (unif (Fin ρ.n → Key))).via r = sample (unif (Fin ρ.n → Key)) from rfl, fixed_sample, bind_true]
      refine congrArg (avg _) (funext fun s => Eq.symm ?_)
      rw [Hop.via_bind, each_via, fixed_bind, fixed_each g _ (fun j => g (.h (.identity (s j)))) fun _ => rfl, PMF.pure_bind, Hop.via_pure,
        fixed_pure, ← avg_true, avg_pure]
      refine congrArg indB (decide_eq_decide.2 (not_congr ⟨fun h => ((Option.some_injective _).comp inj).comp h, fun h => ?_⟩))
      exact fun i j e => h (congrArg (fun y => some (W.identity.gen y).1) e)
  rw [Moment.tables.1 Key _ Bool (fun _ => Key) Ora.Ans (fun _ => unif Key) Ora.law (fun k => .h (.identity k)) (fun _ => id) _
    (fun _ _ e => by cases e; rfl) fun _ => PMF.map_id _] at one
  have two := twice_le (K := Key) ρ.n
  have card : Fintype.card Key = 2 ^ 256 := by
    rw [Fintype.card_eq_nat_card, Nat.card_fun, Nat.card_fin, Nat.card_fin]; norm_num
  rw [card] at two
  have : lazy Ora.law ((fun y => decide (¬ Injective y.1)) <$> opening (W := W)) (fun _ => none) true ≤
      (ρ.n : ℝ≥0∞) ^ 2 * (2 * ((2 ^ 256 : ℕ) : ℝ≥0∞)⁻¹) := one.trans (by simpa [lazy_pure] using two)
  refine (ENNReal.toReal_mono (by finiteness) this).trans (le_of_eq ?_)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  norm_num
  ring
end Rime.Mldsa87.MaskedForm.Witness.Adaptive
