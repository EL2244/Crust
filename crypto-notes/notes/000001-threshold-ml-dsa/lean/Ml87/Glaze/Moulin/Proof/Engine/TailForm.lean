import Ml87.Glaze.Moulin.Engine.Rules
import Ml87.Glaze.Moulin.Proof.Engine.RulesSpec
import Ml87.Glaze.Moulin.Proof.Engine.FactsGamma
import Ml87.Glaze.Moulin.Proof.Engine.TailDefs
import Ml87.Glaze.Moulin.Proof.Engine.TailFormSum
-- A copy of `Moulin.Proof.Engine.TailForm`, cut to what is used here, with no constant changed.
open Common Common.Subgaussian Moulin.Base
noncomputable section
namespace Moulin.Engine.Tail
open Classical Finset Real
open scoped ENNReal
open _root_.Common (gauss)
open Common.Subgaussian (pi)
variable {ι κ X : Type} {n : ℕ}

theorem abs_co_le (x : O) (i : ℕ) : |co x i| ≤ size x := by
  rw [← Int.natCast_natAbs]; exact_mod_cast size_le_iff.1 le_rfl i
theorem wave_gamma (c : Coin3) {k : ℕ} (hk : k < 16384) : Wave 16384 fun m => co (challenge c * Z ^ m) k := by
  have h1 : ∀ i < 16384, |co (challenge c * Z ^ i) k| = |co (challenge c) ((k + 16384 - i) % 16384)| := fun i hi => by
    rw [mul_comm, co_Z_pow_mul hi.le _ hk]
    split_ifs with h
    · rw [show (k + 16384 - i) % 16384 = k - i by omega]
    · rw [abs_neg, Nat.mod_eq_of_lt (by omega)]
  refine ⟨fun m => ?_, fun i hi => ?_, ?_⟩
  · rw [pow_add, Z_pow_16384, mul_neg_one, mul_neg, co_neg]
  · rw [h1 i hi]; exact (abs_co_le _ _).trans (by exact_mod_cast size_gamma c)
  · let σ : Fin 16384 → Fin 16384 := fun i => ⟨(k + 16384 - i) % 16384, Nat.mod_lt _ (by omega)⟩
    have hσ : Function.Injective σ := fun i j h => by
      have h2 : (k + 16384 - i) % 16384 = (k + 16384 - j) % 16384 := congrArg Fin.val h
      have := i.2; have := j.2; exact Fin.ext (by omega)
    rw [Fintype.sum_bijective σ (Finite.injective_iff_bijective.1 hσ) _ (fun j => |co (challenge c) j|) fun i => h1 i i.2,
      ← sum_range fun j => |co (challenge c) j|]
    have h3 : (len1 (challenge c) : ℤ) = ∑ j ∈ range 16384, |co (challenge c) j| := by
      rw [len1, Nat.cast_sum]; exact sum_congr rfl fun j _ => Int.natCast_natAbs _
    rw [← h3, len1_gamma]; norm_num

theorem co_form (g : O) (u w : Fin n → ℤ) (e k : ℕ) :
    co (g * ((∑ i, u i • Z ^ i.val) * ∑ j, w j • Z ^ (j.val * e))) k =
      ∑ i, ∑ j, u i * w j * co (g * Z ^ (i.val + j.val * e)) k := by
  rw [sum_mul_sum, mul_sum, co_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, co_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [smul_mul_smul_comm, mul_smul_comm, co_smul, pow_add]
theorem co_elems_mul (g : O) (x : ι × Fin 16384 → ℤ) (a b : ι) (k : ℕ) : co (g * (elems x a * elems x b)) k =
    ∑ i : Fin 16384, ∑ j : Fin 16384, x (a, i) * x (b, j) * co (g * Z ^ (i.val + j.val * 1)) k := by
  rw [← co_form, elems_eq x a, elems_eq x b]; simp only [mul_one]

theorem union [Fintype κ] (P : PMF X) {E : X → Prop} {_ : ∀ x, Decidable (E x)} (F : κ → X → Prop)
    [∀ k x, Decidable (F k x)] {c : ℝ≥0∞} (h : ∀ x, (∀ k, F k x) → E x) (hc : ∀ k, mean P (fun x => if F k x then 0 else 1) ≤ c) :
    mean P (fun x => if E x then 0 else 1) ≤ Fintype.card κ * c := by
  calc _ ≤ mean P fun x => ∑ k, if F k x then 0 else 1 := Base.mean_mono _ fun x _ => by
        split_ifs with hE
        · exact zero_le
        · obtain ⟨k, hk⟩ := not_forall.1 (mt (h x) hE)
          exact (if_neg hk).symm.le.trans (single_le_sum (f := fun k => if F k x then (0 : ℝ≥0∞) else 1)
            (fun _ _ => zero_le) (mem_univ k))
    _ = ∑ k, mean P fun x => if F k x then 0 else 1 := Base.mean_sum _ _ _
    _ ≤ _ := (sum_le_card_nsmul _ _ c fun k _ => hc k).trans (by rw [nsmul_eq_mul, card_univ])

theorem square_tail (c : Coin3) {k : ℕ} (hk : k < 16384) :
    mean (Subgaussian.pi fun _ : Fin 4 × Fin 16384 => gauss 4.2 0) (fun x =>
      if |co (challenge c * (elems x 0 * elems x 0)) k| ≤ 17 * 2 ^ 15 then 0 else 1) ≤ .ofReal (1 / 2 ^ 158) := by
  have w := wave_gamma c hk
  have trace := w.trace (n := 8192) (k := 0) (e := 1) rfl (by ring)
  refine pairs_tail w le_rfl (Nat.coprime_one_right _) {(0, 0)}
    (by decide) (by decide) (by decide) (fun _ _ => trace) _ fun x => ?_
  rw [co_elems_mul, sum_singleton]
theorem cross_tail (c : Coin3) {a a' : Fin 4} (h : a ≠ a') (h0 : a ≠ 0) (h1 : a' ≠ 1) {k : ℕ} (hk : k < 16384) :
    mean (Subgaussian.pi fun _ : Fin 4 × Fin 16384 => gauss 4.2 0) (fun x =>
      if |co (challenge c * (elems x a * elems x 0 + elems x a' * elems x 1)) k| ≤ 17 * 2 ^ 15 then 0 else 1) ≤
      .ofReal (1 / 2 ^ 158) := by
  refine pairs_tail (e := 1) (wave_gamma c hk) le_rfl (Nat.coprime_one_right _) {(a, 0), (a', 1)}
    ?_ ?_ card_le_two ?_ _ fun x => ?_
  iterate 3 simp only [mem_insert, mem_singleton, Prod.mk.injEq]; grind
  have m := fun a b => co_elems_mul (challenge c) x a b k
  rw [mul_add (challenge c), co_add, m, m, sum_pair (by simp [h])]

theorem size_le {y : O} {b : ℕ} (h : ∀ k : Fin 16384, |co y k| ≤ b) : size y ≤ b := size_le_iff.2 fun i => by
  by_cases hi : i < 16384
  · have := h ⟨i, hi⟩; rw [← Int.natCast_natAbs] at this; exact_mod_cast this
  · rw [co_eq_zero y (not_lt.1 hi)]; simp
def product (b : Bool) (r : Fin 1) (v : Fin 4 → O) : O :=
  if b then v 0 * v 0 else nth v (3 + r) * v 0 + nth v (2 + r) * v 1
theorem product_true (r : Fin 1) (v : Fin 4 → O) : product true r v = v 0 * v 0 := if_pos rfl
theorem product_false (r : Fin 1) (v : Fin 4 → O) : product false r v = nth v (3 + r) * v 0 + nth v (2 + r) * v 1 :=
  if_neg Bool.false_ne_true
theorem product_tail (c : Coin3) (b : Bool) (r : Fin 1) {k : ℕ} (hk : k < 16384) :
    mean (Subgaussian.pi fun _ : Fin 4 × Fin 16384 => gauss 4.2 0) (fun x =>
      if |co (challenge c * product b r (elems x)) k| ≤ 17 * 2 ^ 15 then 0 else 1) ≤ .ofReal (1 / 2 ^ 158) := by
  cases b
  · have e : ∀ v, product false r v = v ⟨3 + r, by omega⟩ * v 0 + v ⟨2 + r, by omega⟩ * v 1 := fun v => by
      rw [product_false, nth, nth, dif_pos, dif_pos]
    simp only [e]
    exact cross_tail c (by simp) (Fin.ne_of_val_ne (by simp)) (Fin.ne_of_val_ne (by simp)) hk
  · simp only [product_true]
    exact square_tail c hk

theorem spill_tail (c : Coin3) : mean (Subgaussian.pi fun _ : Fin 4 × Fin 16384 => gauss 4.2 0) (fun x => let v := elems x
    if ∀ r : Fin 1, size (challenge c * (v 0 * v 0)) ≤ 17 * 2 ^ 15 ∧
      size (challenge c * (nth v (3 + r) * v 0 + nth v (2 + r) * v 1)) ≤ 17 * 2 ^ 15 then 0 else 1) ≤ pow2 (-139) := by
  refine le_trans (union _
    (fun (p : Bool × Fin 1 × Fin 16384) x => |co (challenge c * product p.1 p.2.1 (elems x)) p.2.2| ≤ 17 * 2 ^ 15)
    (fun x h r => ?_) fun p => product_tail c p.1 p.2.1 p.2.2.2) ?_
  · rw [← product_true, ← product_false]
    exact ⟨size_le fun k => (h (true, r, k)).trans (by norm_num), size_le fun k => (h (false, r, k)).trans (by norm_num)⟩
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin, pow2,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), rpow_neg (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)
end Moulin.Engine.Tail
