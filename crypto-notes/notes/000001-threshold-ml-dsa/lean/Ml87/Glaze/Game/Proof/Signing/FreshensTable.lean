import Ml87.Glaze.Game.Proof.Signing.Plan
import Ml87.Glaze.Common.Tools.OracleTable
-- A copy of `Glaze.Game.Proof.Signing.FreshensTable` at the constants of ML-DSA-87.
/-! # Steering on a random oracle gets fresh answers -/
noncomputable section
namespace Glaze.Game.Signing.Fresh
open Common hiding Vec
open Common.KeyOnly Common.Subgaussian JointTest Classical Function
open Finset hiding image pi
open scoped ENNReal

section Tables
variable {Q α : Type} {R : Q → Type} (μ : (z : Q) → PMF (R z))
/-- Calls at distinct new points get independent answers, and leave the rest of the table as it is. -/
theorem each_new {n : ℕ} (f : Fin n → Q) (g : ∀ j, R (f j) → α) (inj : Injective f) (T : Tab R) (new : ∀ j, T (f j) = none)
    (φ : (Fin n → α) → ℝ≥0∞) (ψ : (Fin n → α) × Tab R → ℝ≥0∞) (h : ∀ y T', (∀ z, (∀ j, z ≠ f j) → T' z = T z) → φ y ≤ ψ (y, T')) :
    mean (each n fun j => (μ (f j)).map (g j)) φ ≤ mean (lawWith (ro μ) (each n fun j => .ask (f j) fun r => .ret (g j r)) T) ψ := by
  induction n generalizing T with
  | zero => exact (mean_pure ..).trans_le ((h _ T fun _ _ => rfl).trans_eq (mean_pure ..).symm)
  | succ n ih =>
    have e : lawWith (ro μ) (.ask (f 0) fun r => .ret (g 0 r)) T = (μ (f 0)).map fun v => (g 0 v, update T (f 0) (some v)) := by
      rw [lawWith, ro_none μ (new 0), PMF.bind_map]; rfl
    rw [each_succ, each_succ, mean_bind', mean_map, mean_lawWith_seq, e, mean_map]
    refine mean_mono _ fun v _ => ?_
    rw [mean_bind', mean_lawWith_seq]
    refine ih (fun j => f j.succ) (fun j => g j.succ) (inj.comp (Fin.succ_injective n)) _
      (fun j => (update_of_ne (inj.ne (Fin.succ_ne_zero j)) ..).trans (new _)) _ _ fun y T' hT => ?_
    rw [mean_pure', mean_lawWith_pure]
    exact h _ T' fun z hz => (hT z fun j => hz j.succ).trans (update_of_ne (hz 0) ..)
/-- The program makes at most `c` calls, and while the table stays within `N` points its result is within `ε` of `p`. -/
def Near (N c : ℕ) (ε : ℝ≥0∞) (p : PMF α) (P : Prog Q R α) : Prop := P.Calls (fun _ => true) c ∧
  ∀ T : Tab R, T.size + c ≤ N → ∀ F : α → ℝ≥0∞, (∀ a, F a ≤ 1) → mean p F ≤ mean (lawWith (ro μ) P T) (fun r => F r.1) + ε
theorem Near.each {N c : ℕ} {ε : ℝ≥0∞} {p : PMF α} {P : Prog Q R α} (h : Near μ N c ε p P) (n : ℕ) :
    Near μ N (n * c) (n * ε) (each n fun _ => p) (each n fun _ => P) := by
  refine ⟨.each fun _ => h.1, ?_⟩
  induction n with
  | zero => exact fun T _ F _ => (mean_pure ..).trans_le ((mean_pure (_, T) fun r => F r.1).ge.trans le_self_add)
  | succ n ih =>
    intro T hT F F1
    rw [Nat.succ_mul, add_comm _ c, Nat.cast_add, ← add_assoc] at hT
    rw [each_succ, each_succ, mean_bind', mean_lawWith_seq, Nat.cast_succ, add_mul, one_mul, ← add_assoc, ← mean_add_const]
    refine (h.2 T (le_self_add.trans hT) _ fun _ => mean_le_one _ F1).trans (add_le_add_left (mean_mono _ fun r hr => ?_) _)
    rw [mean_bind', mean_lawWith_seq]
    simpa only [mean_pure', mean_lawWith_pure] using
      ih r.2 ((add_le_add_left (ro_table_grows μ h.1.law (fun _ => rfl) T r hr) _).trans hT) _ fun v => F1 (Fin.cons r.1 v)
end Tables

theorem halves (a b : ℕ) : (2 : ℝ≥0∞) ^ a * 2⁻¹ ^ (a + b) = 2⁻¹ ^ b := by
  rw [pow_add, ← mul_assoc, ← mul_pow, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow, one_mul]
theorem ofFn_seedOf (o : Out) : List.ofFn (seedOf o) = take 64 o := Fin.ofFn_take_eq_take_ofFn (by norm_num) o

variable {Z α : Type} {V : Z → Type} {μ : (z : Bytes ⊕ Z) → PMF (Two (fun _ => Out) V z)} (hμ : ∀ b, μ (.inl b) = Common.unif Out)
  (T : Tab (Two (fun _ : Bytes => Out) V)) {n : ℕ}
theorem encard_le {β : Type} {f : β → Bytes} (inj : Injective f) : {b | T (.inl (f b)) ≠ none}.encard ≤ T.size :=
  Set.encard_le_encard_of_injOn (f := fun b => .inl (f b)) (fun _ h => h) (Sum.inl_injective.comp inj).injOn
/-- Some seed is in the table or comes twice. -/
def Stale (y : Fin 64 → Out) : Prop := ∃ j, take 64 (y j) ∈ {b | T (.inl b) ≠ none} ∪ (fun i => take 64 (y i)) '' {i | i ≠ j}
theorem stale_rare (size : T.size + 64 ≤ n) : mean (Common.unif (Fin 64 → Out)) (fun y => ind (Stale T y)) ≤ n * 2⁻¹ ^ 378 := by
  refine (Proof.union_le _ _ (ε := n / 2 ^ (8 * 64)) fun j => ?_).trans ?_
  · rw [unif_pi, mean_each_update _ j, mean_comm]
    refine mean_le _ fun v _ => le_trans (le_of_eq (congrArg _ (funext fun a => ?_)))
      (mean_take_set 64 (by norm_num) ({b | T (.inl b) ≠ none} ∪ (fun i => take 64 (v i)) '' {i | i ≠ j}) n ?_)
    · rw [update_self, Set.image_congr (g := fun i => take 64 (v i)) fun i hi => by rw [update_of_ne hi]]
    · refine (Set.encard_union_le ..).trans (le_trans (add_le_add (encard_le T injective_id) ?_) size)
      exact (Set.encard_image_le ..).trans ((Set.encard_le_encard (Set.subset_univ _)).trans_eq (by simp))
  · rw [← halves 6 378, Nat.card_fin, div_eq_mul_inv, ENNReal.inv_pow, mul_left_comm]
    refine mul_le_mul_right (mul_le_mul' (by norm_num) (pow_le_pow_of_le_one zero_le (by norm_num) (by norm_num))) _
variable (R : Rules) (k : Public) (mu : Bytes)
/-- The table holds the input of some candidate. -/
def Known (x : Pad 11) : Prop := ∃ j, T (.inl (mu ++ w1Encode (R.high k x j))) ≠ none
theorem known_rare (size : T.size ≤ n) : mean (Common.unif (Pad 11)) (fun x => ind (Known T R k mu x)) ≤ n * (1 / 2 ^ 8000) := by
  have c := (encard_le T (f := fun w => mu ++ w1Encode w) fun _ _ e => w1Encode_injective (List.append_cancel_left e)).trans size
  have f := Set.finite_of_encard_le_coe c
  rw [f.encard_eq_coe_toFinset_card, Nat.cast_le] at c
  refine (mean_ind_mono _ (E' := fun x => ∃ w ∈ f.toFinset, ∃ j, R.high k x j = w) fun x _ ⟨j, h⟩ =>
    ⟨_, f.mem_toFinset.2 h, j, rfl⟩).trans ((mean_ind_exists_le ..).trans ?_)
  refine (sum_le_card_nsmul _ _ _ fun w _ => Proof.high_rare R k w).trans ?_
  rw [nsmul_eq_mul]; gcongr
theorem calls_steered (x : Pad 11) :
    (steered R (fun b => call (R := Two (fun _ => Out) V) (.inl b)) k mu x).Calls (fun _ => true) 128 :=
  .bind_le (.each fun _ => .call_one _) (fun _ => .bind (.each fun _ => .map (.call_one _)) fun _ => .pure _ 0) le_rfl
include hμ
theorem hash_new {m : ℕ} (f : Fin m → Bytes) (g : Out → α) (inj : Injective f) (new : ∀ j, T (.inl (f j)) = none)
    (φ : (Fin m → α) → ℝ≥0∞) (ψ : (Fin m → α) × _ → ℝ≥0∞) (h : ∀ y T', (∀ z, (∀ j, z ≠ .inl (f j)) → T' z = T z) → φ y ≤ ψ (y, T')) :
    mean (Common.unif (Fin m → Out)) (fun o => φ fun j => g (o j)) ≤
      mean (lawWith (ro μ) (each m fun j => .ask (.inl (f j)) fun r => .ret (g r)) T) ψ := by
  refine le_of_eq_of_le ?_ (each_new μ (fun j => .inl (f j)) (fun _ => g) (Sum.inl_injective.comp inj) T new φ ψ h)
  simp only [hμ]
  rw [unif_pi, ← pi_eq_each, ← pi_eq_each, pi_map, mean_map]
/-- **Steering** from a table that holds no input of a candidate. -/
theorem steer (x : Pad 11) (new : ¬ Known T R k mu x) (size : T.size + 64 ≤ n) (F : Option Pick → ℝ≥0∞) (F1 : ∀ a, F a ≤ 1) :
    mean (freshly R k x) F ≤
      mean (lawWith (ro μ) (steered R (fun b => call (R := Two (fun _ => Out) V) (.inl b)) k mu x) T) (fun r => F r.1) + n * 2⁻¹ ^ 378 := by
  let out (y : Fin 64 → Out) (c : Fin 64 → Chal) : Option Pick :=
    (R.pick k x c).map fun j => ⟨offsetVec (R.offset k x), R.high k x j, take 64 (y j), c j⟩
  let Φ (y : Fin 64 → Out) := mean (Common.unif (Fin 64 → Out)) fun o => F (out y fun j => sampleInBall (o j))
  have e : mean (freshly R k x) F = mean (Common.unif (Fin 64 → Out)) Φ := by simp only [freshly, mean_bind', mean_pure', Φ, out]
  rw [e, steered, mean_lawWith_seq]
  refine (mean_le_add_bad _ (g' := fun y => ind (¬ Stale T y) * Φ y) (B := Stale T) (fun _ => mean_le_one _ fun _ => F1 _)
    fun y _ h => by rw [ind_pos h, one_mul]).trans (add_le_add ?_ (stale_rare T size))
  refine hash_new hμ T _ id (fun i j e => Proof.high_injective R k x (w1Encode_injective (List.append_cancel_left e)))
    (fun j => not_not.1 fun h => new ⟨j, h⟩) (fun y => ind (¬ Stale T y) * Φ y) _ fun y T' same => ?_
  by_cases s : Stale T y
  · rw [ind_neg (not_not.2 s), zero_mul]; exact zero_le
  rw [ind_pos s, one_mul, mean_lawWith_seq]
  refine hash_new hμ T' (fun j => List.ofFn (seedOf (y j))) sampleInBall (fun i j e => ?_) (fun j => ?_) (fun c => F (out y c)) _
    fun c _ _ => Eq.ge (mean_lawWith_pure ..)
  · by_contra ne
    simp only [ofFn_seedOf] at e
    exact s ⟨j, .inr ⟨i, ne, e⟩⟩
  · rw [same _ fun i e => ?_, ofFn_seedOf]
    · exact not_not.1 fun h => s ⟨j, .inl h⟩
    · have := congrArg List.length (Sum.inl_injective e)
      rw [List.length_ofFn, List.length_append, length_w1Encode] at this
      omega

end Glaze.Game.Signing.Fresh
