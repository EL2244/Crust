import Mathlib
/-! # Counting matrices with a large left kernel -/
open Finset Matrix
open Module Classical
namespace QuorumLock.Kernels
variable {F : Type*} [Field F] [Fintype F]

noncomputable def A {r K : ℕ} (H : Matrix (Fin r) (Fin K) F) : Matrix (Fin r) (Fin (K+1)) F := Matrix.of fun i => Fin.cons 1 (H i)
noncomputable def lk {r K : ℕ} (H : Matrix (Fin r) (Fin K) F) : Submodule F (Fin r → F) := LinearMap.ker (Matrix.vecMulLinear (A H))

theorem mem_lk {r K : ℕ} (H : Matrix (Fin r) (Fin K) F) (w : Fin r → F) :
    w ∈ lk H ↔ (∑ i, w i = 0) ∧ ∀ k, ∑ i, w i * H i k = 0 := by
  simp only [lk, LinearMap.mem_ker, Matrix.vecMulLinear_apply, funext_iff, Fin.forall_fin_succ, Pi.zero_apply,
    Matrix.vecMul, dotProduct, A, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, mul_one]

theorem kercard {r m : ℕ} (W : Fin m → (Fin r → F)) (hW : LinearIndependent F W) :
    Fintype.card {c : Fin r → F // ∀ j, ∑ i, W j i * c i = 0} = Fintype.card F ^ (r - m) := by
  let M : Matrix (Fin m) (Fin r) F := Matrix.of W
  have hrk : finrank F (LinearMap.range M.mulVecLin) = m := by
    have := Matrix.rank_eq_finrank_span_row M
    rw [Matrix.rank] at this; rw [this]
    have e : Set.range M.row = Set.range W := rfl
    rw [e, finrank_span_eq_card hW, Fintype.card_fin]
  have hker := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [hrk, Module.finrank_fin_fun] at hker
  have e : Fintype.card {c : Fin r → F // ∀ j, ∑ i, W j i * c i = 0} = Fintype.card (LinearMap.ker M.mulVecLin) := by
    refine Fintype.card_congr (Equiv.subtypeEquivRight ?_)
    intro c
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff, Pi.zero_apply, Matrix.mulVec, dotProduct, M,
      Matrix.of_apply]
  rw [e, Module.card_eq_pow_finrank (K := F)]
  congr 1; omega

theorem fixedW {r K ρ : ℕ} (W : Fin ρ → (Fin r → F)) (hW : LinearIndependent F W) :
    (Finset.univ.filter (fun H : Matrix (Fin r) (Fin K) F => ∀ j, W j ∈ lk H)).card ≤ Fintype.card F ^ ((r - ρ) * K) := by
  rw [← Fintype.card_subtype]
  let T := {c : Fin r → F // ∀ j, ∑ i, W j i * c i = 0}
  have inj : Function.Injective (fun H : {H : Matrix (Fin r) (Fin K) F // ∀ j, W j ∈ lk H} =>
      (fun k => (⟨fun i => H.1 i k, fun j => ((mem_lk H.1 (W j)).1 (H.2 j)).2 k⟩ : T))) := by
    intro a b h; apply Subtype.ext; funext i k
    have := congrArg (fun g => (g k).1 i) h; simpa using this
  refine (Fintype.card_le_of_injective _ inj).trans ?_
  rw [Fintype.card_fun, Fintype.card_fin, kercard W hW, ← pow_mul]

theorem hypcard {r ρ : ℕ} (hr : 1 ≤ r) :
    Fintype.card {W : Fin ρ → (Fin r → F) // ∀ j, ∑ i, W j i = 0} ≤ Fintype.card F ^ ((r - 1) * ρ) := by
  let one : Fin 1 → (Fin r → F) := fun _ _ => 1
  have li : LinearIndependent F one := by
    refine Fintype.linearIndependent_iff.2 (fun g hg i => ?_)
    have := congrFun hg ⟨0, hr⟩
    simp only [Fin.sum_univ_one, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, one, mul_one, Pi.zero_apply] at this
    rw [Subsingleton.elim i 0]; exact this
  let T := {c : Fin r → F // ∀ j, ∑ i, one j i * c i = 0}
  have inj : Function.Injective (fun W : {W : Fin ρ → (Fin r → F) // ∀ j, ∑ i, W j i = 0} =>
      (fun j => (⟨W.1 j, fun _ => by simpa [one] using W.2 j⟩ : T))) := by
    intro a b h; apply Subtype.ext; funext j
    have := congrArg (fun g => (g j).1) h; simpa using this
  refine (Fintype.card_le_of_injective _ inj).trans ?_
  rw [Fintype.card_fun, Fintype.card_fin, kercard one li, ← pow_mul]

theorem fixedH {r K ρ : ℕ} (H : Matrix (Fin r) (Fin K) F) (h : ρ ≤ finrank F (lk H)) :
    ∏ i : Fin ρ, (Fintype.card F ^ ρ - Fintype.card F ^ (i : ℕ)) ≤
      (Finset.univ.filter (fun W : Fin ρ → (Fin r → F) => LinearIndependent F W ∧ ∀ j, W j ∈ lk H)).card := by
  rw [← Fintype.card_subtype]
  have e : {W : Fin ρ → (Fin r → F) // LinearIndependent F W ∧ ∀ j, W j ∈ lk H} ≃
      {s : Fin ρ → lk H // LinearIndependent F s} :=
    { toFun := fun W => ⟨fun j => ⟨W.1 j, W.2.2 j⟩, LinearIndependent.of_comp (lk H).subtype W.2.1⟩
      invFun := fun s => ⟨fun j => (s.1 j : Fin r → F), s.2.map' _ (Submodule.ker_subtype _), fun j => (s.1 j).2⟩
      left_inv := fun W => rfl
      right_inv := fun s => rfl }
  have c := card_linearIndependent (K := F) (V := lk H) h
  rw [Nat.card_eq_fintype_card] at c
  rw [Fintype.card_congr e, c]
  refine Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun i _ => Nat.sub_le_sub_right ?_ _)
  exact Nat.pow_le_pow_right Fintype.card_pos h

theorem count {r K ρ : ℕ} (hr : 1 ≤ r) :
    (Finset.univ.filter (fun H : Matrix (Fin r) (Fin K) F => ρ ≤ finrank F (lk H))).card *
      ∏ i : Fin ρ, (Fintype.card F ^ ρ - Fintype.card F ^ (i : ℕ)) ≤
      Fintype.card F ^ ((r - 1) * ρ) * Fintype.card F ^ ((r - ρ) * K) := by
  set P : Matrix (Fin r) (Fin K) F → (Fin ρ → (Fin r → F)) → Prop := fun H W => LinearIndependent F W ∧ ∀ j, W j ∈ lk H
  have dbl : ∑ H, (Finset.univ.filter (fun W => P H W)).card = ∑ W, (Finset.univ.filter (fun H => P H W)).card := by
    simp only [Finset.card_filter]; exact Finset.sum_comm
  have lo : (Finset.univ.filter (fun H : Matrix (Fin r) (Fin K) F => ρ ≤ finrank F (lk H))).card *
      ∏ i : Fin ρ, (Fintype.card F ^ ρ - Fintype.card F ^ (i : ℕ)) ≤ ∑ H, (Finset.univ.filter (fun W => P H W)).card := by
    rw [Finset.card_eq_sum_ones, Finset.sum_mul, one_mul, Finset.sum_filter]
    refine Finset.sum_le_sum (fun H _ => ?_)
    split_ifs with h
    · exact fixedH H h
    · exact Nat.zero_le _
  have up : ∀ W : Fin ρ → (Fin r → F), (Finset.univ.filter (fun H => P H W)).card ≤
      if ∀ j, ∑ i, W j i = 0 then Fintype.card F ^ ((r - ρ) * K) else 0 := by
    intro W
    split_ifs with hz
    · by_cases li : LinearIndependent F W
      · exact le_trans (Finset.card_le_card (fun H hH => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hH ⊢; exact hH.2)) (fixedW W li)
      · have : Finset.univ.filter (fun H => P H W) = ∅ := Finset.filter_false_of_mem (fun H _ h => li h.1)
        rw [this]; simp
    · have : Finset.univ.filter (fun H => P H W) = ∅ :=
        Finset.filter_false_of_mem (fun H _ h => hz (fun j => ((mem_lk H (W j)).1 (h.2 j)).1))
      rw [this]; simp
  calc _ ≤ _ := lo
    _ = _ := dbl
    _ ≤ ∑ W : Fin ρ → (Fin r → F), (if ∀ j, ∑ i, W j i = 0 then Fintype.card F ^ ((r - ρ) * K) else 0) :=
        Finset.sum_le_sum (fun W _ => up W)
    _ = (Finset.univ.filter (fun W : Fin ρ → (Fin r → F) => ∀ j, ∑ i, W j i = 0)).card * Fintype.card F ^ ((r - ρ) * K) := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    _ ≤ _ := by
        refine Nat.mul_le_mul_right _ ?_
        rw [← Fintype.card_subtype]; exact hypcard hr

theorem weier (a : ℕ → ℝ) (h0 : ∀ i, 0 ≤ a i) (h1 : ∀ i, a i ≤ 1) (m : ℕ) :
    1 - ∑ i ∈ Finset.range m, a i ≤ ∏ i ∈ Finset.range m, (1 - a i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    have hS : 0 ≤ ∑ i ∈ Finset.range m, a i := Finset.sum_nonneg (fun i _ => h0 i)
    have := mul_le_mul_of_nonneg_right ih (sub_nonneg.2 (h1 m))
    nlinarith [h0 m]

theorem prod_ge (Q ρ : ℕ) (hQ : 3 ≤ Q) : Q ^ (ρ * ρ) ≤ 2 * ∏ i : Fin ρ, (Q ^ ρ - Q ^ (i : ℕ)) := by
  rw [Fin.prod_univ_eq_prod_range (fun i => Q ^ ρ - Q ^ i)]
  have cast : ((∏ i ∈ Finset.range ρ, (Q ^ ρ - Q ^ i) : ℕ) : ℝ) = ∏ i ∈ Finset.range ρ, ((Q : ℝ) ^ ρ - (Q : ℝ) ^ i) := by
    rw [Nat.cast_prod]; refine Finset.prod_congr rfl (fun i hi => ?_)
    rw [Nat.cast_sub (Nat.pow_le_pow_right (by omega) (le_of_lt (Finset.mem_range.1 hi)))]; push_cast; ring
  suffices h : (Q : ℝ) ^ (ρ * ρ) ≤ 2 * ∏ i ∈ Finset.range ρ, ((Q : ℝ) ^ ρ - (Q : ℝ) ^ i) by
    rw [← cast] at h; exact_mod_cast h
  set x : ℝ := (Q : ℝ)⁻¹ with hx
  have Qpos : (0 : ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  have x0 : 0 ≤ x := inv_nonneg.2 Qpos.le
  have x3 : x ≤ 1 / 3 := by rw [hx]; exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; exact_mod_cast hQ)
  have step : ∀ i ∈ Finset.range ρ, (Q : ℝ) ^ ρ - (Q : ℝ) ^ i = (Q : ℝ) ^ ρ * (1 - x ^ (ρ - 1 - i + 1)) := by
    intro i hi; have hi := Finset.mem_range.1 hi
    have e : ρ - 1 - i + 1 = ρ - i := by omega
    rw [e, mul_sub, mul_one, hx, inv_pow, ← div_eq_mul_inv]
    congr 1; rw [eq_div_iff (pow_ne_zero _ Qpos.ne'), ← pow_add]; congr 1; omega
  rw [Finset.prod_congr rfl step, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← pow_mul,
    Finset.prod_range_reflect (fun j => 1 - x ^ (j + 1)) ρ]
  have W := weier (fun j => x ^ (j + 1)) (fun j => pow_nonneg x0 _) (fun j => pow_le_one₀ x0 (by linarith)) ρ
  have G : ∑ j ∈ Finset.range ρ, x ^ (j + 1) ≤ 1 / 2 := by
    have e : ∑ j ∈ Finset.range ρ, x ^ (j + 1) = x * ((x ^ ρ - 1) / (x - 1)) := by
      rw [← geom_sum_eq (by linarith), Finset.mul_sum]; congr 1; funext j; ring
    rw [e]
    have xr : 0 ≤ x ^ ρ := pow_nonneg x0 _
    have xr1 : x ^ ρ ≤ 1 := pow_le_one₀ x0 (by linarith)
    rw [div_eq_mul_inv, show (x - 1)⁻¹ = -(1 - x)⁻¹ by rw [← inv_neg, neg_sub]]
    have h1x : 0 < 1 - x := by linarith
    have : x * ((x ^ ρ - 1) * -(1 - x)⁻¹) = x * (1 - x ^ ρ) / (1 - x) := by field_simp; ring
    rw [this, div_le_iff₀ h1x]; nlinarith
  have P0 : (0 : ℝ) ≤ (Q : ℝ) ^ (ρ * ρ) := by positivity
  nlinarith

theorem count_pow {r K ρ : ℕ} (hr : 1 ≤ r) (hQ : 3 ≤ Fintype.card F) :
    (Finset.univ.filter (fun H : Matrix (Fin r) (Fin K) F => ρ ≤ finrank F (lk H))).card * Fintype.card F ^ (ρ * ρ) ≤
      2 * Fintype.card F ^ ((r - 1) * ρ + (r - ρ) * K) := by
  have c := count (F := F) (K := K) (ρ := ρ) hr
  have p := prod_ge (Fintype.card F) ρ hQ
  rw [pow_add]
  calc _ ≤ (Finset.univ.filter (fun H : Matrix (Fin r) (Fin K) F => ρ ≤ finrank F (lk H))).card *
        (2 * ∏ i : Fin ρ, (Fintype.card F ^ ρ - Fintype.card F ^ (i : ℕ))) := Nat.mul_le_mul_left _ p
    _ = 2 * ((Finset.univ.filter (fun H : Matrix (Fin r) (Fin K) F => ρ ≤ finrank F (lk H))).card *
        ∏ i : Fin ρ, (Fintype.card F ^ ρ - Fintype.card F ^ (i : ℕ))) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ c
instance fact5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩
theorem lk_rank {r K : ℕ} (H : Matrix (Fin r) (Fin K) F) :
    finrank F (lk H) + finrank F (LinearMap.range (Matrix.vecMulLinear (A H))) = r := by
  have := LinearMap.finrank_range_add_finrank_ker (Matrix.vecMulLinear (A H))
  rw [Module.finrank_fin_fun] at this; rw [add_comm]; exact this
end QuorumLock.Kernels
