import QuantumEngine.RecordCallBounds
import QuantumEngine.RecordCallLemma
/-! The model, the run, and the collision bound, Theorem M(a). -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding
noncomputable section
namespace QueryEngine.IdealPermModel

open Classical Matrix
variable {W X : Type} [Fintype W] [Fintype X] [DecidableEq X] {ψ : H X} {j t : ℕ} {x y : X}
/-- A program: unitaries v on the registers, and calls, written in the Fourier basis of the answer.  On the basis state w,
call i asks π (or π⁻¹ if inv) at ad and applies the sign ph of the value; signs are all 1 (η = 0) or sum to 0. -/
structure Run (W X : Type) [Fintype W] [Fintype X] where
  q : ℕ
  v : ℕ → Matrix W W ℂ
  uv : ∀ i, UniM (v i)
  ad : ℕ → W → X
  inv : ℕ → W → Bool
  ph : ℕ → W → X → ℝ
  sg : ∀ i w y, |ph i w y| = 1
  bal : ∀ i w, (∀ y, ph i w y = 1) ∨ ∑ y, ph i w y = 0
/-- The matrix of the first i calls with the permutation σ. -/
def Run.mat (𝒮 : Run W X) (σ : Equiv.Perm X) : ℕ → Matrix W W ℂ
  | 0 => 𝒮.v 0
  | i + 1 => 𝒮.v (i + 1) * (diagonal (fun w => (𝒮.ph i w (if 𝒮.inv i w then σ.symm (𝒮.ad i w) else σ (𝒮.ad i w)) : ℂ)) * 𝒮.mat σ i)
/-- The chance of acc when σ is uniform and the registers are in the state f σ. -/
def prob (f : Equiv.Perm X → W → ℂ) (acc : W → Prop) : ℝ :=
  (∑ σ, ∑ w, if acc w then ‖f σ w‖ ^ 2 else 0) / (Fintype.card X).factorial
def gr (σ : Equiv.Perm X) : Rc X := univ.image fun x => (x, σ x)
theorem mem_gr {σ : Equiv.Perm X} {e : X × X} : e ∈ gr σ ↔ σ e.1 = e.2 := by simp [gr, Prod.ext_iff]
theorem full_gr (σ : Equiv.Perm X) : Full univ univ (gr σ) :=
  ⟨⟨fun _ _ => ⟨mem_univ _, mem_univ _⟩, fun e a e' b c => by
    rw [mem_gr] at a b
    have : e.1 = e'.1 := c.elim (fun c => c) fun c => σ.injective (a.trans (c.trans b.symm))
    exact Prod.ext this (by rw [← a, ← b, this])⟩, card_image_of_injective _ fun _ _ h => congrArg Prod.fst h⟩
theorem V_supp {π : Rc X} (z : V univ univ ψ π ≠ 0) : ∃ σ, gr σ = π := by
  obtain ⟨D, -, k⟩ := exists_ne_zero_of_sum_ne_zero z
  have f := (ite_ne_right_iff.1 k).1.1
  choose g a b using fun x => f.one (mem_univ x)
  refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.1 fun x x' e =>
    congrArg Prod.fst (f.1.2 _ (a x) _ (a x') (Or.inr e))), ?_⟩
  ext ⟨x, y⟩; rw [mem_gr]
  exact ⟨fun e => (show g x = y from e) ▸ a x, fun e => (b x y e).symm⟩
theorem V_norm (ψ : H X) : ‖V univ univ ψ‖ ^ 2 = ∑ σ, ‖V univ univ ψ (gr σ)‖ ^ 2 := by
  rw [reg_norm, ← sum_image (f := fun π => ‖V univ univ ψ π‖ ^ 2) fun σ _ σ' _ e => Equiv.ext fun x =>
    (mem_gr (e := (x, σ' x))).1 (e ▸ mem_gr.2 rfl)]
  exact (sum_subset (subset_univ _) fun π _ n => by
    rw [by_contra fun z => n (mem_image.2 ((V_supp z).imp fun σ e => ⟨mem_univ σ, e⟩))]; simp).symm
theorem tp_gr (σ : Equiv.Perm X) : tp (gr σ) = gr σ.symm := by
  ext e; rw [mem_tp, mem_gr, mem_gr, Equiv.symm_apply_eq, eq_comm]; rfl
theorem tr_bd : Bd (tr : H X →ₗ[ℂ] H X) 1 := (bd_sq one_pos.le).2 fun v => by rw [tr_norm]; simp
theorem Oq_bd {ph : X → ℝ} (hp : ∀ y, |ph y| = 1) : Bd (Oq x fun y => ph y) 1 := dg_bd one_pos.le fun D => by
  split_ifs with m
  · by_cases c : ∃ y, (x, y) ∈ D
    · rw [one_y m c.choose_spec, Complex.norm_real]; exact (hp _).le
    · simp [not_exists.1 c]
  · simp
theorem Oc_bd' {ph : X → ℝ} (hp : ∀ y, |ph y| = 1) : Bd (Oc x (fun y => ph y) j) 1 :=
  (proj_bd (pj_proj _)).con (((uni_bd (Uni.refl Qx_proj)).con (Oq_bd hp)).con (uni_bd (Uni.refl Qx_proj)))
theorem del0 (n t : ℕ) : 0 ≤ del n t := by unfold del; positivity
theorem blk_bd {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {A : W → E →ₗ[ℂ] E} {c : ℝ} (c0 : 0 ≤ c) (h : ∀ w, Bd (A w) c) : Bd (blk A) c := (bd_sq c0).2 fun v => by
  rw [reg_norm, reg_norm, mul_sum]; exact sum_le_sum fun w _ => (bd_sq c0).1 (h w) _
theorem blk_bd_form {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {A : W → E →ₗ[ℂ] E} {P Q : E →ₗ[ℂ] E} {c : ℝ} (c0 : 0 ≤ c) (h : ∀ w, Bd (P * A w * Q) c) :
    Bd (amp P * blk A * amp Q) c := by
  rw [show amp P * blk A * amp Q = blk fun w => P * A w * Q by ext1 v; ext1 w; simp]; exact blk_bd c0 h
theorem amp_not {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (P : E →ₗ[ℂ] E) : (1 - amp P : Reg W E →ₗ[ℂ] _) = amp (1 - P) := by ext1 v; ext1 w; simp
def mx (m : Matrix W W ℂ) : Reg W (H X) →ₗ[ℂ] Reg W (H X) where
  toFun Ψ := WithLp.toLp 2 fun w => ∑ w', m w w' • Ψ w'
  map_add' _ _ := by ext1 w; simp [sum_add_distrib]
  map_smul' c _ := by ext1 w; simp [smul_sum, smul_comm c]
theorem mx_ap (m : Matrix W W ℂ) (Ψ : Reg W (H X)) (w) : mx m Ψ w = ∑ w', m w w' • Ψ w' := rfl
theorem mx_comm (m : Matrix W W ℂ) (K : H X →ₗ[ℂ] H X) : Commute (amp K) (mx m) := by
  ext1 Ψ; ext1 w; simp [mx_ap]
theorem mx_bd {m : Matrix W W ℂ} (u : UniM m) : Bd (mx m : Reg W (H X) →ₗ[ℂ] _) 1 := (bd_sq one_pos.le).2 fun Ψ => by
  have k : ∀ a b, ∑ w, starRingEnd ℂ (m w a) * m w b = if a = b then 1 else 0 := fun a b => by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun u.1 a) b
  rw [one_pow, one_mul, ← nsq, ← nsq, PiLp.inner_apply, PiLp.inner_apply]
  simp only [mx_ap, sum_inner]
  simp only [inner_sum, inner_smul_left, inner_smul_right, mul_sum, ← mul_assoc]
  rw [sum_comm]
  refine le_of_eq (congrArg _ (sum_congr rfl fun a _ => ?_))
  rw [sum_comm]; simp only [← sum_mul, mul_comm (m _ _), k]; simp
/-- Ψ is harmonic of size at most j on each basis state, and VΨ is the state f beside a uniform σ. -/
structure Val (j : ℕ) (Ψ : Reg W (H X)) (f : Equiv.Perm X → W → ℂ) : Prop where
  on : ∀ w, On univ univ (· < j + 1) (Ψ w)
  nul : ∀ w, Nul (Ψ w)
  rep : ∀ σ w, V univ univ (Ψ w) (gr σ) = wt (Fintype.card X) * f σ w
variable {Ψ : Reg W (H X)} {f : Equiv.Perm X → W → ℂ}
theorem Val.mx (a : Val j Ψ f) (m : Matrix W W ℂ) : Val j (mx m Ψ) fun σ => m *ᵥ f σ :=
  ⟨fun w => on_iff.2 (Submodule.sum_mem _ fun w' _ => on_iff.1 ((a.on w').smul _)), fun w => Nul.sum _ fun w' _ => (a.nul w').smul _,
    fun σ w => by simp only [mx_ap, map_sum, map_smul, sum_ap, PiLp.smul_apply, a.rep, smul_eq_mul, mulVec, dotProduct, mul_sum,
      mul_left_comm]⟩
theorem Val.cut (a : Val j Ψ f) (p : W → Prop) : Val j (Eng.Th p Ψ) fun σ w => if p w then f σ w else 0 := by
  refine ⟨fun w => ?_, fun w => ?_, fun σ w => ?_⟩ <;> rw [Eng.Th, blk_ap] <;> split_ifs
  exacts [a.on w, fun _ z => absurd rfl z, a.nul w, ⟨by simp, by simp⟩, a.rep σ w, by simp]
theorem Val.prob (a : Val j Ψ f) (p : W → Prop) : prob f p = ‖amp (V univ univ) (Eng.Th p Ψ)‖ ^ 2 := by
  rw [reg_norm, IdealPermModel.prob, sum_comm, sum_div]
  refine sum_congr rfl fun w _ => ?_
  rw [amp_ap, V_norm, sum_div]
  refine sum_congr rfl fun σ _ => ?_
  rw [(a.cut p).rep, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, wt, inv_sqrt_sq' (Nat.cast_nonneg _),
    div_eq_inv_mul]
  split_ifs <;> simp
def st0 (i : W → ℂ) : Reg W (H X) := WithLp.toLp 2 fun w => WithLp.toLp 2 fun D => if D = ∅ then i w else 0
theorem val0 (i : W → ℂ) : Val 0 (st0 i : Reg W (H X)) fun _ => i := by
  have z : ∀ w e, an e ((st0 i : Reg W (H X)) w) = 0 := fun w e => by ext C; simp [an_ap, st0]
  refine ⟨fun w D z => ?_, fun w => ⟨by simp [z], by simp [z]⟩, fun σ w => ?_⟩
  · obtain rfl := (ite_ne_right_iff.1 z).1; simp [Mt]
  · rw [V_ap, sum_eq_single ∅ (fun D _ n => by simp [st0, n]) (by simp)]; simp [st0, full_gr]
/-- The compressed calls of a stage that starts at size j, with the cap j + i + 1 at call i. -/
def Run.C (𝒮 : Run W X) (j t i : ℕ) : Reg W (H X) →ₗ[ℂ] Reg W (H X) := blk fun w => if ∀ y, 𝒮.ph i w y = 1 then 1 else
  Ob (𝒮.inv i w) (𝒮.ad i w) (𝒮.ph i w) (min (j + i + 1) t)
theorem Run.C_bd (𝒮 : Run W X) (j t i : ℕ) : Bd (𝒮.C j t i) 1 := blk_bd one_pos.le fun w => by
  unfold Ob; split_ifs; exacts [proj_bd Proj.one, (tr_bd.con (Oc_bd' (𝒮.sg i w))).con tr_bd, Oc_bd' (𝒮.sg i w)]
variable (h : 2 * t + 1 < Fintype.card X)
include h
theorem Val.iso (a : Val j Ψ f) (l : j ≤ t) : ‖Ψ‖ ^ 2 ≤ ‖amp (V univ univ) Ψ‖ ^ 2 ∧
    ‖amp (V univ univ) Ψ‖ ^ 2 ≤ (1 + t / (Fintype.card X - 2 * t)) * ‖Ψ‖ ^ 2 := by
  have k := fun w => IdealPermModel.iso (t := t) rfl (by rw [card_univ]; omega) _ (by omega) _ (a.on w) (a.nul w)
  rw [reg_norm Ψ, reg_norm (amp _ Ψ), mul_sum]
  exact ⟨sum_le_sum fun w _ => (k w).1, sum_le_sum fun w _ => (k w).2⟩
/-- Lemma 3(a). -/
theorem call1 {ph : X → ℝ} (hp : ∀ y, |ph y| = 1) (l : j < t) (o : On univ univ (· < j + 1) ψ) (n : Nul ψ) :
    ∃ χ, On univ univ (· < j + 1 + 1) χ ∧ Nul χ ∧ V univ univ χ = Oq x (fun y => ph y) (V univ univ ψ) ∧
      ‖χ - Oc x (fun y => ph y) (j + 1) ψ‖ ≤ 2 * del (Fintype.card X) t * ‖V univ univ ψ‖ := by
  have o1 : On univ univ (· < t + 1) ψ := o.mono (by omega)
  have r1 := (core (x := x) h o1 n).1
  have rO : ∀ {u : H X} {D}, Oq x (fun y => ph y) u D ≠ 0 → u D ≠ 0 := fun z k => z (by rw [Oq, dg_ap, k, mul_zero])
  have oK : On univ univ (· < j + 1 + 1) ((1 - 2 * Qx x) ψ) := by
    rw [K_val o n]
    refine ((o.sub fun D z => o D (pj_nz z).2).mono (by omega)).add fun D z => ⟨(pj_nz z).1, ?_⟩
    obtain ⟨y, -, k⟩ := exists_ne_zero_of_sum_ne_zero ((r_adj x _ D).symm.trans_ne (pj_nz z).2)
    obtain ⟨c, k⟩ := ite_ne_right_iff.1 k
    have := (o _ fun e => k (by rw [dg_ap, e, mul_zero])).2
    have := card_erase_add_one c; omega
  obtain ⟨χ, a, b, c⟩ := reach rfl _ _ (show On univ univ _ (Oq x (fun y => ph y) _) from fun D z => oK D (rO z))
  have e : V univ univ χ = Oq x (fun y => ph y) (V univ univ ψ) := by
    rw [c, ← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, ← ((V_row x _).sub fun D z => V_row x ψ D (rO z)).norm]
    refine sum_eq_zero fun y _ => ?_
    rw [map_sub, ← V_an fun D z => r1 D (rO z), an_O _ r1, an_O _ (V_row x ψ), map_smul, K_val o n, map_add, map_sub, an_e0,
      sub_zero, map_add, V_K o]; simp
  refine ⟨χ, a, b, e, ?_⟩
  have cm := cq_comm (rest_pj x (·.card < j + 1)) (O := Oq x fun y => ph y) (pd _ _)
  rw [Oc, cm.eq, Module.End.mul_apply, (pj_fix_iff (p := fun D => (rest x D).card < j + 1)).2 fun D z => (card_filter_le _ _).trans_lt (o D z).2]
  refine (record_call_uncapped h (fun y => (Complex.norm_real _).trans (hp y)) o1 n (a.mono (by omega)) b e).trans ?_
  have k := fun (u : H X) (o : On univ univ (· < t + 1) u) n => abs_le_of_sq_le_sq' (iso (t := t) rfl (by rw [card_univ]; omega) _ le_rfl u o n).1
    (norm_nonneg _) |>.2
  have k1 := (k χ (a.mono (by omega)) b).trans (e ▸ Oq_bd hp _)
  linarith [mul_le_mul_of_nonneg_left (add_le_add k1 (k ψ o1 n)) (del0 (Fintype.card X) t)]
/-- Lemma 3(b), for all pairs of Λ. -/
theorem held (o : On univ univ (· < t + 1) ψ) (n : Nul ψ) (Λ : Rc X) (e : ∀ π, V univ univ ψ π ≠ 0 → Λ ⊆ π) :
    ‖pj (fun D => ¬ Λ ⊆ D) ψ‖ ^ 2 ≤ Λ.card * ((del (Fintype.card X) t + √(2 / (Fintype.card X - t))) * ‖ψ‖) ^ 2 := by
  refine (pj_le_sumS Λ (fun e D => e ∉ D) ψ fun D c => not_subset.1 c).trans ((sum_le_card_nsmul _ _ _ fun ⟨x, y⟩ a =>
    pow_le_pow_left₀ (norm_nonneg _) ?_ 2).trans_eq (nsmul_eq_mul _ _))
  have n1 : (2 * t + 2 : ℝ) ≤ Fintype.card X := by exact_mod_cast h
  have t0 : (0 : ℝ) < Fintype.card X - t := by linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
  have k := (Q_thin x (p := fun D => (x, y) ∈ D ∧ (rest x D).card < t + 1) (σ := 1 / (Fintype.card X - t)) (by positivity)
    (fun D c => mem_rows.2 ⟨y, c.1⟩) fun C m c => by
      by_cases l : C.card < t + 1
      · refine ⟨{y}, ?_, fun y' _ k => mem_singleton.2 (congrArg Prod.snd ((mem_insert.1 k.1).resolve_right
          fun e => c (mem_rows.2 ⟨y, e⟩))).symm⟩
        rw [card_singleton, Nat.cast_one, one_div_mul_eq_div, one_le_div t0, Nat.cast_sub (by omega)]
        exact sub_le_sub_left (Nat.cast_le.2 (by omega)) _
      · exact ⟨∅, by rw [card_empty, Nat.cast_zero]; positivity, fun y' _ k => absurd ((rest_ins x c y').2 ▸ k.2) l⟩).adj (Real.sqrt_nonneg _)
  rw [adj_mul, sym_adj (Qx_proj (x := x)).sym, sym_adj (pj_proj _).sym] at k
  have u := uni_bd (Uni.refl (Qx_proj (x := x)))
  have b := held_pair_bound h o n fun π z => e π z a
  have cm : Commute (pj fun D => (rest x D).card < t + 1) (1 - 2 * Qx x) := by
    rw [two_mul]; exact (Commute.one_right _).sub_right ((rest_pj x (·.card < t + 1)).add_right (rest_pj x (·.card < t + 1)))
  have fx := (LinearMap.congr_fun cm.eq ψ).trans (congrArg (1 - 2 * Qx x : H X →ₗ[ℂ] H X)
    ((pj_fix_iff (p := fun D => (rest x D).card < t + 1)).2 fun D z => (card_filter_le _ _).trans_lt (o D z).2))
  have kk : (1 - 2 * Qx x) ((1 - 2 * Qx x) ψ) = ψ := by
    rw [← Module.End.mul_apply, show (1 - 2 * Qx x) * (1 - 2 * Qx x) = 1 - 4 * Qx x + 4 * (Qx x * Qx x) by noncomm_ring,
      Qx_proj.idem, sub_add_cancel]; rfl
  have u1 := u ψ
  rw [Module.End.mul_apply] at fx
  generalize (1 - 2 * Qx x) ψ = z at *
  have k2 := k.two z
  rw [← pj_mul, Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply, fx, ← Module.End.mul_apply,
    show 2 * √(1 / ((Fintype.card X : ℝ) - t) / 2) = √(2 / (Fintype.card X - t)) by
      rw [show (2 : ℝ) / (Fintype.card X - t) = 2 ^ 2 * (1 / (Fintype.card X - t) / 2) by ring, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq two_pos.le]] at k2
  rw [show pj (fun D => (x, y) ∉ D) ψ = pj (fun D => (x, y) ∉ D) ((1 - 2 * Qx x) (pj (fun D => (x, y) ∉ D) z)
      - (2 * Qx x) (pj (fun D => (x, y) ∈ D) z)) by
    rw [← kk]; simp only [pj_not, LinearMap.sub_apply, Module.End.one_apply, map_sub, (pj_proj _).ap]; abel]
  refine ((pj_proj _).le' _).trans ((norm_sub_le _ _).trans ?_)
  linarith [u (pj (fun D => (x, y) ∉ D) z), mul_le_mul_of_nonneg_left u1 (Real.sqrt_nonneg (2 / (Fintype.card X - t)))]
set_option maxHeartbeats 800000 in
/-- A run is VΨ with Ψ harmonic; O' for O costs 2δ a call. -/
theorem Val.run (a : Val j Ψ f) (𝒮 : Run W X) (i : ℕ) (l : j + i ≤ t) : ∃ Φ, Val (j + i) Φ (fun σ => 𝒮.mat σ i *ᵥ f σ) ∧
    ‖amp (V univ univ) Φ‖ ≤ ‖amp (V univ univ) Ψ‖ ∧
    ‖Φ - prd (fun i => IdealPermModel.mx (𝒮.v i)) (𝒮.C j t) i Ψ‖ ≤ i * (2 * del (Fintype.card X) t) * ‖amp (V univ univ) Ψ‖ := by
  have m : ∀ i (Φ : Reg W (H X)), ‖amp (V univ univ) (IdealPermModel.mx (𝒮.v i) Φ)‖ ≤ ‖amp (V univ univ) Φ‖ := fun i Φ => by
    rw [← Module.End.mul_apply, (mx_comm _ _).eq]; simpa using mx_bd (𝒮.uv i) _
  induction i with
  | zero => exact ⟨_, a.mx _, m 0 Ψ, by simp [prd]⟩
  | succ i ih =>
    obtain ⟨Φ, b, c, d⟩ := ih (by omega)
    have d0 := del0 (Fintype.card X) t
    have k : ∀ w, ∃ χ, On univ univ (· < j + i + 1 + 1) χ ∧ Nul χ ∧ (∀ σ : Equiv.Perm X, V univ univ χ (gr σ)
        = (𝒮.ph i w (if 𝒮.inv i w then σ.symm (𝒮.ad i w) else σ (𝒮.ad i w)) : ℂ) * V univ univ (Φ w) (gr σ)) ∧
        ‖χ - 𝒮.C j t i Φ w‖ ≤ 2 * del (Fintype.card X) t * ‖V univ univ (Φ w)‖ := fun w => by
      have g : ∀ (σ : Equiv.Perm X) u, Oq (𝒮.ad i w) (fun y => 𝒮.ph i w y) u (gr σ) = 𝒮.ph i w (σ (𝒮.ad i w)) * u (gr σ) :=
        fun σ u => by rw [Oq, dg_ap, if_pos (full_gr σ).1, one_y (full_gr σ).1 ((mem_gr (e := (_, σ (𝒮.ad i w)))).2 rfl)]
      rw [Run.C, blk_ap, min_eq_left (by omega), Ob]
      by_cases c1 : ∀ y, 𝒮.ph i w y = 1
      · exact ⟨Φ w, (b.on w).mono (by omega), b.nul w, fun σ => by simp [c1], by simp [c1]; positivity⟩
      rw [if_neg c1]
      split_ifs
      · obtain ⟨χ, p1, p2, p3, p4⟩ := call1 (x := 𝒮.ad i w) h (𝒮.sg i w) (by omega) (b.on w).tr (b.nul w).tr
        rw [V_tr rfl] at p3 p4
        refine ⟨tr χ, p1.tr, p2.tr, fun σ => ?_, ?_⟩
        · rw [V_tr rfl, p3]
          exact ((congrArg _ (tp_gr σ)).trans (g _ _)).trans (congrArg (_ * V univ univ (Φ w) ·) (tp_gr σ.symm))
        · rw [Module.End.mul_apply, Module.End.mul_apply, ← map_sub]
          exact (tr_bd _).trans ((one_mul _).trans_le (p4.trans (mul_le_mul_of_nonneg_left (by simpa using tr_bd _) (by positivity))))
      · obtain ⟨χ, p1, p2, p3, p4⟩ := call1 (x := 𝒮.ad i w) h (𝒮.sg i w) (by omega) (b.on w) (b.nul w)
        exact ⟨χ, p1, p2, fun σ => by rw [p3, g], p4⟩
    choose χ k1 k2 k3 k4 using k
    have v : Val (j + (i + 1)) (WithLp.toLp 2 χ) _ := ⟨k1, k2, fun σ w => (k3 w σ).trans (by rw [b.rep, mul_left_comm])⟩
    refine ⟨_, by convert v.mx (𝒮.v (i + 1)) using 2; rw [Run.mat, ← mulVec_mulVec, ← mulVec_mulVec]; congr 1; ext w; rw [mulVec_diagonal],
      (m _ _).trans (le_trans (le_of_eq ?_) c), ?_⟩
    · rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), reg_norm, reg_norm]
      simp only [amp_ap, V_norm, k3, norm_mul, Complex.norm_real, Real.norm_eq_abs, 𝒮.sg, one_mul]
    have e : ‖WithLp.toLp 2 χ - 𝒮.C j t i Φ‖ ≤ 2 * del (Fintype.card X) t * ‖amp (V univ univ) Φ‖ := by
      rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (mul_nonneg two_pos.le d0) (norm_nonneg _)) two_ne_zero, reg_norm,
        mul_pow, reg_norm (amp _ Φ), mul_sum]
      refine sum_le_sum fun w _ => ?_
      rw [PiLp.sub_apply, amp_ap, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (k4 w) 2
    rw [prd, Module.End.mul_apply, Module.End.mul_apply, ← map_sub]
    refine (mx_bd (𝒮.uv _) _).trans ((one_mul _).trans_le ((norm_sub_le_norm_sub_add_norm_sub _ (𝒮.C j t i Φ) _).trans ?_))
    have g := 𝒮.C_bd j t i (Φ - prd (fun i => IdealPermModel.mx (𝒮.v i)) (𝒮.C j t) i Ψ)
    rw [(𝒮.C j t i).map_sub] at g
    push_cast; linarith [mul_le_mul_of_nonneg_left c (mul_nonneg two_pos.le d0)]
omit h
/-- ν. -/
def nu (n t : ℕ) : ℝ := 7 * √(t + 1) ^ 3 / √n
theorem err_le {n t : ℕ} (t1 : 1 ≤ t) (h : 4096 * t ≤ n) : t * (2 * del n t) + √t * (del n t + √(2 / (n - t))) ≤ 0.8 * nu n t ∧
    (t : ℝ) / (n - 2 * t) ≤ 1 / 4094 ∧ (t : ℝ) / (n - 2 * t) ≤ nu n t ^ 2 / 48 := by
  have a : (4096 * t : ℝ) ≤ n := by exact_mod_cast h
  have b : (1 : ℝ) ≤ t := by exact_mod_cast t1
  have n0 : (0 : ℝ) < n := by linarith
  have s2 := Real.sq_sqrt (show (0 : ℝ) ≤ t + 1 by linarith)
  have i2 := inv_sqrt_sq' n0.le
  have c : √((t + 1) / (n - 2 * t)) ≤ 1.0005 * √(t + 1) * (√n)⁻¹ := Real.sqrt_le_iff.2 ⟨by positivity, by
    rw [mul_pow, mul_pow, s2, i2, ← div_eq_mul_inv, div_le_div_iff₀ (by linarith) n0]; nlinarith⟩
  have d : √(2 / (n - t)) ≤ 1.415 * (√n)⁻¹ := Real.sqrt_le_iff.2 ⟨by positivity, by
    rw [mul_pow, i2, ← div_eq_mul_inv, div_le_div_iff₀ (by linarith) n0]; nlinarith⟩
  refine ⟨?_, by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith, ?_⟩
  · have e := mul_le_mul (Real.sqrt_le_sqrt (le_add_of_nonneg_right one_pos.le : (t : ℝ) ≤ t + 1))
      (add_le_add (mul_le_mul_of_nonneg_left c two_pos.le) d) (by positivity) (by positivity)
    have g := mul_le_mul_of_nonneg_left c (show (0 : ℝ) ≤ t by linarith)
    rw [nu, del, div_eq_mul_inv (7 * _)]
    have s0 := Real.sqrt_nonneg ((t : ℝ) + 1)
    have i0 : 0 ≤ (√n)⁻¹ := by positivity
    generalize √((t : ℝ) + 1) = s at *
    generalize (√n)⁻¹ = i at *
    have k : 0 ≤ s * i * (1.598 * s ^ 2 - 2.001 * s + 2.587) := mul_nonneg (by positivity) (by nlinarith [sq_nonneg (s - 1)])
    have : t * (1.0005 * s * i) = (s ^ 2 - 1) * (1.0005 * s * i) := by rw [s2]; ring
    linarith
  · rw [nu, div_pow, mul_pow, ← pow_mul, mul_comm 3 2, pow_mul, s2, Real.sq_sqrt n0.le, div_div,
      div_le_div_iff₀ (by linarith) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (show (t : ℝ) ≤ (t + 1) ^ 3 by nlinarith [sq_nonneg (t : ℝ)]) (show (0 : ℝ) ≤ n - 2 * t by linarith)]
variable {I Dg : Type} {S : Spg X I Dg} {p pc pc' : ℝ} (fl : S.Flat p pc) (c : pc' = pc ∨ pc' = 0 ∧ S.ℓ ≤ 1 ∧ pc ≤ p)
  (t1 : 1 ≤ t) (ht : 4096 * t ≤ Fintype.card X) (𝒮 : Run W X) (q : 𝒮.q ≤ t) {i : W → ℂ} (hi : ∑ w, ‖i w‖ ^ 2 = 1)
  {Λ : W → Rc X} (hΛ : ∀ w, (Λ w).card ≤ t) (hold : ∀ σ w, (𝒮.mat σ 𝒮.q *ᵥ i) w ≠ 0 → ∀ e ∈ Λ w, σ e.1 = e.2)
include fl c t1 ht q hi hΛ hold
theorem stage1 : ∃ Φ, Val 𝒮.q Φ (fun σ => 𝒮.mat σ 𝒮.q *ᵥ i) ∧ ‖amp (V univ univ) Φ‖ ≤ 1 ∧
    ‖amp (pj S.Bad) Φ‖ ≤ 0.999 * √(1.34 * (𝒮.q + 1) ^ 3 * (p + pc')) + 𝒮.q * (2 * del (Fintype.card X) t) ∧
    ‖blk (fun w => pj fun D => ¬ Λ w ⊆ D) Φ‖ ≤ √t * (del (Fintype.card X) t + √(2 / (Fintype.card X - t))) := by
  have h : 2 * t + 1 < Fintype.card X := by omega
  obtain ⟨Φ, a, b, d⟩ := (val0 i).run h 𝒮 𝒮.q (by omega)
  have n0 : ‖(st0 i : Reg W (H X))‖ = 1 := unit_of (by simp [reg_norm, st0, apply_ite (‖·‖ : ℂ → ℝ), hi])
  have n1 : ‖amp (V univ univ) (st0 i : Reg W (H X))‖ ≤ 1 := abs_le_of_sq_le_sq' (by
    simpa [n0] using ((val0 i).iso (X := X) (t := 0) (by omega) le_rfl).2) one_pos.le |>.2
  have d0 := del0 (Fintype.card X) t
  have P0 : 0 ≤ p + pc' := by have := fl.p0; have := fl.c0; rcases c with rfl | ⟨rfl, -⟩ <;> positivity
  rw [zero_add] at a
  have pB : Proj (amp (pj S.Bad) : Reg W (H X) →ₗ[ℂ] _) := blk_proj (X := fun _ => pj S.Bad) fun _ => pj_proj _
  refine ⟨Φ, a, b.trans n1, ?_, ?_⟩
  · have k := prd_cross (fun i => mx_bd (𝒮.uv i)) pB (fun i => mx_comm _ _) (𝒮.C_bd 0 t) (r := fun i => √(i + 1 : ℕ) * √(3.003 * (p + pc')))
      (fun _ => by positivity) (fun i => by
        rw [amp_not, Run.C]
        refine blk_bd_form (by positivity) fun w => ?_
        split_ifs with z
        · rw [mul_one, mul_sub, mul_one, (pj_proj _).idem, sub_self]; intro v; simp; positivity
        · refine (bad_call _ (fun y => (𝒮.sg i w y).le) ((𝒮.bal i w).resolve_left z) (by omega) fl c (by omega) _).mono ?_
          rw [← Real.sqrt_mul (Nat.cast_nonneg _), mul_left_comm]
          exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) (by positivity))) 𝒮.q (st0 i)
    rw [Module.End.mul_apply, Module.End.mul_apply, LinearMap.sub_apply, show amp (pj S.Bad) (st0 i : Reg W (H X)) = 0 by
      ext w D
      refine by_contra fun z => ?_
      obtain ⟨⟨l, l', ne, z1⟩, z2⟩ := pj_nz z
      obtain rfl := (ite_ne_right_iff.1 z2).1
      cases l <;> cases l' <;> simp [Spg.Path, Spg.Ch] at ne z1, sub_zero, n0, mul_one, ← sum_mul] at k
    have s := sqrt_sum (𝒮.q + 1)
    rw [sum_range_succ', Nat.cast_zero, Real.sqrt_zero, add_zero] at s
    refine (norm_le_norm_add_norm_sub' _ _).trans (add_le_add (k.trans ((mul_le_mul_of_nonneg_right s (Real.sqrt_nonneg _)).trans
      (abs_le_of_sq_le_sq' ?_ (by positivity)).2)) ((congrArg _ (map_sub _ _ _)).ge.trans ((pB.le' _).trans (d.trans
        (mul_le_of_le_one_right (by positivity) n1)))))
    rw [mul_pow, mul_pow, mul_pow, ← pow_mul, mul_comm 3 2, pow_mul, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]
    push_cast; nlinarith [mul_nonneg P0 (show (0 : ℝ) ≤ (𝒮.q + 1) ^ 3 by positivity)]
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  refine le_trans ?_ (mul_le_of_le_one_right (sq_nonneg _) ((a.iso h q).1.trans (pow_le_one₀ (norm_nonneg _) (b.trans n1))))
  rw [reg_norm, reg_norm, mul_sum, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  refine sum_le_sum fun w _ => (held h ((a.on w).mono (by omega)) (a.nul w) (Λ w) fun π z => ?_).trans
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hΛ w)) (sq_nonneg _)).trans_eq (by ring))
  obtain ⟨σ, rfl⟩ := V_supp z
  exact fun e he => mem_gr.2 (hold σ w (right_ne_zero_of_mul (a.rep σ w ▸ z)) e he)
/-- The collision bound, with p_c or with 0: if the registers hold true pairs Λ, this bounds the probability that Λ is Bad. -/
theorem perm_bad_bound : prob (fun σ => 𝒮.mat σ 𝒮.q *ᵥ i) (fun w => S.Bad (Λ w))
    ≤ (√(1.34 * (t + 1) ^ 3 * (p + pc')) + nu (Fintype.card X) t) ^ 2 := by
  obtain ⟨Φ, a, -, b, d⟩ := stage1 fl c t1 ht 𝒮 q hi hΛ hold
  obtain ⟨e1, e2, -⟩ := err_le t1 ht
  have q1 : (𝒮.q : ℝ) ≤ t := by exact_mod_cast q
  have P0 : 0 ≤ p + pc' := by have := fl.p0; have := fl.c0; rcases c with rfl | ⟨rfl, -⟩ <;> positivity
  have k : ‖Eng.Th (fun w => S.Bad (Λ w)) Φ‖ ≤ ‖amp (pj S.Bad) Φ‖ + ‖blk (fun w => pj fun D => ¬ Λ w ⊆ D) Φ‖ := by
    refine (abs_le_of_sq_le_sq' (le_trans ?_ (pow_add_pow_le (norm_nonneg _) (norm_nonneg _) two_ne_zero)) (by positivity)).2
    simp only [reg_norm (ι := W), ← sum_add_distrib, Eng.Th, blk_ap, amp_ap]
    refine sum_le_sum fun w _ => ?_
    split_ifs with z
    · rw [← pj_true (p := fun _ => True) fun _ => trivial]
      exact pj_le_or (fun D _ => (Classical.em _).imp_left fun s => z.mono s) _
    · simp; positivity
  have g : √(1.34 * (𝒮.q + 1) ^ 3 * (p + pc')) ≤ √(1.34 * (t + 1) ^ 3 * (p + pc')) := by gcongr
  have m := mul_le_mul_of_nonneg_right q1 (mul_nonneg two_pos.le (del0 (Fintype.card X) t))
  have ν0 : 0 ≤ nu (Fintype.card X) t := by unfold nu; positivity
  rw [a.prob]
  refine ((a.cut _).iso (by omega) q).2.trans ((mul_le_mul (add_le_add le_rfl e2) (pow_le_pow_left₀ (norm_nonneg _)
    (show _ ≤ 0.999 * (√(1.34 * (t + 1) ^ 3 * (p + pc')) + nu (Fintype.card X) t) by linarith) 2) (sq_nonneg _) (by norm_num)).trans ?_)
  rw [mul_pow, ← mul_assoc]
  exact mul_le_of_le_one_left (sq_nonneg _) (by norm_num)

end QueryEngine.IdealPermModel
