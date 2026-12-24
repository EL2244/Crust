import QuantumEngine.CutAndAmplify
/-! Entry: prepare, cut, amplify. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset QuantumRewinding
noncomputable section
namespace QueryEngine

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

theorem fn_comm {X D K : E →ₗ[ℂ] E} {g : ℝ → ℂ} (hX : X.IsSymmetric) (h : IsFn X g K) (c : D * X = X * D) :
    D * K = K * D :=
  ext_eig hX fun σ v hv => by
    have e : X (D v) = (σ : ℂ) • D v := by rw [← Module.End.mul_apply, ← c, Module.End.mul_apply, hv, map_smul]
    rw [Module.End.mul_apply, Module.End.mul_apply, h σ v hv, h σ _ e, map_smul]
theorem pin_adj (x : E) (y : F) : (pin : E →ₗ[ℂ] Pr E F)† (pr x y) = x :=
  ext_inner_left ℂ fun v => by
    rw [adjoint_inner_right, show (pin : E →ₗ[ℂ] Pr E F) v = pr v 0 from rfl, pr_inner]; simp

/-- Parameters of the entry: the cut between the energies e₁ and e₂ of H = νX, and the tries. -/
structure EP where
  (ν e1 e2 θ1 θ2 δ : ℝ)
  (N n m C : ℕ)
structure EP.Hyp (P : EP) : Prop where
  ν0 : 0 ≤ P.ν
  e0 : 0 < P.e1
  θ0 : 0 ≤ P.θ1
  θ12 : P.θ1 ≤ P.θ2
  θ2 : P.θ2 ≤ Real.pi / 2
  e1 : P.e1 ≤ P.ν * Real.sin P.θ1 ^ 2
  e2 : P.ν * Real.sin P.θ2 ^ 2 ≤ P.e2
  len : P.N < P.n
  two : 2 ≤ P.n
  err : 4 * (P.N + 1) * Real.exp (-(P.N * (P.θ2 - P.θ1))) ≤ P.δ
  δ1 : P.δ ≤ 1
  m0 : 0 < P.m

namespace EP
variable (P : EP) (ι : E →ₗ[ℂ] F) (Y : F →ₗ[ℂ] F) (ψ : E) (rest : G)
def est : E →ₗ[ℂ] Reg (Fin P.n) F := pe ι Y (chW ((P.θ2 - P.θ1) / 2) P.N) P.n
/-- The start state of a try: the prepared part ψ after phase estimation, with the flag copied to a bit,
and the rest of the prepared unit vector. -/
def start : Pr (Pr (Reg (Fin P.n) F) (Reg (Fin P.n) F)) G :=
  pr (pr (flag ((P.θ1 + P.θ2) / 2) P.n (P.est ι Y ψ)) ((1 - flag ((P.θ1 + P.θ2) / 2) P.n) (P.est ι Y ψ))) rest
/-- The good subspace: prepared, bit set, and clean after the estimation is undone. -/
def good : E →ₗ[ℂ] Pr (Pr (Reg (Fin P.n) F) (Reg (Fin P.n) F)) G := pin ∘ₗ pin ∘ₗ P.est ι Y
/-- The program Entry.  It has no input. -/
def entry : Prog ℂ E Unit := ampP (P.start ι Y ψ rest) (P.good ι Y) P.m P.C
theorem good_start : (P.good ι Y)† (P.start ι Y ψ rest) = cut ι Y P.θ1 P.θ2 P.N P.n ψ := by
  simp only [good, start, adjoint_comp, comp_apply, pin_adj]; rfl
variable {P ι Y ψ rest} (h : P.Hyp) (hι : ι† ∘ₗ ι = 1) (hY : Proj Y)
include h hι hY
theorem est_iso : (P.est ι Y)† ∘ₗ P.est ι Y = 1 :=
  pe_iso hι hY h.two (chW_sq (by linarith [h.θ12]) (by linarith [h.θ0, h.θ2, Real.pi_pos]) h.len)
theorem est_norm (x : E) : ‖P.est ι Y x‖ ^ 2 = ‖x‖ ^ 2 := by rw [← ev_gram', est_iso h hι hY, ev_one]
theorem good_piso : PIso (P.good (G := G) ι Y) := piso_of (Θ := 1) (gram_eq Proj.one fun x => by
  show ‖pr (pr (P.est ι Y x) 0) 0‖ ^ 2 = ‖x‖ ^ 2
  simp [pr_norm, est_norm h hι hY]) rfl
/-- Energy after the cut. -/
theorem cut_energy (x : E) : ev ((P.ν : ℂ) • (ι† ∘ₗ Y ∘ₗ ι)) (cut ι Y P.θ1 P.θ2 P.N P.n x)
    ≤ P.e2 * ‖cut ι Y P.θ1 P.θ2 P.N P.n x‖ ^ 2 + P.ν * P.δ ^ 2 * ‖x‖ ^ 2 := by
  obtain ⟨f, hf, b⟩ := cut_spec hι hY h.θ0 h.θ12 h.θ2 h.len h.two
  have hX := (X_pos (ι := ι) hY).sym
  rw [ev_smul, IsFn.ev hX (g := fun σ => σ) isFn_self, ← sum_co hX, ← sum_co hX, mul_sum, mul_sum, mul_sum,
    ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have m := el_mem (piso_of hι rfl) hY i
  obtain ⟨f0, -, -, f2⟩ := b _ m.1 m.2
  have c := co_nonneg hX x i
  have ν0 := h.ν0
  have e2 : 0 ≤ P.e2 := le_trans (by positivity) h.e2
  rw [hf.co hX, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← mul_assoc]
  rcases le_total (el hX i) (Real.sin P.θ2 ^ 2) with k | k
  · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left k ν0).trans h.e2)
      (by positivity)) (by positivity)
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    rw [mul_assoc P.ν (P.δ ^ 2)]
    exact mul_le_mul (mul_le_of_le_one_right ν0 m.2) (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ f0 ((f2 k).trans h.err) 2) c) (by positivity) ν0
/-- Weight after the cut (Markov on the part in Θ). -/
theorem cut_weight {Θ : E →ₗ[ℂ] E} (hΘ : Proj Θ) (c : Commute Θ (ι† ∘ₗ Y ∘ₗ ι)) (x : E) :
    (1 - P.δ) ^ 2 * (‖Θ x‖ ^ 2 - ev ((P.ν : ℂ) • (ι† ∘ₗ Y ∘ₗ ι)) (Θ x) / P.e1) ≤ ‖cut ι Y P.θ1 P.θ2 P.N P.n x‖ ^ 2 := by
  obtain ⟨f, hf, b⟩ := cut_spec hι hY h.θ0 h.θ12 h.θ2 h.len h.two
  have hX := (X_pos (ι := ι) hY).sym
  refine le_trans ?_ (hΘ.le _)
  rw [show Θ (cut ι Y P.θ1 P.θ2 P.N P.n x) = cut ι Y P.θ1 P.θ2 P.N P.n (Θ x) from LinearMap.congr_fun (fn_comm hX hf c) x,
    hf.norm hX, ev_smul, IsFn.ev hX (g := fun σ => σ) isFn_self, ← sum_co hX, mul_sum, sum_div, ← sum_sub_distrib, mul_sum]
  refine sum_le_sum fun i _ => ?_
  have m := el_mem (piso_of hι rfl) hY i
  obtain ⟨f0, -, f1, -⟩ := b _ m.1 m.2
  have c := co_nonneg hX (Θ x) i
  have ν0 := h.ν0
  have e0 := h.e0
  have m0 := m.1
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rcases le_total (el hX i) (Real.sin P.θ1 ^ 2) with k | k
  · exact (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.2 h.δ1) (by linarith [f1 k, h.err]) 2) c)
  · refine le_trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) ?_) (by positivity)
    rw [sub_nonpos, le_div_iff₀ e0, mul_comm, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h.e1.trans (mul_le_mul_of_nonneg_left k ν0)) c
variable (u : ‖ψ‖ ^ 2 + ‖rest‖ ^ 2 = 1)
include u
theorem start_unit : ‖P.start ι Y ψ rest‖ = 1 := by
  have : ‖P.start ι Y ψ rest‖ ^ 2 = 1 := by rw [start, pr_norm, pr_norm, (flag_proj _ _).pyth, est_norm h hι hY, u]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
theorem cut_le : ‖cut ι Y P.θ1 P.θ2 P.N P.n ψ‖ ^ 2 ≤ 1 :=
  P.good_start ι Y ψ rest ▸ good_le (start_unit h hι hY u) (good_piso h hι hY)
theorem entry_ex (f : E → ℝ) (hf : ∀ (a : ℂ) x, f (a • x) = ‖a‖ ^ 2 * f x) (c : ℂ) :
    (P.entry ι Y ψ rest).ex (fun _ x => f x) c
      = ‖c‖ ^ 2 * (gain P.m (‖cut ι Y P.θ1 P.θ2 P.N P.n ψ‖ ^ 2) P.C * f (cut ι Y P.θ1 P.θ2 P.N P.n ψ)) :=
  P.good_start ι Y ψ rest ▸ ampP_ex (start_unit h hι hY u) (good_piso h hι hY) h.m0 f hf P.C c
theorem entry_wt_eq (c : ℂ) : (P.entry ι Y ψ rest).wt c
    = ‖c‖ ^ 2 * (gain P.m (‖cut ι Y P.θ1 P.θ2 P.N P.n ψ‖ ^ 2) P.C * ‖cut ι Y P.θ1 P.θ2 P.N P.n ψ‖ ^ 2) :=
  entry_ex h hι hY u (fun x => ‖x‖ ^ 2) (fun a x => by rw [norm_smul, mul_pow]) c
theorem entry_wt (c : ℂ) : (P.entry ι Y ψ rest).wt c ≤ ‖c‖ ^ 2 := by
  rw [entry_wt_eq h hι hY u]
  exact mul_le_of_le_one_right (sq_nonneg _) (gain_one h.m0 (sq_nonneg _) (cut_le h hι hY u) _)
/-- Entry keeps every subspace that holds ψ and is invariant under the energy. -/
theorem entry_inv (𝒦 : Submodule ℂ E) (hK : ∀ v ∈ 𝒦, (ι† ∘ₗ Y ∘ₗ ι) v ∈ 𝒦) (hψ : ψ ∈ 𝒦) (k) (c : ℂ) :
    (P.entry ι Y ψ rest).K k c ∈ 𝒦 := by
  obtain ⟨a, e⟩ := ampP_out (start_unit h hι hY u) (good_piso h hι hY) P.m P.C k c
  obtain ⟨f, hf, -⟩ := cut_spec hι hY h.θ0 h.θ12 h.θ2 h.len h.two
  rw [good_start] at e
  exact e ▸ 𝒦.smul_mem a (hf.inv (X_pos hY).sym 𝒦 hK ψ hψ)
theorem entry_energy : (P.entry ι Y ψ rest).ex (fun _ x => ev ((P.ν : ℂ) • (ι† ∘ₗ Y ∘ₗ ι)) x) 1
    ≤ P.e2 * (P.entry ι Y ψ rest).wt 1 + 4 * P.C * P.m ^ 2 * P.ν * P.δ ^ 2 := by
  have ν0 := h.ν0
  rw [entry_wt_eq h hι hY u, entry_ex h hι hY u _ fun a x => by
    rw [ev, ev, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.re_ofReal_mul], norm_one, one_pow, one_mul, one_mul]
  by_cases z : cut ι Y P.θ1 P.θ2 P.N P.n ψ = 0
  · simp only [z, ev_zero', norm_zero, mul_zero, zero_pow two_ne_zero, zero_add]; positivity
  have a := mul_le_mul_of_nonneg_left (cut_energy h hι hY ψ) (gain_nonneg h.m0 (sq_nonneg _) (cut_le h hι hY u) P.C)
  have b := mul_le_mul (gain_le h.m0 (by positivity) (cut_le h hι hY u) P.C)
    (mul_le_of_le_one_right (show 0 ≤ P.ν * P.δ ^ 2 by positivity) (show ‖ψ‖ ^ 2 ≤ 1 by linarith [sq_nonneg ‖rest‖]))
    (by positivity) (by positivity)
  linarith
/-- If the weight of Θ exceeds its energy over e₁ by σ₀ and 2(1−δ)²σ₀m² ≥ 1, Entry succeeds with chance at least 1 − (3/4)^C. -/
theorem entry_heavy {Θ : E →ₗ[ℂ] E} (hΘ : Proj Θ) (c : Commute Θ (ι† ∘ₗ Y ∘ₗ ι)) {σ0 : ℝ}
    (hm : 1 ≤ 2 * ((1 - P.δ) ^ 2 * σ0) * P.m ^ 2)
    (heavy : ev ((P.ν : ℂ) • (ι† ∘ₗ Y ∘ₗ ι)) (Θ ψ) / P.e1 + σ0 ≤ ‖Θ ψ‖ ^ 2) :
    1 - (3 / 4) ^ P.C ≤ (P.entry ι Y ψ rest).wt 1 := by
  rw [entry_wt_eq h hι hY u, norm_one, one_pow, one_mul]
  refine gain_low (sq_nonneg _) (cut_le h hι hY u) (hm.trans ?_) _
  have := (mul_le_mul_of_nonneg_left (le_sub_iff_add_le'.2 heavy) (sq_nonneg (1 - P.δ))).trans (cut_weight h hι hY hΘ c ψ)
  gcongr
end EP

/-- The count over keys.  W k is the weight of Entry, En k its energy; a key is heavy if b ≥ Γ/e₁ + ω₀. -/
theorem keyed {Key : Type} [Fintype Key] (w p b Γ W En : Key → ℝ) (w0 : ∀ k, 0 ≤ w k) (w1 : ∑ k, w k = 1)
    {e1 e2 ω0 W0 x los Hash : ℝ} (e0 : 0 < e1) (ω : 0 ≤ ω0) (hW : 0 < W0) (c0 : 0 < 1 - e2 - los)
    (Γ0 : ∀ k, 0 ≤ Γ k) (p1 : ∀ k, p k ≤ 1) (pb : ∀ k, p k ≤ b k) (Wp : ∀ k, 0 ≤ W k)
    (heavy : ∀ k, Γ k / e1 + ω0 ≤ b k → W0 ≤ W k) (en : ∀ k, En k ≤ e2 * W k + x)
    (run : ∑ k, w k * W k ≤ ∑ k, w k * (En k + los * W k) + Hash) :
    ∑ k, w k * p k ≤ (∑ k, w k * Γ k) / e1 + ω0 + (Hash + x) / ((1 - e2 - los) * W0) := by
  have a : ∑ k, w k * p k ≤ ∑ k, w k * (Γ k / e1 + ω0 + W k / W0) := sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_left (by
      have := div_nonneg (Γ0 k) e0.le
      have := div_nonneg (Wp k) hW.le
      rcases le_total (Γ k / e1 + ω0) (b k) with h | h
      · have := (one_le_div hW).2 (heavy k h); linarith [p1 k]
      · linarith [pb k]) (w0 k)
  have c : ∑ k, w k * (En k + los * W k) ≤ ∑ k, ((e2 + los) * (w k * W k) + w k * x) := sum_le_sum fun k _ => by
    nlinarith [mul_le_mul_of_nonneg_left (en k) (w0 k)]
  simp only [mul_add, sum_add_distrib, ← mul_div_assoc, ← sum_div, ← sum_mul, w1, one_mul] at a
  rw [sum_add_distrib, ← mul_sum, ← sum_mul, w1, one_mul] at c
  refine a.trans (add_le_add le_rfl ?_)
  rw [← div_div]
  refine div_le_div_of_nonneg_right ?_ hW.le
  rw [le_div_iff₀ c0]; linarith

end QueryEngine
