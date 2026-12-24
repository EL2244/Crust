import LatticeFold.FoldModel
/-! Sequences of measurements and the adversary of the view game, in any space. -/
open scoped InnerProductSpace
open Finset QuantumRewinding
noncomputable section
namespace LatticeFold.Late
open Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {X Lb O : Type}

theorem sum_cons [Fintype O] {n : ℕ} (F : (Fin (n + 1) → O) → ℝ) : ∑ W, F W = ∑ o, ∑ W : Fin n → O, F (Fin.cons o W) := by
  rw [← Equiv.sum_comp (Fin.consEquiv fun _ => O), Fintype.sum_prod_type]; rfl
theorem seq_cons {n : ℕ} (V : Fin (n + 1) → O → E →ₗ[ℂ] E) (o : O) (W : Fin n → O) (x : E) :
    seq (fun j => V j (Fin.cons (α := fun _ => O) o W j)) x = seq (fun j => V j.succ (W j)) (V 0 o x) := rfl
theorem seq_commute {D : E →ₗ[ℂ] E} : ∀ {n : ℕ} {f : Fin n → E →ₗ[ℂ] E}, (∀ j, D * f j = f j * D) → D * seq f = seq f * D
  | 0, _, _ => by simp [seq]
  | _ + 1, f, h => by
    rw [seq, ← mul_assoc, seq_commute (f := Fin.tail f) fun j => h j.succ, mul_assoc, h 0, mul_assoc]
theorem seq_kill {D : E →ₗ[ℂ] E} : ∀ {n : ℕ} {f : Fin n → E →ₗ[ℂ] E}, (∀ j, D * f j = f j * D) → ∀ i, f i * D = 0 → seq f * D = 0
  | 0, _, _, i, _ => i.elim0
  | _ + 1, f, h, i, k => by
    rw [seq, mul_assoc]
    refine Fin.cases (motive := fun i => f i * D = 0 → _) (fun k => by rw [k, mul_zero]) (fun i k => ?_) i k
    rw [← h 0, ← mul_assoc, seq_kill (f := Fin.tail f) (fun j => h j.succ) i k, zero_mul]
theorem seq_sq_le : ∀ {n : ℕ} {f : Fin n → E →ₗ[ℂ] E}, (∀ j, Proj (f j)) → ∀ x, ‖seq f x‖ ^ 2 ≤ ‖x‖ ^ 2
  | 0, _, _, _ => le_rfl
  | _ + 1, f, h, x => (seq_sq_le (f := Fin.tail f) (fun j => h j.succ) _).trans ((h 0).le x)
theorem seq_fam [Fintype O] : ∀ {n : ℕ} {V : Fin n → O → E →ₗ[ℂ] E}, (∀ j, Orth (V j)) →
    ∀ x, ∑ W : Fin n → O, ‖seq (fun j => V j (W j)) x‖ ^ 2 ≤ ‖x‖ ^ 2
  | 0, _, _, x => by simp [seq]
  | _ + 1, V, h, x => by
    rw [sum_cons]
    exact (sum_le_sum fun o _ => seq_fam (V := fun j => V j.succ) (fun j => h j.succ) (V 0 o x)).trans ((h 0).sum_le _ x)
theorem seq_blk {ι : Type} [Fintype ι] : ∀ {n : ℕ} (f : Fin n → ι → E →ₗ[ℂ] E),
    seq (fun j => blk (f j)) = blk fun a => seq fun j => f j a
  | 0, _ => rfl
  | _ + 1, f => by rw [seq, show Fin.tail (fun j => blk (f j)) = fun j => blk (Fin.tail f j) from rfl, seq_blk, blk_mul]; rfl

theorem viewer_val [Fintype X] [Fintype O] {T₀ T₁ : E →ₗ[ℂ] E} {t : ℝ} (hT : ∀ x, ev T₀ x = t * ‖x‖ ^ 2) (V : Lb → X → Prop)
    (g : X → O) (I : E → Prop) : ∀ {n : ℕ} (P : Fin n → E →ₗ[ℂ] E) (u : Fin n → Lb) (B : Fin n → X → E →ₗ[ℂ] E)
    (Q : Fin n → O → E →ₗ[ℂ] E), (∀ j o x, I x → proj (B j) (fun m => V (u j) m ∧ g m = o) (P j x) = Q j o x) →
    (∀ j o x, I x → I (Q j o x)) → (∀ j x, ‖(1 - P j) x‖ ^ 2 = ‖x‖ ^ 2 - ∑ o, ‖Q j o x‖ ^ 2) → ∀ x, I x →
    (viewer T₀ T₁ P u B).val V (fun _ => g) x = t * (‖x‖ ^ 2 - ∑ W : Fin n → O, ‖seq (fun j => Q j (W j)) x‖ ^ 2)
      + ∑ W : Fin n → O, ev T₁ (seq (fun j => Q j (W j)) x)
  | 0, _, _, _, _, _, _, _, x, _ => by simp [viewer, Adv.val, seq]
  | _ + 1, P, u, B, Q, h1, h2, h3, x, hx => by
    have ih := viewer_val hT V g I (Fin.tail P) (Fin.tail u) (Fin.tail B) (fun j => Q j.succ) (T₁ := T₁)
      (fun j => h1 j.succ) (fun j => h2 j.succ) fun j => h3 j.succ
    simp only [viewer, Adv.val, Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, hT, h3, h1 0 _ x hx]
    rw [sum_congr rfl fun o _ => ih _ (h2 0 o x hx), sum_cons, sum_cons]
    simp only [seq_cons, sum_add_distrib, ← mul_sum, sum_sub_distrib]; ring
theorem viewer_fair {T₀ T₁ : E →ₗ[ℂ] E} (h0 : Pos T₀ ∧ T₀ ≼ 1) (h1 : Pos T₁ ∧ T₁ ≼ 1) : ∀ {n : ℕ} (P : Fin n → E →ₗ[ℂ] E)
    (u : Fin n → Lb) (B : Fin n → X → E →ₗ[ℂ] E), (∀ j, Proj (P j)) → (∀ j, Orth (B j)) → (viewer T₀ T₁ P u B).Ok
  | 0, _, _, _, _, _ => h1
  | _ + 1, P, u, B, p, b => by
    refine ⟨fun v => ?_, fun c => ⟨b 0, ?_⟩⟩
    · simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false]; exact ((p 0).pyth v).le
    · cases c
      · exact h0
      · exact viewer_fair h0 h1 _ _ _ (fun j => p j.succ) fun j => b j.succ
/-- A complete measurement that commutes with T does not change its weight. -/
theorem ev_parts {ι : Type} [Fintype ι] {D : ι → E →ₗ[ℂ] E} (p : ∀ c, Proj (D c)) (one : ∑ c, D c = 1) {T : E →ₗ[ℂ] E}
    (c : ∀ c, D c * T = T * D c) (x : E) : ∑ c, ev T (D c x) = ev T x := by
  rw [sum_congr rfl fun i _ => ev_comm (p i) (c i) x, ← ev_sum, ← sum_mul, one, one_mul]
theorem orth_mix {ι : Type} [Fintype ι] {D : ι → E →ₗ[ℂ] E} (h : Orth D) (x : ι → E) :
    ‖∑ a, D a (x a)‖ ^ 2 = ∑ a, ‖D a (x a)‖ ^ 2 := h.norm_mix x
theorem effect_one : Pos (1 : E →ₗ[ℂ] E) ∧ (1 : E →ₗ[ℂ] E) ≼ 1 := ⟨Proj.one.pos, fun _ => le_rfl⟩
theorem effect_zero : Pos (0 : E →ₗ[ℂ] E) ∧ (0 : E →ₗ[ℂ] E) ≼ 1 := ⟨Pos.zero, fun x => by simp⟩
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
theorem effect_stop {J : E →ₗ[ℂ] F} (h : ∀ x, ‖J x‖ ^ 2 ≤ ‖x‖ ^ 2) : Pos (1 - J† ∘ₗ J) ∧ (1 - J† ∘ₗ J) ≼ 1 :=
  ⟨⟨sym_one.sub fun x y => by
      simp only [LinearMap.comp_apply, LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_right], fun x => by rw [ev_sub, ev_one, ev_gram']; exact sub_nonneg.2 (h x)⟩,
    fun x => by rw [ev_sub, ev_gram']; exact sub_le_self _ (sq_nonneg _)⟩
theorem effect_after {J : E →ₗ[ℂ] F} (h : ∀ x, ‖J x‖ ^ 2 ≤ ‖x‖ ^ 2) {T : F →ₗ[ℂ] F} (p : Pos T) (l : T ≼ 1) :
    Pos (J† ∘ₗ T ∘ₗ J) ∧ (J† ∘ₗ T ∘ₗ J) ≼ 1 :=
  ⟨p.conj J, fun x => by rw [ev_conj, ev_one]; exact ((l _).trans_eq (ev_one _)).trans (h x)⟩
theorem effect_blk {ι : Type} [Fintype ι] {T : E →ₗ[ℂ] E} (p : Pos T) (l : T ≼ 1) :
    Pos (blk fun _ : ι => T) ∧ (blk fun _ : ι => T) ≼ 1 :=
  ⟨⟨blk_sym fun _ => p.sym, fun x => by rw [ev_blk]; exact sum_nonneg fun _ _ => p.nonneg _⟩, fun x => by
    rw [ev_blk, ev_one, reg_norm]; exact sum_le_sum fun n _ => (l _).trans_eq (ev_one _)⟩
theorem effect_avg {n : ℕ} {T : Fin n → E →ₗ[ℂ] E} (p : ∀ j, Pos (T j)) (l : ∀ j, T j ≼ 1) :
    Pos ((((n : ℝ)⁻¹ : ℝ) : ℂ) • ∑ j, T j) ∧ ((((n : ℝ)⁻¹ : ℝ) : ℂ) • ∑ j, T j) ≼ 1 := by
  refine ⟨(Pos.sum univ fun j _ => p j).smul (by positivity), fun x => ?_⟩
  rw [ev_smul, ev_sum, ev_one]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => (l j x).trans_eq (ev_one x)) (by positivity)).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  exact mul_le_of_le_one_left (sq_nonneg _) inv_mul_le_one
theorem orth_frame {ι κ : Type} [Fintype ι] {U : ι → E →ₗ[ℂ] E} (u : ∀ a, Uni (U a)) {D : ι → κ → E →ₗ[ℂ] E}
    (h : ∀ a, Orth (D a)) : Orth fun o => blk fun a => (U a)† * D a o * U a := by
  refine ⟨fun o => blk_proj fun a => ?_, fun o o' ne => ?_⟩
  · simpa only [fr, LinearMap.adjoint_adjoint] using fr_proj (u a).adj ((h a).proj o)
  · rw [blk_mul, ← blk_zero]; congr 1; funext a
    have := fr_mul (u a).adj (D a o) (D a o')
    rw [(h a).orth _ _ ne] at this
    simpa only [fr, LinearMap.adjoint_adjoint, mul_zero, zero_mul] using this
end LatticeFold.Late
