import MoulinUnaided.Proof.Box.KeyPlan
open Moulin
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Polynomial
open Common (Pair)
variable {G : Setup} {F ι : Type} [CommRing F] {ρ : ℕ} {k k' : ι → F} {x x' : Party G → ι → F}

theorem OnCurve.congr (h : OnCurve ρ k x) (e : k' = k) (e' : ∀ j ∈ G.on ρ \ G.C, x' j = x j) : OnCurve ρ k' x' := fun p =>
  let ⟨f, a, b, c⟩ := h p; ⟨f, a, e ▸ b, fun j hj => by rw [e' j hj]; exact c j hj⟩
theorem OnCurve.add (h : OnCurve ρ k x) (h' : OnCurve ρ k' x') : OnCurve ρ (k + k') fun j => x j + x' j := fun p =>
  let ⟨f, a, b, c⟩ := h p; let ⟨f', a', b', c'⟩ := h' p
  ⟨f + f', (degree_add_le _ _).trans_lt (max_lt a a'), by rw [eval_add, b, b']; rfl,
    fun j hj => by rw [eval_add, c j hj, c' j hj]; rfl⟩
theorem OnCurve.sub (h : OnCurve ρ k x) (h' : OnCurve ρ k' x') : OnCurve ρ (k - k') fun j => x j - x' j := fun p =>
  let ⟨f, a, b, c⟩ := h p; let ⟨f', a', b', c'⟩ := h' p
  ⟨f - f', (degree_sub_le _ _).trans_lt (max_lt a a'), by rw [eval_sub, b, b']; rfl,
    fun j hj => by rw [eval_sub, c j hj, c' j hj]; rfl⟩
theorem onCurve_const (ok : G.Ok) (k : ι → F) : OnCurve ρ k fun _ : Party G => k := fun p =>
  ⟨C (k p), degree_C_le.trans_lt (by exact_mod_cast (by have := (ok.2 ρ).2.1; omega : 0 < G.t ρ)), eval_C, fun _ _ => eval_C⟩
theorem onCurve_curve [Inv F] (ok : G.Ok) (k : ι → F) (ψ : Fin 127 → ι → F) : OnCurve (G := G) ρ k (curve F ρ k ψ) := by
  intro p
  have hc := (ok.2 ρ).2.2.2.1
  have lag : (∏ c ∈ G.on ρ ∩ G.C, (1 - X * C (node F (some c))⁻¹ : F[X])).natDegree ≤ #(G.on ρ ∩ G.C) := by
    refine (natDegree_prod_le _ _).trans ((sum_le_card_nsmul _ _ 1 fun c _ => ?_).trans_eq (by simp))
    exact (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_mul_C_le _ _).trans natDegree_X_le))
  have low : (C (k p) + ∑ e : Fin 127 with e.val + 1 + #(G.on ρ ∩ G.C) < G.t ρ, C (ψ e p) * X ^ (e.val + 1) : F[X]).natDegree ≤
      G.t ρ - 1 - #(G.on ρ ∩ G.C) := by
    refine (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_sum_le_of_forall_le _ _ fun e he => ?_))
    have := (mem_filter.1 he).2
    exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have deg := natDegree_mul_le.trans_lt ((add_le_add lag low).trans_lt (by omega : _ < G.t ρ))
  refine ⟨_, degree_le_natDegree.trans_lt (Nat.cast_lt.2 deg), by simp [eval_prod, eval_finsetSum], fun j _ => ?_⟩
  simp only [curve, Box.lag, eval_mul, eval_prod, eval_add, eval_finsetSum, eval_sub, eval_one, eval_X, eval_C, eval_pow,
    Pi.smul_apply, Pi.add_apply, Finset.sum_apply, smul_eq_mul, mul_comm]
theorem onCurve_shift [Inv F] (ok : G.Ok) (k' : ι → F) (ψ : Fin 127 → ι → F) :
    OnCurve ρ k (fun j => x j + curve F ρ k' ψ j) ↔ OnCurve ρ (k - k') x :=
  ⟨fun h => (h.sub (onCurve_curve ok k' ψ)).congr rfl fun _ _ => (add_sub_cancel_right _ _).symm,
    fun h => (h.add (onCurve_curve ok k' ψ)).congr (sub_add_cancel _ _).symm fun _ _ => rfl⟩

theorem State.Fair.curve {s : State G} {N : Named G} {v : Points G} (f : s.Fair N v) (say : Says N.ρ N.g v N.y)
    (one : N.OneCurve (said N.g (v none))) :
    s.Hides ∨ OnCurve N.ρ (fun p => v none (.inl p)) fun j p => v (some j) (.inl p) := by
  obtain ⟨w, hw, e, e'⟩ := f
  by_cases c : OnCurve N.ρ (fun p => w none (.inl p)) fun j p => w (some j) (.inl p)
  · exact .inr (c.congr (by rw [e]) fun j hj => by rw [e' j hj])
  · refine .inl ⟨_, hw, c, fun l => ?_⟩
    obtain ⟨f, a, b, c⟩ := one l
    exact ⟨f, a, by rw [b, ← e], fun j hj => by rw [c j (mem_sdiff.1 hj).1, ← say j hj, ← e' j hj]⟩
theorem State.Hides.mono {s s' : State G} (h : s.Hides) (c : s.tosses ⊆ s'.tosses) : s'.Hides := let ⟨x, a, b⟩ := h; ⟨x, c a, b⟩
theorem whole_shift {row : Proof.Row} {s : Pair} {t : Told} {d : Auth Fp} (h : Valid row s t d) (tk : Fin 3 → Fp) :
    whole row s (tk + (d - t.d).tk) = whole row s tk + (d - t.d) := by
  funext p
  rcases p with ⟨b, a⟩ | a | ⟨b, a⟩
  · exact ((congrArg (plain row s b a + ·) (congrFun (congrFun h.1 b) a)).trans (add_zero _)).symm
  · rfl
  · refine Eq.trans ?_ (congrArg (tagged tk (plain row s) b a + ·) (congrFun (congrFun h.2 b) a)).symm
    show tagged _ _ b a = _
    simp only [tagged, map_add, add_mul, Pi.add_apply]
end MoulinUnaided.Box
