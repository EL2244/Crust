import LatticeFold.FoldModel
import QuantumRewinding.FillBoxes
import ProjectionInequalities
/-! Sequences of measurements. -/
open scoped InnerProductSpace
open Finset QuantumRewinding
noncomputable section
namespace LatticeFold
open Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {X : Type} [Fintype X]

theorem seq_succ {n : ℕ} (P : Fin (n + 1) → E →ₗ[ℂ] E) (x : E) : seq P x = seq (Fin.tail P) (P 0 x) := rfl
theorem seq_le : ∀ {n : ℕ} {P : Fin n → E →ₗ[ℂ] E}, (∀ j, Proj (P j)) → ∀ x, ‖seq P x‖ ≤ ‖x‖
  | 0, _, _, _ => le_rfl
  | _ + 1, _, h, x => (seq_le (fun j => h j.succ) _).trans ((h 0).le' x)
theorem seq_adj_le {n : ℕ} {P : Fin n → E →ₗ[ℂ] E} (h : ∀ j, Proj (P j)) (x : E) : ‖(seq P)† x‖ ≤ ‖x‖ := by
  have := adj_bound (T := seq P) zero_le_one (fun x => by
    rw [one_mul]; exact pow_le_pow_left₀ (norm_nonneg _) (seq_le h x) 2) x
  rw [one_mul] at this
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this
theorem seq_comm {D : E →ₗ[ℂ] E} : ∀ {n : ℕ} {P : Fin n → E →ₗ[ℂ] E}, (∀ j, D * P j = P j * D) → D * seq P = seq P * D
  | 0, _, _ => Commute.one_right D
  | _ + 1, _, h => Commute.mul_right (seq_comm fun j => h j.succ) (h 0)
theorem seq_foldl : ∀ {n : ℕ} (P : Fin n → E →ₗ[ℂ] E) (x : E), seq P x = (List.ofFn P).foldl (fun x P => P x) x
  | 0, _, _ => rfl
  | _ + 1, P, x => by rw [List.ofFn_succ, List.foldl_cons]; exact seq_foldl (Fin.tail P) (P 0 x)
theorem seq_union {n : ℕ} {P : Fin n → E →ₗ[ℂ] E} (h : ∀ j, Proj (P j)) (x : E) :
    ‖x‖ ^ 2 - ‖seq P x‖ ^ 2 ≤ 4 * ∑ j, ‖x - P j x‖ ^ 2 := by
  have := ProjectionBounds.union_bound_complex (List.ofFn P) (fun Q k => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 k; exact ⟨(h j).sym, (h j).ap⟩) x
  rwa [← seq_foldl, List.map_ofFn, List.sum_ofFn] at this
theorem seq_back {n : ℕ} {P : Fin n → E →ₗ[ℂ] E} (h : ∀ j, Proj (P j)) {F : E →ₗ[ℂ] E} (hF : Proj F) (x : E) :
    ‖F x - (F * (seq P)† * seq P * F) x‖ ^ 2 ≤ ‖F x‖ ^ 2 - ‖seq P (F x)‖ ^ 2 ∧
      ‖F x‖ ^ 2 - ‖(F * (seq P)† * seq P * F) x‖ ^ 2 ≤ 2 * (‖F x‖ ^ 2 - ‖seq P (F x)‖ ^ 2) :=
  ProjectionBounds.palindrome_complex (seq P) (seq P)† F (fun x y => LinearMap.adjoint_inner_right _ x y) (seq_le h)
    ⟨hF.sym, hF.ap⟩ (F x) (hF.ap x)
theorem ev_rej (C : E →ₗ[ℂ] E) (x : E) : ev (1 - C† * C) x = ‖x‖ ^ 2 - ‖C x‖ ^ 2 := by
  rw [ev_sub, ev_one]; exact congrArg _ (ev_gram' C x)
theorem rej_pos {C : E →ₗ[ℂ] E} (h : ∀ x, ‖C x‖ ≤ ‖x‖) : Pos (1 - C† * C) :=
  ⟨sym_one.sub (sym_of_adj (by rw [adj_mul, LinearMap.adjoint_adjoint])), fun x => by
    rw [ev_rej]; exact sub_nonneg.2 (pow_le_pow_left₀ (norm_nonneg _) (h x) 2)⟩
theorem rej_le (C : E →ₗ[ℂ] E) : 1 - C† * C ≼ 1 := fun x => by rw [ev_rej, ev_one]; exact sub_le_self _ (sq_nonneg _)

theorem ev_vadd {T : E →ₗ[ℂ] E} (h : Pos T) (x y : E) : ev T (x + y) = ev T x + 2 * (⟪x, T y⟫_ℂ).re + ev T y := by
  simp only [ev, map_add, inner_add_left, inner_add_right, Complex.add_re, ← h.sym y x, re_symm (T y) x]; ring
theorem ev_tri {T : E →ₗ[ℂ] E} (h : Pos T) (x y : E) : ev T (x + y) ≤ (√(ev T x) + √(ev T y)) ^ 2 := by
  have d := discrim_le_zero (a := ev T x) (b := 2 * (⟪x, T y⟫_ℂ).re) (c := ev T y) fun t => by
    have := h.nonneg ((t : ℂ) • x + y)
    rw [ev_vadd h, ev_vsmul, re_smul_left] at this; linarith
  have : (⟪x, T y⟫_ℂ).re ≤ √(ev T x) * √(ev T y) := by
    rw [← Real.sqrt_mul (h.nonneg x)]; exact Real.le_sqrt_of_sq_le (by rw [discrim] at d; linarith)
  rw [ev_vadd h, add_sq, Real.sq_sqrt (h.nonneg x), Real.sq_sqrt (h.nonneg y)]; linarith
theorem sqrt_add_sq {a b c : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (c0 : 0 < c) : (√a + √b) ^ 2 ≤ (1 + c) * a + (1 + 1 / c) * b := by
  have : 0 ≤ (c * √a - √b) ^ 2 / c := by positivity
  have e : (c * √a - √b) ^ 2 / c = c * √a ^ 2 - 2 * (√a * √b) + 1 / c * √b ^ 2 := by field_simp; ring
  rw [Real.sq_sqrt a0, Real.sq_sqrt b0] at e
  rw [add_sq, Real.sq_sqrt a0, Real.sq_sqrt b0]; linarith
theorem ev_split {ι : Type} [Fintype ι] {D : ι → E →ₗ[ℂ] E} {T : E →ₗ[ℂ] E} (h : ∀ i, Proj (D i)) (s : ∑ i, D i = 1)
    (c : ∀ i, D i * T = T * D i) (x : E) : ev T x = ∑ i, ev T (D i x) := by
  simp only [fun i => ev_comm (h i) (c i), ← ev_sum, ← sum_mul, s, one_mul]

theorem finder_succ {n : ℕ} (P : Fin (n + 1) → E →ₗ[ℂ] E) (C : Fin (n + 1) → X → E →ₗ[ℂ] E) (f : X → E → ℝ) (x : E) :
    (finder P C).ex f x = ∑ m, f m (C 0 m x) + (finder (Fin.tail P) (Fin.tail C)).ex f (P 0 x) := by
  simp [finder]
theorem finder_pr (G : X → Prop) : ∀ {n : ℕ} (P : Fin n → E →ₗ[ℂ] E) (C : Fin n → X → E →ₗ[ℂ] E),
    (∀ j m, ¬ G m → C j m = 0) → ∀ x, (finder P C).pr G x = (finder P C).wt x
  | 0, _, _, _, _ => by simp [finder, Prog.pr, Prog.wt]
  | _ + 1, P, C, h, x => by
    have := finder_pr G (Fin.tail P) (Fin.tail C) (fun j => h j.succ) (P 0 x)
    simp only [Prog.pr, Prog.wt, finder_succ] at this ⊢
    rw [this]; congr 1; refine sum_congr rfl fun m _ => ?_
    split_ifs with g
    · rfl
    · simp [h 0 m g]
/-- The weight lost along P exceeds the weight lost along the larger projectors R by little more than the finder's. -/
theorem finder_bound : ∀ {n : ℕ} (R P : Fin n → E →ₗ[ℂ] E) (C : Fin n → X → E →ₗ[ℂ] E), (∀ j, Proj (R j)) → (∀ j, Proj (P j)) →
    (∀ j m, Proj (C j m)) → (∀ j, Proj (∑ m, C j m)) → (∀ j, R j = P j + ∑ m, C j m) → ∀ x,
    ‖x‖ ^ 2 - ‖seq P x‖ ^ 2 - (finder P C).wt x
      ≤ (√(ev (1 - (seq R)† * seq R) x) + √((n - 1 : ℕ) * (finder P C).wt x)) ^ 2
  | 0, _, _, _, _, _, _, _, _, x => by simp [finder, Prog.wt, seq]
  | n + 1, R, P, C, hR, hP, hC, hQ, e, x => by
    have ih := finder_bound (Fin.tail R) (Fin.tail P) (Fin.tail C) (fun j => hR j.succ) (fun j => hP j.succ)
      (fun j => hC j.succ) (fun j => hQ j.succ) (fun j => e j.succ) (P 0 x)
    have q : ∑ m, ‖C 0 m x‖ ^ 2 = ‖(∑ m, C 0 m) x‖ ^ 2 := by
      rw [← (hQ 0).ev_eq, ev_sum]; exact sum_congr rfl fun m _ => ((hC 0 m).ev_eq x).symm
    have py : ‖R 0 x‖ ^ 2 = ‖P 0 x‖ ^ 2 + ‖(∑ m, C 0 m) x‖ ^ 2 := by
      rw [← (hR 0).ev_eq, ← (hP 0).ev_eq, ← (hQ 0).ev_eq, e 0, ev_add]
    have tp := rej_pos (seq_le (P := Fin.tail R) fun j => hR j.succ)
    have tri := ev_tri tp (R 0 x) (-(∑ m, C 0 m) x)
    rw [show R 0 x + -(∑ m, C 0 m) x = P 0 x by rw [e 0, LinearMap.add_apply, add_neg_cancel_right]] at tri
    have w0 : 0 ≤ (finder (Fin.tail P) (Fin.tail C)).wt (P 0 x) := Prog.ex_nonneg _ _ fun _ _ => sq_nonneg _
    have r0 := (hR 0).le x
    have ev1 : ev (1 - (seq R)† * seq R) x = ‖x‖ ^ 2 - ‖R 0 x‖ ^ 2 + ev (1 - (seq (Fin.tail R))† * seq (Fin.tail R)) (R 0 x) := by
      rw [ev_rej, ev_rej, seq_succ]; ring
    have t : √(ev (1 - (seq (Fin.tail R))† * seq (Fin.tail R)) (-(∑ m, C 0 m) x)) + √((n - 1 : ℕ) * (finder (Fin.tail P) (Fin.tail C)).wt (P 0 x))
        ≤ √(n * (‖(∑ m, C 0 m) x‖ ^ 2 + (finder (Fin.tail P) (Fin.tail C)).wt (P 0 x))) := by
      rcases n with _ | n
      · simp [ev_rej, seq]
      · refine Real.le_sqrt_of_sq_le ?_
        have a : √(ev (1 - (seq (Fin.tail R))† * seq (Fin.tail R)) (-(∑ m, C 0 m) x)) ≤ ‖(∑ m, C 0 m) x‖ :=
          Real.sqrt_le_iff.2 ⟨norm_nonneg _, (rej_le _ _).trans_eq (by rw [ev_one, norm_neg])⟩
        refine (pow_le_pow_left₀ (by positivity) (add_le_add a le_rfl) 2).trans ?_
        rw [Nat.add_sub_cancel, Real.sqrt_mul (Nat.cast_nonneg n)]
        have s1 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
        have s2 := Real.sq_sqrt w0
        generalize (finder (Fin.tail P) (Fin.tail C)).wt (P 0 x) = w at *
        generalize ‖(∑ m, C 0 m) x‖ = y
        push_cast
        nth_rw 2 [← s1, ← s2]
        nlinarith [sq_nonneg (√n * y - √w)]
    rw [Prog.wt, finder_succ, ← Prog.wt, q, seq_succ, Nat.add_sub_cancel, ev1]
    have b0 := tp.nonneg (R 0 x)
    have u := Real.sqrt_le_iff.2 ⟨by positivity, tri⟩
    generalize ev (1 - (seq (Fin.tail R))† * seq (Fin.tail R)) (R 0 x) = β at *
    have v := ih.trans (pow_le_pow_left₀ (by positivity) ((add_le_add u le_rfl).trans
      ((add_assoc _ _ _).trans_le (add_le_add le_rfl t))) 2)
    have m := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (show β ≤ ‖x‖ ^ 2 - ‖R 0 x‖ ^ 2 + β by linarith))
      (Real.sqrt_nonneg (n * (‖(∑ m, C 0 m) x‖ ^ 2 + (finder (Fin.tail P) (Fin.tail C)).wt (P 0 x))))
    rw [add_sq, Real.sq_sqrt b0] at v
    rw [add_sq, Real.sq_sqrt (show 0 ≤ ‖x‖ ^ 2 - ‖R 0 x‖ ^ 2 + β by linarith)]
    linarith

theorem sum_classes {B L L' : Type} [Fintype L] [Fintype L'] {g : B → Prop} {f : B → L} {f' : B → L'} {t : L → ℝ} {t' : L' → ℝ}
    (z : ∀ l, t l ≠ 0 → ∃ b, g b ∧ f b = l) (z' : ∀ l, t' l ≠ 0 → ∃ b, g b ∧ f' b = l)
    (h : ∀ b b', g b → g b' → (f b = f b' ↔ f' b = f' b')) (e : ∀ b, g b → t (f b) = t' (f' b)) : ∑ l, t l = ∑ l, t' l := by
  refine sum_bij_ne_zero (fun l _ k => f' (z l k).choose) (fun _ _ _ => mem_univ _) (fun l _ k l' _ k' q => ?_)
    (fun l _ k => ?_) fun l _ k => ?_
  · exact (z l k).choose_spec.2.symm.trans
      (((h _ _ (z l k).choose_spec.1 (z l' k').choose_spec.1).2 q).trans (z l' k').choose_spec.2)
  · obtain ⟨b, gb, rfl⟩ := z' l k
    have k' : t (f b) ≠ 0 := by rwa [e b gb]
    exact ⟨f b, mem_univ _, k', (h _ _ (z _ k').choose_spec.1 gb).1 (z _ k').choose_spec.2⟩
  · rw [← e _ (z l k).choose_spec.1, (z l k).choose_spec.2]
end LatticeFold
