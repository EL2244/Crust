import LatticeFold.ViewGame
/-! Facts on the game for any check and any measurements. -/
open scoped InnerProductSpace
open Finset QuantumRewinding
noncomputable section
namespace LatticeFold
open Classical

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {X Lb O O' : Type}
  [Fintype X] [Fintype O] [Fintype O'] {V : Lb → X → Prop}

theorem proj_norm {B : X → E →ₗ[ℂ] E} (o : Orth B) (Z : X → Prop) (w : E) :
    ‖proj B Z w‖ ^ 2 = ∑ x, if Z x then ‖B x w‖ ^ 2 else 0 := by
  rw [proj, o.norm_sum, sum_filter]
theorem proj_congr (B : X → E →ₗ[ℂ] E) {Z Y : X → Prop} (e : ∀ x, Z x ↔ Y x) : proj B Z = proj B Y := by
  rw [show Z = Y from funext fun x => propext (e x)]
theorem proj_proj {B : X → E →ₗ[ℂ] E} (o : Orth B) (Z Y : X → Prop) (w : E) :
    proj B Z (proj B Y w) = proj B (fun x => Z x ∧ Y x) w := by
  rw [← Module.End.mul_apply, proj, proj, o.mul_sum, proj]
  congr 2; ext x; simp
theorem sum_fibres {B : X → E →ₗ[ℂ] E} (o : Orth B) (Z : X → Prop) (g : X → O) (w : E) :
    ∑ a, ‖proj B (fun x => Z x ∧ g x = a) w‖ ^ 2 = ‖proj B Z w‖ ^ 2 := by
  simp only [proj_norm o]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : Z x <;> simp [h]
theorem proj_le {B : X → E →ₗ[ℂ] E} (o : Orth B) (Z : X → Prop) (w : E) : ‖proj B Z w‖ ^ 2 ≤ ‖w‖ ^ 2 :=
  (o.sum _).le w

theorem kernel (B : X → E →ₗ[ℂ] E) (T : E →ₗ[ℂ] E) (Z : X → Prop) (g : X → O) (w : E) :
    ∑ a, ev T (proj B (fun x => Z x ∧ g x = a) w)
      = ∑ x, ∑ y, (if Z x ∧ Z y then (⟪B x w, T (B y w)⟫_ℂ).re else 0) * if g x = g y then 1 else 0 := by
  simp only [ev, proj, LinearMap.sum_apply, map_sum, sum_inner, inner_sum, Complex.re_sum, sum_filter]
  rw [sum_comm, sum_comm (f := fun x y => _ * _)]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_eq_single (g y) (fun a _ ne => by simp [ne.symm]) (by simp)]
  by_cases h : Z y
  · simp only [h, true_and, and_true, if_true, Complex.re_sum]
    refine sum_congr rfl fun x _ => ?_
    by_cases k : Z x <;> by_cases l : g x = g y <;> simp [k, l]
  · simp [h]

theorem Adv.quad (g : ℕ → X → O) {k : ℕ} (a : Adv E X Lb k) : ∃ T : E →ₗ[ℂ] E, ∀ v, a.val V g v = ev T v := by
  induction a with
  | done T => exact ⟨T, fun _ => rfl⟩
  | @move k H fin K U B nx ih =>
    choose T hT using ih
    refine ⟨∑ h, (K h)† ∘ₗ (match U h with
      | none => T h
      | some u => ∑ o, (proj (B h) fun x => V u x ∧ g k x = o)† ∘ₗ T h ∘ₗ proj (B h) fun x => V u x ∧ g k x = o) ∘ₗ K h,
      fun v => ?_⟩
    rw [Adv.val, ev_sum]
    refine sum_congr rfl fun h _ => ?_
    rw [ev_conj]
    cases U h with
    | none => exact hT h _
    | some u => simp only [ev_sum, ev_conj, hT]

theorem Adv.bounds (g : ℕ → X → O) {k : ℕ} (a : Adv E X Lb k) (ok : a.Ok) (v : E) :
    0 ≤ a.val V g v ∧ a.val V g v ≤ ‖v‖ ^ 2 := by
  induction a generalizing v with
  | done T => exact ⟨ok.1.nonneg v, (ok.2 v).trans_eq (ev_one v)⟩
  | @move k H fin K U B nx ih =>
    rw [Adv.val]
    refine ⟨sum_nonneg fun h _ => ?_, le_trans (sum_le_sum fun h _ => ?_) (ok.1 v)⟩
    · cases U h with
      | none => exact (ih h (ok.2 h).2 _).1
      | some u => exact sum_nonneg fun o _ => (ih h (ok.2 h).2 _).1
    · cases U h with
      | none => exact (ih h (ok.2 h).2 _).2
      | some u =>
        exact (sum_le_sum fun o _ => (ih h (ok.2 h).2 _).2).trans
          ((sum_fibres (ok.2 h).1 _ _ _).trans_le (proj_le (ok.2 h).1 _ _))

theorem same_parts (B : X → E →ₗ[ℂ] E) (T : E →ₗ[ℂ] E) {Z : X → Prop} {g : X → O} {g' : X → O'}
    (e : ∀ x y, Z x → Z y → (g x = g y ↔ g' x = g' y)) (w : E) :
    ∑ a, ev T (proj B (fun x => Z x ∧ g x = a) w) = ∑ a, ev T (proj B (fun x => Z x ∧ g' x = a) w) := by
  rw [kernel, kernel]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases h : Z x ∧ Z y
  · simp only [e x y h.1 h.2]
  · simp [h]

/-- The game depends only on which valid values the measurements tell apart. -/
theorem Adv.congr {g : ℕ → X → O} {g' : ℕ → X → O'} {k : ℕ} (a : Adv E X Lb k)
    (e : ∀ j < k, ∀ u x y, V u x → V u y → (g j x = g j y ↔ g' j x = g' j y)) (v : E) : a.val V g v = a.val V g' v := by
  induction a generalizing v with
  | done T => rfl
  | @move k H fin K U B nx ih =>
    rw [Adv.val, Adv.val]
    refine sum_congr rfl fun h _ => ?_
    have i := ih h fun j hj => e j (hj.trans (Nat.lt_succ_self k))
    cases U h with
    | none => exact i _
    | some u =>
      obtain ⟨T, hT⟩ := (nx h).quad (V := V) g'
      simp only [i, hT]
      exact same_parts _ _ (e k (Nat.lt_succ_self k) u) _

theorem Adv.update (g : ℕ → X → O) {j k : ℕ} (le : k ≤ j) (γ : X → O) (a : Adv E X Lb k) (v : E) :
    a.val V (Function.update g j γ) v = a.val V g v :=
  a.congr (fun i hi _ _ _ _ _ => by rw [Function.update_of_ne (by omega)]) v

/-- The game is affine in the pattern of one measurement. -/
theorem Adv.mix {L : Type} [Fintype L] (g : ℕ → X → O) (j : ℕ) (w : L → ℝ) (w0 : ∑ l, w l = 0) (γ : L → X → O)
    (e : ∀ u x y, V u x → V u y → ∑ l, w l * (if γ l x = γ l y then 1 else 0) = 0) {k : ℕ} (a : Adv E X Lb k) (v : E) :
    ∑ l, w l * a.val V (Function.update g j (γ l)) v = 0 := by
  induction a generalizing v with
  | done T => simp only [Adv.val, ← sum_mul, w0, zero_mul]
  | @move k H fin K U B nx ih =>
    simp only [Adv.val, mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun h _ => ?_
    cases U h with
    | none => exact ih h _
    | some u =>
      by_cases hk : k = j
      · subst hk
        obtain ⟨T, hT⟩ := (nx h).quad (V := V) g
        simp only [Adv.update g le_rfl, hT, Function.update_self, kernel, mul_sum]
        rw [sum_comm]
        refine sum_eq_zero fun x _ => ?_
        rw [sum_comm]
        refine sum_eq_zero fun y _ => ?_
        by_cases h : V u x ∧ V u y
        · simp only [mul_left_comm (w _), ← mul_sum, e u x y h.1 h.2, mul_zero]
        · simp [h]
      · simp only [Function.update_of_ne hk, mul_sum]
        rw [sum_comm]
        exact sum_eq_zero fun o _ => ih h _

theorem Adv.cut_ok (j : ℕ) (Z : X → Prop) {k : ℕ} (a : Adv E X Lb k) (ok : a.Ok) : (a.cut j Z).Ok := by
  induction a with
  | done T => exact ⟨Pos.zero, fun v => by simp⟩
  | @move k H fin K U B nx ih =>
    refine ⟨ok.1, fun h => ⟨(ok.2 h).1, ?_⟩⟩
    dsimp only
    split_ifs with a b
    · exact ⟨((ok.2 h).1.sum _).pos, fun v => by
        rw [ev_one, proj, ((ok.2 h).1.sum _).ev_eq]; exact proj_le (ok.2 h).1 _ _⟩
    · exact ⟨Pos.zero, fun v => by simp⟩
    · exact ih h (ok.2 h).2

theorem ev_proj {B : X → E →ₗ[ℂ] E} (o : Orth B) (Z : X → Prop) (w : E) : ev (proj B Z) w = ‖proj B Z w‖ ^ 2 :=
  (o.sum _).ev_eq w

theorem Adv.cut_sum (g : ℕ → X → O) (j : ℕ) (Z : X → Prop) {k : ℕ} (a : Adv E X Lb k) (v : E) :
    (a.cut j Z).val V g v = ∑ x, if Z x then (a.cut j (· = x)).val V g v else 0 := by
  induction a generalizing v with
  | done T => simp [Adv.cut, Adv.val]
  | @move k H fin K U B nx ih =>
    have i : ∀ h w, (if k = j then (.done (if (U h).isSome then proj (B h) Z else 0) : Adv E X Lb k)
        else (nx h).cut j Z).val V g w = ∑ x ∈ univ.filter Z, (if k = j then
          (.done (if (U h).isSome then proj (B h) (· = x) else 0) : Adv E X Lb k) else (nx h).cut j (· = x)).val V g w := by
      intro h w
      split_ifs
      · simp only [Adv.val, proj, ev_sum]
        exact sum_congr rfl fun x _ => by rw [sum_filter]; simp
      · simp [Adv.val]
      · rw [ih, sum_filter]
    rw [← sum_filter]
    simp only [Adv.cut, Adv.val]
    rw [sum_comm]
    refine sum_congr rfl fun h _ => ?_
    have i := i h
    revert i
    cases U h with
    | none => exact fun i => i _
    | some u => intro i; simp only [i]; rw [sum_comm]

/-- The returned register at moment j has a distribution of total weight at most ‖v‖². -/
theorem Adv.cut_mass (g : ℕ → X → O) (j : ℕ) {k : ℕ} (a : Adv E X Lb k) (ok : a.Ok) (v : E) : ∃ μ : X → ℝ,
    (∀ x, 0 ≤ μ x) ∧ ∑ x, μ x ≤ ‖v‖ ^ 2 ∧ ∀ Z, (a.cut j Z).val V g v = ∑ x, if Z x then μ x else 0 :=
  ⟨fun x => (a.cut j (· = x)).val V g v, fun _ => (Adv.bounds g _ (a.cut_ok _ _ ok) v).1, by
    have := (Adv.bounds (V := V) g _ (a.cut_ok j (fun _ => True) ok) v).2
    rw [Adv.cut_sum] at this; simpa using this, fun Z => a.cut_sum g j Z v⟩

theorem ev_near {T : E →ₗ[ℂ] E} {q : E → ℝ} (hT : ∀ v, q v = ev T v) (q0 : ∀ v, 0 ≤ q v) {c : ℝ} (c0 : 0 < c) (a b : E) :
    q (a - b) ≤ (1 + c) * q a + (1 + 1 / c) * q b := by
  have h := q0 ((c : ℂ) • a + b)
  simp only [hT, ev, map_sub, map_add, map_smul, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
    Complex.sub_re, Complex.add_re, re_smul_left, re_smul_right] at h ⊢
  generalize (⟪a, T a⟫_ℂ).re = aa at *
  generalize (⟪a, T b⟫_ℂ).re = ab at *
  generalize (⟪b, T a⟫_ℂ).re = ba at *
  generalize (⟪b, T b⟫_ℂ).re = bb at *
  have := div_nonneg h c0.le
  have e : (c * (c * aa) + c * ba + (c * ab + bb)) / c = c * aa + ba + ab + 1 / c * bb := by field_simp; ring
  rw [e] at this; linarith

theorem proj_split (B : X → E →ₗ[ℂ] E) (Z Y : X → Prop) (w : E) :
    proj B (fun x => Z x ∧ Y x) w = proj B Z w - proj B (fun x => Z x ∧ ¬ Y x) w := by
  simp only [proj, LinearMap.sum_apply, sum_filter, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : Z x <;> by_cases k : Y x <;> simp [h, k]

/-- A measurement whose outcome is fixed outside Z changes little. -/
theorem fibre {B : X → E →ₗ[ℂ] E} (o : Orth B) {T : E →ₗ[ℂ] E} {q : E → ℝ} (hT : ∀ v, q v = ev T v)
    (q0 : ∀ v, 0 ≤ q v ∧ q v ≤ ‖v‖ ^ 2) {c : ℝ} (c0 : 0 < c) (S Z : X → Prop) (γ : X → O)
    (e : ∀ x y, S x → S y → ¬ Z x → ¬ Z y → γ x = γ y) (w : E) :
    ∑ a, q (proj B (fun x => S x ∧ γ x = a) w)
      ≤ (1 + c) * q (proj B S w) + (2 + 1 / c) * ‖proj B (fun x => S x ∧ Z x) w‖ ^ 2 := by
  have c1 : 0 < 1 / c := by positivity
  by_cases k : ∃ x, S x ∧ ¬ Z x
  · obtain ⟨x0, s0, z0⟩ := k
    have bad : ‖proj B (fun x => S x ∧ ¬ γ x = γ x0) w‖ ^ 2 ≤ ‖proj B (fun x => S x ∧ Z x) w‖ ^ 2 := by
      rw [proj_norm o, proj_norm o]
      refine sum_le_sum fun x _ => ?_
      split_ifs with a b b
      · exact le_rfl
      · exact absurd (e x x0 a.1 s0 (fun z => b ⟨a.1, z⟩) z0) a.2
      · positivity
      · exact le_rfl
    rw [← add_sum_erase _ _ (mem_univ (γ x0)), proj_split]
    have a := ev_near hT (fun v => (q0 v).1) c0 (proj B S w) (proj B (fun x => S x ∧ ¬ γ x = γ x0) w)
    have b : ∑ a ∈ univ.erase (γ x0), q (proj B (fun x => S x ∧ γ x = a) w)
        ≤ ‖proj B (fun x => S x ∧ ¬ γ x = γ x0) w‖ ^ 2 := by
      rw [← sum_fibres o _ γ, ← add_sum_erase _ _ (mem_univ (γ x0))]
      refine le_add_of_nonneg_of_le (by positivity) (sum_le_sum fun a ha => (q0 _).2.trans_eq ?_)
      rw [proj_congr B (Z := fun x => S x ∧ γ x = a) (Y := fun x => (S x ∧ ¬ γ x = γ x0) ∧ γ x = a) fun x =>
        ⟨fun h => ⟨⟨h.1, h.2 ▸ (mem_erase.1 ha).1⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩]
    have d := mul_le_mul_of_nonneg_left ((q0 _).2.trans bad) (show 0 ≤ 1 + 1 / c by positivity)
    linarith
  · have a : ∑ a, q (proj B (fun x => S x ∧ γ x = a) w) ≤ ‖proj B (fun x => S x ∧ Z x) w‖ ^ 2 := by
      rw [proj_congr B (Y := S) fun x => ⟨fun h => h.1, fun h => ⟨h, by_contra fun z => k ⟨x, h, z⟩⟩⟩,
        ← sum_fibres o S γ]
      exact sum_le_sum fun a _ => (q0 _).2
    have := (q0 (proj B S w)).1
    nlinarith [sq_nonneg ‖proj B (fun x => S x ∧ Z x) w‖]

/-- The step "measure": a finer measurement at moment j that adds nothing outside Z. -/
theorem Adv.measure (g : ℕ → X → O) (j : ℕ) (γ : X → O) (Z : X → Prop) {c : ℝ} (c0 : 0 < c)
    (fine : ∀ x y, γ x = γ y → g j x = g j y)
    (e : ∀ u x y, V u x → V u y → ¬ Z x → ¬ Z y → g j x = g j y → γ x = γ y) {k : ℕ} (a : Adv E X Lb k) (ok : a.Ok)
    (v : E) : a.val V (Function.update g j γ) v ≤ (1 + c) * a.val V g v + (2 + 1 / c) * (a.cut j Z).val V g v := by
  induction a generalizing v with
  | done T =>
    have := mul_nonneg c0.le (ok.1.nonneg v)
    simp only [Adv.val, Adv.cut, ev_zero]; linarith
  | @move k H fin K U B nx ih =>
    simp only [Adv.val, Adv.cut, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun h _ => ?_
    by_cases hk : k = j
    · subst hk
      simp only [Adv.update g le_rfl, if_true, Function.update_self]
      have q0 := fun v => Adv.bounds (V := V) g _ (ok.2 h).2 v
      cases U h with
      | none =>
        have := mul_nonneg c0.le (q0 (K h v)).1
        simp only [Adv.val, Option.isSome_none, Bool.false_eq_true, if_false, ev_zero]; linarith
      | some u =>
        obtain ⟨T, hT⟩ := (nx h).quad (V := V) g
        have o := (ok.2 h).1
        simp only [Adv.val, Option.isSome_some, if_true, ev_proj o, proj_proj o, mul_sum, ← sum_add_distrib]
        have p : ∑ a, (nx h).val V g (proj (B h) (fun x => V u x ∧ γ x = a) (K h v))
            = ∑ a : O × O, (nx h).val V g (proj (B h) (fun x => V u x ∧ (g k x, γ x) = a) (K h v)) := by
          simp only [hT]
          exact same_parts _ _ (fun x y _ _ => ⟨fun r => Prod.ext (fine x y r) r, fun r => congrArg Prod.snd r⟩) _
        rw [p, Fintype.sum_prod_type]
        refine sum_le_sum fun a _ => ?_
        have := fibre o hT q0 c0 (fun x => V u x ∧ g k x = a) Z γ
          (fun x y a b zx zy => e u x y a.1 b.1 zx zy (a.2.trans b.2.symm)) (K h v)
        simp only [Prod.mk.injEq, ← and_assoc]
        rwa [proj_congr (B h) (Z := fun x => (V u x ∧ g k x = a) ∧ Z x) (Y := fun x => (Z x ∧ V u x) ∧ g k x = a)
          fun x => by tauto] at this
    · simp only [hk, if_false, Function.update_of_ne hk]
      cases U h with
      | none => exact ih h (ok.2 h).2 _
      | some u =>
        simp only [mul_sum, ← sum_add_distrib]
        exact sum_le_sum fun o _ => ih h (ok.2 h).2 _

end LatticeFold
