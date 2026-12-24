import LatticeFold.ViewProof
/-! Named adversaries and tests that pin the view game and Module-LWE. -/
open scoped InnerProductSpace
open Finset QuantumRewinding
noncomputable section
namespace LatticeFold
open Classical

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {X Lb O : Type}
  [Fintype X] [Fintype O] {V : Lb → X → Prop}

/-- The projector on the basis state z. -/
def basisP (z : X) : EuclideanSpace ℂ X →ₗ[ℂ] EuclideanSpace ℂ X where
  toFun v := EuclideanSpace.single z (v z)
  map_add' a b := by ext i; by_cases e : i = z <;> simp [e]
  map_smul' a b := by ext i; by_cases e : i = z <;> simp [e]
theorem basisP_ap (z : X) (v : EuclideanSpace ℂ X) : basisP z v = EuclideanSpace.single z (v z) := rfl
theorem basisP_orth : Orth (basisP (X := X)) :=
  ⟨fun z => ⟨fun a b => by simp [basisP_ap, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right, mul_comm],
    by ext v i; simp [basisP_ap]⟩, fun a b ne => by ext v i; simp [basisP_ap, ne]⟩
/-- (|x⟩ + σ|y⟩)/√2. -/
def cat (σ : ℝ) (x y : X) : EuclideanSpace ℂ X :=
  (((√2)⁻¹ : ℝ) : ℂ) • (EuclideanSpace.single x 1 + (σ : ℂ) • EuclideanSpace.single y 1)
theorem cat_norm {σ : ℝ} (s : σ ^ 2 = 1) {x y : X} (ne : x ≠ y) : ‖cat σ x y‖ ^ 2 = 1 := by
  rw [cat, nsmul, nadd, nsmul, re_smul_right, inv_pow, Real.sq_sqrt zero_le_two, s]
  simp [EuclideanSpace.inner_single_left, ne]; norm_num
/-- The projector on the unit vector w. -/
def onto (w : E) : E →ₗ[ℂ] E := (LinearMap.toSpanSingleton ℂ E w) ∘ₗ (innerₛₗ ℂ w)
theorem onto_proj {w : E} (n : ‖w‖ ^ 2 = 1) : Proj (onto w) := by
  have : ⟪w, w⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K]; norm_cast; rw [n]; rfl
  refine ⟨fun a b => ?_, ?_⟩
  · simp [onto, inner_smul_left, inner_smul_right, mul_comm]
  · ext v; simp only [onto, Module.End.mul_apply, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply,
      innerₛₗ_apply_apply, inner_smul_right, this, mul_one]

/-- The adversary that sends the label u and its register, and then tests for (|x⟩ − |y⟩)/√2. -/
def pairAdv (u : Lb) (x y : X) (j : ℕ) : Adv (EuclideanSpace ℂ X) X Lb (j + 1) :=
  .move Unit inferInstance (fun _ => 1) (fun _ => some u) (fun _ => basisP) fun _ => .done (onto (cat (-1) x y))
/-- The adversary that lets a moment pass. -/
def Adv.wait {k : ℕ} (a : Adv E X Lb k) : Adv E X Lb (k + 1) :=
  .move Unit inferInstance (fun _ => 1) (fun _ => none) (fun _ => 0) fun _ => a
/-- The adversary that sends the label u and its one basis state at every moment, and outputs 1. -/
def honest (u : Lb) : (k : ℕ) → Adv ℂ Unit Lb k
  | 0 => .done 1
  | k + 1 => .move Unit inferInstance (fun _ => 1) (fun _ => some u) (fun _ _ => 1) fun _ => honest u k

theorem pairAdv_ok (u : Lb) {x y : X} (ne : x ≠ y) (j : ℕ) : (pairAdv u x y j).Ok :=
  ⟨fun v => by simp, fun _ => ⟨basisP_orth, (onto_proj (cat_norm (by norm_num) ne)).pos, fun v => by
    rw [(onto_proj (cat_norm (by norm_num) ne)).ev_eq, ev_one]; exact (onto_proj (cat_norm (by norm_num) ne)).le v⟩⟩
theorem sqrt_four : ((√2 : ℝ) : ℂ)⁻¹ ^ 4 = 1 / 4 := by
  have r : ((√2 : ℝ) : ℂ)⁻¹ * ((√2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two]; norm_num
  linear_combination (((√2 : ℝ) : ℂ)⁻¹ * ((√2 : ℝ) : ℂ)⁻¹ + 1 / 2) * r
theorem pairAdv_val (g : ℕ → X → O) {u : Lb} {x y : X} (ne : x ≠ y) (vx : V u x) (vy : V u y) (j : ℕ) :
    (pairAdv u x y j).val V g (cat 1 x y) = if g j x = g j y then 0 else 1 / 2 := by
  have e : ∀ a b, ⟪basisP a (cat 1 x y), onto (cat (-1) x y) (basisP b (cat 1 x y))⟫_ℂ
      = 1 / 4 * ((if a = x then 1 else 0) - (if a = y then 1 else 0)) * ((if b = x then 1 else 0) - (if b = y then 1 else 0)) := by
    intro a b
    simp only [basisP_ap, onto, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, innerₛₗ_apply_apply,
      inner_smul_right, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right]
    have := ne.symm
    by_cases a1 : a = x <;> by_cases a2 : a = y <;> by_cases b1 : b = x <;> by_cases b2 : b = y <;>
      simp_all [cat] <;> first | linear_combination sqrt_four | linear_combination -sqrt_four
  simp only [pairAdv, Adv.val, univ_unique, sum_singleton, Module.End.one_apply, kernel, e]
  have two : ∀ φ : X → ℝ, (∀ a, a ≠ x → a ≠ y → φ a = 0) → ∑ a, φ a = φ x + φ y := fun φ h =>
    Fintype.sum_eq_add x y ne fun a k => h a k.1 k.2
  rw [two _ fun a p q => by simp [p, q], two _ fun a p q => by simp [p, q], two _ fun a p q => by simp [p, q]]
  by_cases k : g j x = g j y
  · simp [vx, vy, ne, ne.symm, k]
  · simp [vx, vy, ne, ne.symm, k, Ne.symm k]; norm_num
theorem pairAdv_invalid (g : ℕ → X → O) {u : Lb} (x y : X) (h : ∀ z, ¬ V u z) (j : ℕ) (v) :
    (pairAdv u x y j).val V g v = 0 := by
  simp [pairAdv, Adv.val, proj, h]
theorem Adv.wait_ok {k : ℕ} {a : Adv E X Lb k} (ok : a.Ok) : a.wait.Ok :=
  ⟨fun v => by simp, fun _ => ⟨⟨fun _ => Proj.zero, fun _ _ _ => mul_zero _⟩, ok⟩⟩
theorem Adv.wait_val (g : ℕ → X → O) {k : ℕ} (a : Adv E X Lb k) (v : E) : a.wait.val V g v = a.val V g v := by
  simp [Adv.wait, Adv.val]

theorem honest_ok (u : Lb) (k : ℕ) : (honest u k).Ok := by
  induction k with
  | zero => exact ⟨Proj.one.pos, fun _ => le_rfl⟩
  | succ k ih => exact ⟨fun v => by simp, fun _ => ⟨⟨fun _ => Proj.one, fun _ _ h => (h rfl).elim⟩, ih⟩⟩
theorem val_zero (g : ℕ → X → O) {k : ℕ} (a : Adv E X Lb k) : a.val V g 0 = 0 := by
  obtain ⟨T, h⟩ := a.quad (V := V) g
  rw [h, ev_zero']
theorem unit_step {V : Lb → Unit → Prop} {u : Lb} (h : V u ()) (g : Unit → O) (φ : ℂ → ℝ) (φ0 : φ 0 = 0) (v : ℂ) :
    ∑ o, φ (proj (fun _ => (1 : ℂ →ₗ[ℂ] ℂ)) (fun x => V u x ∧ g x = o) v) = φ v := by
  rw [sum_eq_single (g ()) (fun o _ ne => by simp [proj, sum_filter, ne.symm, φ0]) (by simp)]
  simp [proj, sum_filter, h]
theorem honest_val {V : Lb → Unit → Prop} {u : Lb} (h : V u ()) (g : ℕ → Unit → O) (k : ℕ) (v : ℂ) :
    (honest u k).val V g v = ‖v‖ ^ 2 := by
  induction k with
  | zero => exact ev_one v
  | succ k ih =>
    simp only [honest, Adv.val, univ_unique, sum_singleton, Module.End.one_apply]
    rw [unit_step h (g k) _ (val_zero g _), ih]
theorem honest_cut {V : Lb → Unit → Prop} {u : Lb} (h : V u ()) (g : ℕ → Unit → O) (j : ℕ) (Z : Unit → Prop) (k : ℕ)
    (v : ℂ) : ((honest u k).cut j Z).val V g v = if j < k ∧ Z () then ‖v‖ ^ 2 else 0 := by
  induction k with
  | zero => simp [honest, Adv.cut, Adv.val]
  | succ k ih =>
    simp only [honest, Adv.cut, Adv.val, univ_unique, sum_singleton, Module.End.one_apply]
    rw [unit_step h (g k) _ (val_zero g _)]
    by_cases e : k = j
    · by_cases z : Z () <;> simp [e, Adv.val, proj, sum_filter, z]
    · rw [if_neg e, ih]
      exact if_congr (and_congr_left fun _ => by omega) rfl rfl

namespace Cyc
variable {R Rp : Type} [CommRing R] [CommRing Rp] [Fintype Rp] {p h f Q : ℕ} (c : Cyc R Rp p h f Q) {m n t k : ℕ} {γ : ℝ}
  (χ : Noise γ)
theorem advM_blind (D : Matrix (Fin n) (Fin m) Rp → ℝ) : c.advM χ (fun A _ => D A) = 0 := by
  simp only [advM, unif_eq, (law_row χ).const]
  rw [show (fun A => mean (uw (Fin m → Rp)) fun _ => D A) = D from funext fun A => law_uw.const _, sub_self, abs_zero]
theorem advM_zero (z : ∀ a, χ.val a = 0) :
    c.advM (n := 0) (m := m) χ (fun _ (b : Fin m → Rp) => if b = 0 then 1 else 0) = 1 - 1 / (Fintype.card Rp : ℝ) ^ m := by
  have e : ∀ (A : Matrix (Fin 0) (Fin m) Rp) ρ, c.smp χ A ρ = (0 : Fin m → Rp) := fun A ρ => by
    funext j; simp [smp, el, z]
  have u := mean_ker (AddMonoidHom.id (Fin m → Rp)) Function.surjective_id
  simp only [AddMonoidHom.id_apply, Fintype.card_pi, prod_const, card_univ, Fintype.card_fin, Nat.cast_pow] at u
  simp only [advM, unif_eq, e, if_true, (law_row χ).const, law_uw.const]
  have : (1 : ℝ) ≤ (Fintype.card Rp : ℝ) ^ m := one_le_pow₀ (Nat.one_le_cast.2 Fintype.card_pos)
  have k : 1 / (Fintype.card Rp : ℝ) ^ m ≤ 1 := div_le_one_of_le₀ this (by linarith)
  rw [← abs_of_nonneg (sub_nonneg.2 k), ← u]
  congr!

/-- The attack that commits to z under each key and opens the commitment to (z, 1) at every moment. -/
def honestAttack (μ2 z : Idx m n t → R) (τ β : ℝ) (k : ℕ) : Attack R Rp ℂ Unit m n t k :=
  ⟨μ2, τ, β, fun _ => (z, 1), fun A => honest (com A fun j => c.red (z j)) k, 1⟩
theorem honestAttack_spec (μ2 z : Idx m n t → R) {τ β : ℝ} (h1 : c.sq 1 ≤ 4 * τ)
    (hz : ∑ j, c.sq (cen μ2 z 1 j) ≤ 4 * (2 * β) ^ 2) (k : ℕ) : (c.honestAttack μ2 z τ β k).Ok ∧
      c.world0 (c.honestAttack μ2 z τ β k) = 1 ∧ c.world1 (c.honestAttack μ2 z τ β k) = 1 ∧
      ∀ ϱ1 j s e r, c.advM χ (c.reduction χ (c.honestAttack μ2 z τ β k) ϱ1 j s e r) = 0 := by
  have v : ∀ A, c.valid (c.honestAttack μ2 z τ β k) A (com A fun j => c.red (z j)) () := fun A =>
    ⟨by simp [honestAttack], h1, hz, by simp [honestAttack]⟩
  have run : ∀ {O : Type} [Fintype O] (g : ℕ → Unit → O) A, c.run (c.honestAttack μ2 z τ β k) g A = 1 :=
    fun g A => (honest_val (v A) g k 1).trans (by simp)
  refine ⟨⟨fun _ => honest_ok _ _, norm_one⟩, by simp only [world0, unif_eq, run, law_uw.const],
    by simp only [world1, unif_eq, run, law_uw.const], fun ϱ1 j s e r => ?_⟩
  have : ∃ φ : (Fin t → Row χ h m n) → ℝ, ∀ A σ l, c.expt χ (c.honestAttack μ2 z τ β k) ϱ1 j s e A σ l = φ σ := by
    fin_cases e
    · exact ⟨_, fun A _ _ => run _ A⟩
    · exact ⟨_, fun A _ _ => run _ A⟩
    · exact ⟨_, fun A _ _ => honest_cut (v A) _ _ _ _ _⟩
  obtain ⟨φ, e⟩ := this
  unfold reduction rowTest planted
  simp only [e]
  exact c.advM_blind χ _

/-- The attack that holds, for each key, two openings x A and y A of U A in superposition. -/
def pairAttack {X : Type} [Fintype X] (μ2 : Idx m n t → R) (τ β : ℝ) (op : X → (Idx m n t → R) × R)
    (U : Matrix (Fin n ⊕ Fin t) (Fin m) Rp → Fin n ⊕ Fin t → Rp) (x y : Matrix (Fin n ⊕ Fin t) (Fin m) Rp → X) (x0 : X) :
    Attack R Rp (EuclideanSpace ℂ X) X m n t 2 :=
  ⟨μ2, τ, β, op, fun A => .move Unit inferInstance
    (fun _ => (LinearMap.toSpanSingleton ℂ _ (cat 1 (x A) (y A))) ∘ₗ innerₛₗ ℂ (EuclideanSpace.single x0 1))
    (fun _ => none) (fun _ => 0) fun _ => pairAdv (U A) (x A) (y A) 0, EuclideanSpace.single x0 1⟩
theorem pairAttack_spec {X : Type} [Fintype X] {μ2 : Idx m n t → R} {τ β : ℝ} {op : X → (Idx m n t → R) × R} {U x y} (x0 : X)
    (h : ∀ A, c.Opens μ2 τ β A (U A) (op (x A)) ∧ c.Opens μ2 τ β A (U A) (op (y A)) ∧
      c.view (op (x A)) ≠ c.view (op (y A))) : (pairAttack μ2 τ β op U x y x0).Ok ∧
      c.world0 (pairAttack μ2 τ β op U x y x0) = 0 ∧ c.world1 (pairAttack μ2 τ β op U x y x0) = 1 / 2 := by
  have ne : ∀ A, x A ≠ y A := fun A e => (h A).2.2 (by rw [e])
  have run : ∀ {O : Type} [Fintype O] (g : ℕ → X → O) A, c.run (pairAttack μ2 τ β op U x y x0) g A
      = if g 0 (x A) = g 0 (y A) then 0 else 1 / 2 := fun g A => by
    rw [← pairAdv_val (V := c.valid (pairAttack μ2 τ β op U x y x0) A) g (ne A) (h A).1 (h A).2.1]
    simp [Cyc.run, pairAttack, Adv.val]
  refine ⟨⟨fun A => ⟨fun v => ?_, fun _ => ⟨⟨fun _ => Proj.zero, fun _ _ _ => mul_zero _⟩, pairAdv_ok _ (ne A) _⟩⟩,
    by simp [pairAttack]⟩, by simp only [world0, unif_eq, run, if_true, law_uw.const], ?_⟩
  · simp only [univ_unique, sum_singleton, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, innerₛₗ_apply_apply,
      norm_smul, mul_pow, cat_norm (one_pow 2) (ne A), mul_one]
    simpa using pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) (EuclideanSpace.single x0 (1 : ℂ)) v) 2
  · simp only [world1, unif_eq, run]
    simp only [pairAttack, fun A => (h A).2.2, if_false, law_uw.const]

theorem sq_one : c.sq 1 = 1 := by
  have := c.h0
  simp only [sq, c.parseval, map_one, norm_one, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact div_self (by positivity)
include c in
theorem card_eq : Fintype.card Rp = Q ^ f := by
  rw [Fintype.card_congr c.e.toEquiv, Fintype.card_pi]; simp [c.card]
/-- The pair (z, 1), where z has the digits x as coefficients. -/
def digits {D : ℕ} (x : Idx m n t × Fin (2 * h) → Fin D) : (Idx m n t → R) × R :=
  (fun j => ∑ i, ((x (j, i) : ℕ) : ℤ) • c.b i, 1)
theorem digits_repr {D : ℕ} (x : Idx m n t × Fin (2 * h) → Fin D) (j i) :
    c.b.repr ((c.digits x).1 j) i = (x (j, i) : ℕ) := congrFun (c.b.repr_sum_self fun i => ((x (j, i) : ℕ) : ℤ)) i
/-- A compressing key has two openings with different views. -/
theorem two_views {D : ℕ} {τ β : ℝ} (Dp : D ≤ p) (hτ : 1 ≤ 4 * τ) (hβ : ((m + (n + t)) * (2 * h) : ℕ) * (D : ℝ) ^ 2 ≤ (2 * β) ^ 2)
    (many : (Q ^ f) ^ (n + t) < D ^ ((m + (n + t)) * (2 * h))) (A : Matrix (Fin n ⊕ Fin t) (Fin m) Rp) :
    ∃ z : _ × (Idx m n t × Fin (2 * h) → Fin D) × (Idx m n t × Fin (2 * h) → Fin D),
      c.Opens 0 τ β A z.1 (c.digits z.2.1) ∧ c.Opens 0 τ β A z.1 (c.digits z.2.2) ∧
      c.view (c.digits z.2.1) ≠ c.view (c.digits z.2.2) := by
  obtain ⟨x, y, ne, e⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun x : Idx m n t × Fin (2 * h) → Fin D => com A fun j => c.red ((c.digits x).1 j)) (by simpa [c.card_eq] using many)
  have o : ∀ x : Idx m n t × Fin (2 * h) → Fin D,
      c.Opens 0 τ β A (com A fun j => c.red ((c.digits x).1 j)) (c.digits x) := fun x => by
    refine ⟨by simp [digits], c.sq_one.trans_le hτ, ?_, by simp [digits]⟩
    refine le_trans (sum_le_sum fun j _ => sum_le_sum (g := fun _ => 4 * (D : ℝ) ^ 2) fun i _ => ?_) ?_
    · have : ((x (j, i) : ℕ) : ℝ) ≤ D := by exact_mod_cast (x (j, i)).2.le
      simp only [cen, Pi.zero_apply, mul_zero, sub_zero, two_mul, map_add, Finsupp.add_apply, digits_repr]
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) (x (j, i))]
    · simp only [sum_const, card_univ, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul]
      push_cast at hβ ⊢
      linarith
  have oy := o y
  rw [← e] at oy
  refine ⟨(_, x, y), o x, oy, fun v => ne (funext fun ⟨j, i⟩ => Fin.ext ?_)⟩
  have a : c.red ((c.digits x).1 j - (c.digits y).1 j) = 0 := by
    simpa [view, show ∀ x : Idx m n t × Fin (2 * h) → Fin D, (c.digits x).2 = 1 from fun _ => rfl, sub_eq_zero]
      using congrFun v j
  obtain ⟨w, a⟩ := (c.ker _).1 a
  have a := congrArg (fun r => c.b.repr r i) a
  simp only [map_sub, Finsupp.sub_apply, digits_repr, ← nsmul_eq_mul, map_nsmul, Finsupp.smul_apply] at a
  have := (x (j, i)).2
  have := (y (j, i)).2
  have := Int.eq_zero_of_abs_lt_dvd (m := p) (x := ((x (j, i) : ℕ) : ℤ) - (y (j, i) : ℕ)) ⟨_, a.trans (nsmul_eq_mul _ _)⟩
    (abs_lt.2 ⟨by omega, by omega⟩)
  omega
end Cyc
end LatticeFold
