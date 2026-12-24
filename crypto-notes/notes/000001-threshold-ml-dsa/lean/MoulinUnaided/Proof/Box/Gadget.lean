import Common.Laws
import MoulinUnaided.Proof.Box.LawPlan
open Common Moulin Moulin.Proof
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Shared.Games
open scoped ENNReal
variable {α β ι : Type} [Fintype ι] {view : ℕ → Fp} {w : ℕ}

@[simp] theorem total_pure (a : α) (F : α → ℕ → ℝ≥0∞) : (pure a : Program Fp α).total view w F = F a w := rfl
@[simp] theorem total_ret (a : α) (F : α → ℕ → ℝ≥0∞) : (Program.ret a : Program Fp α).total view w F = F a w := rfl
theorem total_bind' (c : Program Fp α) (f : α → Program Fp β) (F : β → ℕ → ℝ≥0∞) :
    (c.bind f).total view w F = c.total view w fun a w' => (f a).total view w' F := by
  induction c generalizing w with
  | ret a => rfl
  | fresh ι i k ih => simp only [Program.bind, Program.total, ih]
  | mul ι i x y k ih => simp only [Program.bind, Program.total, ih]
  | tell ι i x k ih => simp only [Program.bind, Program.total, ih]
  | need p k ih => simp only [Program.bind, Program.total, ih]
@[simp] theorem total_bind (c : Program Fp α) (f : α → Program Fp β) (F : β → ℕ → ℝ≥0∞) :
    (c >>= f).total view w F = c.total view w fun a w' => (f a).total view w' F := total_bind' c f F
@[simp] theorem total_map (g : α → β) (c : Program Fp α) (F : β → ℕ → ℝ≥0∞) :
    (g <$> c).total view w F = c.total view w fun a w' => F (g a) w' := total_bind' c _ F
@[simp] theorem total_fresh (F : (ι → Fp) → ℕ → ℝ≥0∞) : (fresh ι).total view w F = ∑' v : ι → Fp, F v w :=
  (tsum_fintype _).symm
@[simp] theorem total_mul (x y : ι → Fp) (F : (ι → Fp) → ℕ → ℝ≥0∞) : (mul x y).total view w F = F (x * y) w := rfl
@[simp] theorem total_tell (x : ι → Fp) (F : (ι → Fp) → ℕ → ℝ≥0∞) :
    (open' x).total view w F = if since ι view w = x then F x (w + Fintype.card ι) else 0 := rfl
@[simp] theorem total_need (p : Prop) (F : Unit → ℕ → ℝ≥0∞) :
    (need p : Program Fp Unit).total view w F = if p then F () w else 0 := rfl
@[simp] theorem total_mulOne (x y : Fp) (F : Fp → ℕ → ℝ≥0∞) : (mulOne x y).total view w F = F (x * y) w := rfl
theorem since_unit (view : ℕ → α) (w : ℕ) : since Unit view w = fun _ => view w := by
  funext i
  have := (Fintype.equivFin Unit i).2.trans_eq Fintype.card_unit
  exact congrArg view (by omega)
@[simp] theorem total_tellOne (x : Fp) (F : Fp → ℕ → ℝ≥0∞) :
    (tellOne x).total view w F = if view w = x then F x (w + 1) else 0 := by
  rw [tellOne, total_map, total_tell, since_unit, Fintype.card_unit]
  exact if_congr ⟨fun h => congrFun h (), fun h => funext fun _ => h⟩ rfl rfl

theorem tsum_pair {X Y : Type} (g : X × Y → ℝ≥0∞) : ∑' z, g z = ∑' x, ∑' y, g (x, y) := ENNReal.tsum_prod'
theorem tsum_curry {I J V : Type} (g : (I × J → V) → ℝ≥0∞) : ∑' v, g v = ∑' u : I → J → V, g (uncurry u) :=
  ((Equiv.curry I J V).symm.tsum_eq g).symm
theorem tsum_cons {X : Type} {n : ℕ} (g : (Fin (n + 1) → X) → ℝ≥0∞) :
    ∑' v, g v = ∑' x, ∑' u : Fin n → X, g (Fin.cons x u) := by
  rw [← (Fin.consEquiv fun _ => X).tsum_eq g, tsum_pair]; rfl
theorem tsum_split {I X Y : Type} (g : (I → X × Y) → ℝ≥0∞) :
    ∑' v, g v = ∑' a : I → X, ∑' b : I → Y, g fun i => (a i, b i) := by
  rw [← (Equiv.arrowProdEquivProdArrow I (fun _ => X) fun _ => Y).symm.tsum_eq g, tsum_pair]; rfl
theorem tsum_void (X : Type) [Finite X] [Nonempty X] : ∃ N : ℝ≥0∞, ∀ c : ℝ≥0∞, c = N * ∑' _ : X, c := by
  have := Fintype.ofFinite X
  refine ⟨(Fintype.card X : ℝ≥0∞)⁻¹, fun c => ?_⟩
  rw [tsum_fintype, sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
theorem tsum_eq_avg (X : Type) [Fintype X] [Nonempty X] (g : X → ℝ≥0∞) :
    ∑' x, g x = Fintype.card X * avg (unif X) g := by
  simp only [avg, PMF.uniformOfFintype_apply, ENNReal.tsum_mul_left]
  rw [← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]

theorem total_each {A T X : Type} : ∀ (n : ℕ) (c : A → Fin n → Program Fp α) (r : A → Fin n → T → X → α),
    (∀ i w, ∃ t N w', ∀ p F, (c p i).total view w F = N * ∑' x, F (r p i t x) w') →
    ∀ w, ∃ (t : Fin n → T) (N : ℝ≥0∞) (w' : ℕ), ∀ p F,
      (each n (c p)).total view w F = N * ∑' x : Fin n → X, F (fun i => r p i (t i) (x i)) w'
  | 0, c, r, _, w => ⟨Fin.elim0, 1, w, fun p F => by
      rw [one_mul, tsum_fintype, Fintype.sum_unique]
      exact congrArg (F · w) (funext fun i => i.elim0)⟩
  | n + 1, c, r, h, w => by
    obtain ⟨t, N, w1, h1⟩ := h 0 w
    obtain ⟨t', N', w2, h2⟩ := total_each n (fun p i => c p i.succ) (fun p i => r p i.succ) (fun i => h i.succ) w1
    refine ⟨Fin.cons t t', N * N', w2, fun p F => ?_⟩
    simp only [each, total_bind, total_pure, h1, h2, ENNReal.tsum_mul_left, mul_assoc]
    rw [tsum_cons]
    refine congrArg _ (congrArg _ (tsum_congr fun x => tsum_congr fun u => congrArg (F · w2) (funext fun i => ?_)))
    cases i using Fin.cases <;> rfl
theorem total_each_plain : ∀ (n : ℕ) (c : Fin n → Program Fp α) (r : Fin n → α),
    (∀ i w F, (c i).total view w F = F (r i) w) → ∀ w F, (each n c).total view w F = F r w
  | 0, c, r, _, w, F => congrArg (F · w) (funext fun i => i.elim0)
  | n + 1, c, r, h, w, F => by
    simp only [each, total_bind, total_pure, h, total_each_plain n _ (fun i => r i.succ) fun i => h i.succ]
    exact congrArg (F · w) (Fin.cons_self_tail r)

theorem two_ne : (2 : Fp) ≠ 0 := by
  intro h
  have : Moulin.P ∣ 2 := (ZMod.natCast_eq_zero_iff 2 Moulin.P).1 (by exact_mod_cast h)
  exact absurd (Nat.le_of_dvd two_pos this) (by norm_num)
theorem root_spec (a : Fp) : 2 * (root (a * a)).val < Moulin.P ∧ root (a * a) * root (a * a) = a * a := by
  refine epsilon_spec (p := fun s : Fp => 2 * s.val < Moulin.P ∧ s * s = a * a) ?_
  by_cases h : 2 * a.val < Moulin.P
  · exact ⟨a, h, rfl⟩
  · refine ⟨-a, ?_, neg_mul_neg a a⟩
    have h0 : a ≠ 0 := by rintro rfl; exact h (by rw [ZMod.val_zero]; norm_num)
    have := ZMod.val_lt a
    have odd : 2 * a.val ≠ Moulin.P := by unfold Moulin.P; omega
    rw [ZMod.neg_val, if_neg h0]
    omega
theorem sign_mul_sign (b : Bool) : (sign b : Fp) * sign b = 1 := by cases b <;> simp [sign]
theorem sign_injective : Injective fun b => (sign b : Fp) := by
  have h : (1 : Fp) ≠ -1 := fun e => two_ne (by linear_combination e)
  rintro (_ | _) (_ | _) e <;> first | rfl | (simp only [sign] at e; push_cast at e; first | exact absurd e h | exact absurd e.symm h)
theorem total_signs (ι : Type) [Fintype ι] (view : ℕ → Fp) (w : ℕ) : ∃ N w', ∀ F,
    (signs ι).total view w F = N * ∑' e : ι → Bool, F (fun i => (sign (e i) : Fp)) w' := by
  let s := since ι view w
  refine ⟨if ∀ i, s i ≠ 0 ∧ root (s i) * root (s i) = s i then 1 else 0, w + Fintype.card ι, fun F => ?_⟩
  simp only [signs, total_bind, total_fresh, total_mul, total_tell, total_need, total_pure]
  split_ifs with h
  · let laid (e : ι → Bool) : ι → Fp := fun i => sign (e i) * root (s i)
    have h0 (i) : root (s i) ≠ 0 := fun e => (h i).1 (by rw [← (h i).2, e, zero_mul])
    have sq (e) : laid e * laid e = s := funext fun i => by
      show (sign (e i) : Fp) * root (s i) * (sign (e i) * root (s i)) = s i
      rw [mul_mul_mul_comm, sign_mul_sign, one_mul, (h i).2]
    have inj : Injective laid := fun e e' he => funext fun i =>
      sign_injective (mul_right_cancel₀ (h0 i) (congrFun he i))
    rw [one_mul, ← inj.tsum_eq]
    · refine tsum_congr fun e => ?_
      rw [sq, if_pos rfl, if_pos fun i => (h i).1]
      refine congrArg (F · _) (funext fun i => ?_)
      rw [smul_eq_mul, mul_comm, mul_assoc, mul_inv_cancel₀ (h0 i), mul_one]
    · intro a ha
      have e : s = a * a := by_contra fun e => ha (if_neg e)
      refine ⟨fun i => decide (a i = root (s i)), funext fun i => ?_⟩
      have := mul_self_eq_mul_self_iff.1 ((congrFun e i).symm.trans (h i).2.symm)
      show (sign (decide (a i = root (s i))) : Fp) * root (s i) = a i
      by_cases e' : a i = root (s i)
      · rw [decide_eq_true e', e']; simp [sign]
      · rw [decide_eq_false e', this.resolve_left e']; simp [sign]
  · rw [zero_mul, ENNReal.tsum_eq_zero]
    intro a
    split_ifs with e h'
    · exact absurd (fun i => ⟨by rw [show s = _ from e]; exact h' i, by rw [show s = _ from e]; exact (root_spec _).2⟩) h
    all_goals rfl
theorem half_sign (b : Bool) : (2 : Fp)⁻¹ • (1 + (sign b : Fp)) = (b.toNat : Fp) := by
  cases b
  · simp [sign]
  · simp only [sign, if_true, smul_eq_mul, Bool.toNat_true]
    push_cast
    rw [one_add_one_eq_two, inv_mul_cancel₀ two_ne]
theorem total_bits (ι : Type) [Fintype ι] (view : ℕ → Fp) (w : ℕ) : ∃ N w', ∀ F,
    (bits ι).total view w F = N * ∑' e : ι → Bool, F (fun i => ((e i).toNat : Fp)) w' := by
  obtain ⟨N, w', h⟩ := total_signs ι view w
  exact ⟨N, w', fun F => by simp only [bits, total_map, h, half_sign]⟩
end MoulinUnaided.Box
