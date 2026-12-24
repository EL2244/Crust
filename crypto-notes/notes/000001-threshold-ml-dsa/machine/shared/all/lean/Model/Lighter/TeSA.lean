import Model.Lighter.TeDef
/-! Convexity of exp, slopes of ln cosh, vertices, and means of products of envelopes. -/
namespace Lighter.TeS
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm Rej
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos' avg avgVec)
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo prodTo expPow vecE sumVec sumSub

theorem exp_convex {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (a b : ℝ) : exp ((1 - t) * a + t * b) ≤ (1 - t) * exp a + t * exp b := by
  have p := exp_pos ((1 - t) * a + t * b)
  have e1 : exp a = exp ((1 - t) * a + t * b) * exp (t * (a - b)) := by rw [← exp_add]; congr 1; grind
  have e2 : exp b = exp ((1 - t) * a + t * b) * exp ((1 - t) * (b - a)) := by rw [← exp_add]; congr 1; grind
  have l1 := mul_le_left (c := 1 - t) (by grind) (add_one_le_exp (t * (a - b)))
  have l2 := mul_le_left h0 (add_one_le_exp ((1 - t) * (b - a)))
  have l3 : 1 ≤ (1 - t) * exp (t * (a - b)) + t * exp ((1 - t) * (b - a)) := by grind
  have l4 := mul_le_left (Std.le_of_lt p) l3
  rw [e1, e2]; grind

theorem exists_t {a b : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ b) : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ a = t * b := by
  by_cases hb : b = 0
  · exact ⟨0, Std.le_refl _, by grind, by grind⟩
  · have bp : 0 < b := by grind
    have i := Field.mul_inv_cancel hb
    have ip := Noise.inv_pos' bp
    have l1 := mul_nonneg' h0 (Std.le_of_lt ip)
    have l2 := mul_le_right (Std.le_of_lt ip) h1
    exact ⟨a * b⁻¹, l1, by grind, by grind⟩

theorem cosh_nonneg (u : ℝ) : 0 ≤ cosh u := by
  have := exp_pos u; have := exp_pos (-u); unfold cosh; grind

theorem cosh_slope {u U m : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ U) (h : cosh U ≤ exp (m * U)) : cosh u ≤ exp (m * u) := by
  obtain ⟨t, t0, t1, e⟩ := exists_t h0 h1
  have a := exp_convex t0 t1 0 ((1 - m) * U)
  have b := exp_convex t0 t1 0 (-(1 + m) * U)
  rw [exp_zero] at a b
  have k : exp ((1 - m) * U) + exp (-(1 + m) * U) ≤ 2 := by
    have e1 : exp ((1 - m) * U) = exp U * exp (-(m * U)) := by rw [← exp_add]; congr 1; grind
    have e2 : exp (-(1 + m) * U) = exp (-U) * exp (-(m * U)) := by rw [← exp_add]; congr 1; grind
    have e3 := exp_mul_exp_neg (m * U)
    have l := mul_le_right (Std.le_of_lt (exp_pos (-(m * U)))) h
    unfold cosh at l
    rw [e1, e2]; grind
  have k2 := mul_le_left t0 k
  have e1 : exp u = exp (m * u) * exp ((1 - t) * 0 + t * ((1 - m) * U)) := by rw [← exp_add]; congr 1; rw [e]; grind
  have e2 : exp (-u) = exp (m * u) * exp ((1 - t) * 0 + t * (-(1 + m) * U)) := by rw [← exp_add]; congr 1; rw [e]; grind
  have k3 : exp ((1 - t) * 0 + t * ((1 - m) * U)) + exp ((1 - t) * 0 + t * (-(1 + m) * U)) ≤ 2 := by grind
  have k4 := mul_le_left (Std.le_of_lt (exp_pos (m * u))) k3
  unfold cosh
  rw [e1, e2]; grind

noncomputable def fs (σ : ℝ) (x : Nat) (c : Nat → ℝ) (z u w : ℝ) : ℝ := sumTo (x + 1) fun i => c i * exp (quad σ x i u w z)

theorem seg {σ M z t u w u' w' : ℝ} {x : Nat} {c : Nat → ℝ} (hc : ∀ i, 0 ≤ c i) (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (a : fs σ x c z u w ≤ M) (b : fs σ x c z u' w' ≤ M) {p q : ℝ} (hp : p = (1 - t) * u + t * u') (hq : q = (1 - t) * w + t * w') :
    fs σ x c z p q ≤ M := by
  have k : fs σ x c z p q ≤ (1 - t) * fs σ x c z u w + t * fs σ x c z u' w' := by
    unfold fs
    rw [← sumTo_mul_left, ← sumTo_mul_left, ← sumTo_add]
    refine sumTo_le fun i _ => ?_
    have e : quad σ x i p q z = (1 - t) * quad σ x i u w z + t * quad σ x i u' w' z := by
      rw [hp, hq]; unfold quad; grind
    have l := mul_le_left (hc i) (exp_convex h0 h1 (quad σ x i u w z) (quad σ x i u' w' z))
    rw [e]; grind
  have l1 := mul_le_left (c := 1 - t) (by grind) a
  have l2 := mul_le_left h0 b
  grind

theorem fs_mono {σ z Z u w : ℝ} {x : Nat} {c : Nat → ℝ} (hc : ∀ i, 0 ≤ c i) (hσ : 0 ≤ σ) (hz : z ≤ Z) : fs σ x c z u w ≤ fs σ x c Z u w := by
  refine sumTo_le fun i _ => mul_le_left (hc i) (exp_le_exp ?_)
  have p := mul_nonneg' hσ (mul_nonneg' (Noise.cast_nonneg (K := ℝ) i) (Noise.cast_nonneg (K := ℝ) (x - i)))
  have l := mul_le_left p hz
  unfold quad; grind

theorem vertex {σ B D Z M u w z : ℝ} (x : Nat) (c : Nat → ℝ) (hc : ∀ i, 0 ≤ c i) (hσ : 0 ≤ σ) (hD : 0 ≤ D ∧ D ≤ B)
    (hu : 0 ≤ u ∧ u ≤ B) (hw : 0 ≤ w ∧ w ≤ B) (hd : u - w ≤ D ∧ w - u ≤ D) (hz : z ≤ Z)
    (h : ∀ p ∈ [((0 : ℝ), (0 : ℝ)), (D, 0), (0, D), (B, B - D), (B - D, B), (B, B)],
      sumTo (x + 1) (fun i => c i * exp (quad σ x i p.1 p.2 Z)) ≤ M) : sumTo (x + 1) (fun i => c i * exp (quad σ x i u w z)) ≤ M := by
  have v1 : fs σ x c Z 0 0 ≤ M := h (0, 0) (by simp)
  have v2 : fs σ x c Z D 0 ≤ M := h (D, 0) (by simp)
  have v3 : fs σ x c Z 0 D ≤ M := h (0, D) (by simp)
  have v4 : fs σ x c Z B (B - D) ≤ M := h (B, B - D) (by simp)
  have v5 : fs σ x c Z (B - D) B ≤ M := h (B - D, B) (by simp)
  have v6 : fs σ x c Z B B ≤ M := h (B, B) (by simp)
  refine Std.le_trans (fs_mono (u := u) (w := w) hc hσ hz) ?_
  by_cases e : w ≤ u
  · obtain ⟨t, t0, t1, et⟩ := exists_t (a := u - w) (by grind) hd.1
    obtain ⟨s, s0, s1, es⟩ := exists_t (a := w) (b := B - (u - w)) hw.1 (by grind)
    have a := seg hc t0 t1 v1 v2 (p := u - w) (q := 0) (by grind) (by grind)
    have b := seg hc t0 t1 v6 v4 (p := B) (q := B - (u - w)) (by grind) (by grind)
    exact seg hc s0 s1 a b (by grind) (by grind)
  · obtain ⟨t, t0, t1, et⟩ := exists_t (a := w - u) (by grind) hd.2
    obtain ⟨s, s0, s1, es⟩ := exists_t (a := u) (b := B - (w - u)) hu.1 (by grind)
    have a := seg hc t0 t1 v1 v3 (p := 0) (q := w - u) (by grind) (by grind)
    have b := seg hc t0 t1 v6 v5 (p := B - (w - u)) (q := B) (by grind) (by grind)
    exact seg hc s0 s1 a b (by grind) (by grind)

theorem sum_upd {ι : Type} (n m : Nat) (hm : m < n) (F : Nat → ι → ℝ) (t : Nat → ι) (a : ι) :
    sumTo n (fun j => F j (upd t m a j)) = sumTo n (fun j => F j (t j)) + (F m a - F m (t m)) := by
  rw [← sumTo_single n m (fun j => if j = m then F m a - F m (t m) else 0) hm (fun i _ h => if_neg h) |>.trans (if_pos rfl),
    ← sumTo_add]
  exact sumTo_congr (fun j _ => by
    unfold upd
    by_cases e : j = m
    · rw [if_pos e, if_pos e, e]; grind
    · rw [if_neg e, if_neg e]; grind)

theorem prod_mean {α ι : Type} {E : (α → ℝ) → ℝ} (h : Mean E) (n : Nat) (X : Nat → ι → α → ℝ) (ψ : Nat → ι → ℝ) (z : ι)
    (hψ : ∀ t : Nat → ι, E (fun x => exp (sumTo n (fun j => X j (t j) x))) ≤ exp (sumTo n (fun j => ψ j (t j))))
    (h0 : ∀ j, ψ j z = 0) (h1 : ∀ j x, X j z x = 0) (T : Nat) (c : Nat → ℝ) (hc : ∀ t, 0 ≤ c t) (ex : Nat → ι) {u : ℝ}
    (hq : ∀ j, j < n → sumTo T (fun t => c t * exp (ψ j (ex t))) ≤ u) (m : Nat) (hm : m ≤ n) :
    ∀ t : Nat → ι, (∀ j, j < m → t j = z) →
      E (fun x => prodTo m (fun j => 1 + sumTo T fun r => c r * exp (X j (ex r) x)) * exp (sumTo n (fun j => X j (t j) x)))
        ≤ (1 + u) ^ m * exp (sumTo n (fun j => ψ j (t j))) := by
  induction m with
  | zero =>
    intro t _
    simp only [prodTo_zero, Semiring.one_mul, Semiring.pow_zero]
    exact hψ t
  | succ m ih =>
    intro t ht
    have tm := ht m (by omega)
    have uu : ∀ d : ι, ∀ j, j < m → upd t m d j = z := fun d j hj => by
      unfold upd; rw [if_neg (by omega)]; exact ht j (by omega)
    have i0 := ih (by omega) t (fun j hj => ht j (by omega))
    have e : (fun x => prodTo (m + 1) (fun j => 1 + sumTo T fun r => c r * exp (X j (ex r) x)) * exp (sumTo n (fun j => X j (t j) x)))
        = fun x => prodTo m (fun j => 1 + sumTo T fun r => c r * exp (X j (ex r) x)) * exp (sumTo n (fun j => X j (t j) x))
          + sumTo T fun r' => c r' * (prodTo m (fun j => 1 + sumTo T fun r => c r * exp (X j (ex r) x))
            * exp (sumTo n (fun j => X j (upd t m (ex r') j) x))) := by
      funext x
      rw [prodTo_succ, sumTo_congr (n := T) (f := fun r' => c r' * (prodTo m (fun j => 1 + sumTo T fun r => c r * exp (X j (ex r) x))
            * exp (sumTo n (fun j => X j (upd t m (ex r') j) x))))
        (g := fun r' => (prodTo m (fun j => 1 + sumTo T fun r => c r * exp (X j (ex r) x)) * exp (sumTo n (fun j => X j (t j) x)))
          * (c r' * exp (X m (ex r') x))) (fun r' _ => by
            rw [sum_upd n m (by omega) (fun j d => X j d x), tm, h1, exp_add, show X m (ex r') x - 0 = X m (ex r') x by grind]; grind),
        sumTo_mul_left]
      grind
    have k := hq m (by omega)
    have u0 : 0 ≤ sumTo T (fun t => c t * exp (ψ m (ex t))) := sumTo_nonneg fun r _ => mul_nonneg' (hc r) (Std.le_of_lt (exp_pos _))
    have w := mul_nonneg' (pow_nonneg' (a := 1 + u) (by grind) m) (Std.le_of_lt (exp_pos (sumTo n (fun j => ψ j (t j)))))
    have k2 := mul_le_left w k
    have i1 : sumTo T (fun r' => E fun x => c r' * (prodTo m (fun j => 1 + sumTo T fun r => c r * exp (X j (ex r) x))
            * exp (sumTo n (fun j => X j (upd t m (ex r') j) x))))
        ≤ sumTo T fun r' => ((1 + u) ^ m * exp (sumTo n (fun j => ψ j (t j)))) * (c r' * exp (ψ m (ex r'))) :=
      sumTo_le fun r' _ => by
        have l := mul_le_left (hc r') (ih (by omega) (upd t m (ex r')) (uu (ex r')))
        rw [sum_upd n m (by omega) ψ, tm, h0, exp_add, show ψ m (ex r') - 0 = ψ m (ex r') by grind] at l
        rw [h.smul]; grind
    rw [sumTo_mul_left] at i1
    rw [e, h.add, h.sumTo, Semiring.pow_succ]
    grind

/-- A quadratic form in two integers. -/
theorem form_le {A B C c : ℝ} (hA : A ≤ c) (hB : B ≤ c) (hC : 2 * C ≤ A + B ∧ -(A + B) ≤ 2 * C) (hc : 0 ≤ c) {x : Nat} (e : Int × Int)
    (he : e.1.natAbs + e.2.natAbs ≤ x) : (e.1 : ℝ) * e.1 * A + (e.2 : ℝ) * e.2 * B + 2 * ((e.1 : ℝ) * e.2) * C ≤ (x : ℝ) * x * c := by
  have ab1 : ∀ a : Int, (a : ℝ) = (a.natAbs : ℝ) ∨ (a : ℝ) = -(a.natAbs : ℝ) := fun a => by
    rcases Int.natAbs_eq a with h | h
    · left; conv => lhs; rw [h]
      exact Ring.intCast_natCast _
    · right; conv => lhs; rw [h]
      rw [Ring.intCast_neg, Ring.intCast_natCast]
  have hx : (e.1.natAbs : ℝ) + (e.2.natAbs : ℝ) ≤ (x : ℝ) := by rw [← Noise.cast_add]; exact Noise.cast_le he
  have a0 := Noise.cast_nonneg (K := ℝ) e.1.natAbs
  have b0 := Noise.cast_nonneg (K := ℝ) e.2.natAbs
  have l1 := mul_le_left (sq_nn (e.1.natAbs : ℝ)) hA
  have l2 := mul_le_left (sq_nn (e.2.natAbs : ℝ)) hB
  have l3 := mul_le_left (mul_nonneg' a0 b0) (show 2 * C ≤ 2 * c by grind)
  have l4 := mul_le_left (mul_nonneg' a0 b0) (show -(2 * C) ≤ 2 * c by grind)
  have l5 := mul_le_right hc (Noise.mul_le_mul4 (by grind) hx (by grind) hx)
  rcases ab1 e.1 with p | p <;> rcases ab1 e.2 with q | q <;> rw [p, q] <;> grind
end Lighter.TeS
