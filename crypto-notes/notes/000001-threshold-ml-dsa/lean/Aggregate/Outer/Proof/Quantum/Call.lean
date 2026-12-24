import Aggregate.Outer.Proof.Quantum.Defs
import Quantum.Proof.Compressed.LiftCall
open Compressed

open Classical Finset
open scoped ComplexConjugate

namespace Aggregate.Iop.Oracle.Flow

variable {C V B B' W L : Type} [Fintype C] [Fintype V] [Fintype B] [Fintype B'] [Fintype W]

theorem drop_term (P P' τ w cost a b x : ℝ) (hτ : 0 < τ) (h1 : P' ≤ P - τ) (h2 : P ≤ w)
    (h3 : -w ≤ P') (h4 : w * (w - τ) / τ ≤ cost) (h5 : 0 ≤ cost) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (t1 : a ≤ b + x) (t2 : b ≤ a + x) : P' * a ^ 2 - P * b ^ 2 ≤ cost * x ^ 2 := by
  rw [div_le_iff₀ hτ] at h4
  have hc : 0 ≤ cost * x ^ 2 := by positivity
  rcases le_total P 0 with hP | hP
  · have a2 : b ^ 2 ≤ (a + x) ^ 2 := pow_le_pow_left₀ hb t2 2
    have a3 : -P * (-P + τ) ≤ cost * τ := by nlinarith
    have a4 : τ * ((P - τ) * a ^ 2 - P * (a + x) ^ 2) ≤ -P * (-P + τ) * x ^ 2 := by
      nlinarith [sq_nonneg (τ * a + P * x)]
    have a5 : τ * (P' * a ^ 2 - P * b ^ 2) ≤ τ * (cost * x ^ 2) := by
      have : P' * a ^ 2 - P * b ^ 2 ≤ (P - τ) * a ^ 2 - P * (a + x) ^ 2 := by
        nlinarith [sq_nonneg a]
      nlinarith [sq_nonneg x]
    exact le_of_mul_le_mul_left a5 hτ
  · rcases le_total P τ with hPτ | hPτ
    · nlinarith [sq_nonneg a, sq_nonneg b]
    · have a2 : a ^ 2 ≤ (b + x) ^ 2 := pow_le_pow_left₀ ha t1 2
      have a3 : P * (P - τ) ≤ cost * τ := by nlinarith
      have a4 : τ * ((P - τ) * (b + x) ^ 2 - P * b ^ 2) ≤ P * (P - τ) * x ^ 2 := by
        nlinarith [sq_nonneg (τ * b - (P - τ) * x)]
      have a5 : τ * (P' * a ^ 2 - P * b ^ 2) ≤ τ * (cost * x ^ 2) := by
        have : P' * a ^ 2 - P * b ^ 2 ≤ (P - τ) * (b + x) ^ 2 - P * b ^ 2 := by
          nlinarith [sq_nonneg a]
        nlinarith [sq_nonneg x]
      exact le_of_mul_le_mul_left a5 hτ

theorem call_cell [Nonempty V] (f : V → ℂ) (o : ℝ) (p p' cost : V → ℝ) (Rm : Set V) (w r c : ℝ)
    (hw : 0 ≤ o ∧ o ≤ w) (hp : ∀ u, 0 ≤ p u ∧ p u ≤ w) (hp' : ∀ u, 0 ≤ p' u) (hr : 0 ≤ r)
    (hRm : (chance Rm : ℝ) ≤ r ^ 2) (hc0 : ∀ u, 0 ≤ cost u)
    (hc : (∑ u, cost u) / Fintype.card V ≤ c)
    (hu : ∀ u, (p' u ≤ o ∧ o ≤ p u) ∨ (u ∈ Rm ∧ p' u ≤ p u ∧ 1 ≤ o) ∨
      ∃ τ > 0, p' u ≤ p u - τ ∧ w * (w - τ) / τ ≤ cost u)
    (al : ℂ) (xi : V → ℂ) (hal : al = (∑ u, f u) / (√(Fintype.card V) : ℝ))
    (hxi : ∀ u, xi u = f u - (∑ u, f u) / Fintype.card V) :
    ∑ u, p' u * ‖f u‖ ^ 2 ≤ o * ‖al‖ ^ 2 + ∑ u, p u * ‖xi u‖ ^ 2 + (c + w * r ^ 2) * ‖al‖ ^ 2 +
      2 * w * r * (√o * ‖al‖) * √(∑ u, ‖xi u‖ ^ 2) := by
  have hM : (0 : ℝ) < Fintype.card V := card_pos'
  have hM' : (Fintype.card V : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hw0 : 0 ≤ w := hw.1.trans hw.2
  set m : ℂ := (∑ u, f u) / Fintype.card V with hm
  have s1 : ∑ u, f u = Fintype.card V * m := by rw [hm]; field_simp
  have ea : ‖al‖ = √(Fintype.card V) * ‖m‖ := by
    rw [hal, s1, norm_div, norm_mul, Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_div_right_comm, Real.div_sqrt]
  have ea2 : ‖al‖ ^ 2 = Fintype.card V * ‖m‖ ^ 2 := by rw [ea, mul_pow, Real.sq_sqrt hM.le]
  have ex : ∀ u, ‖f u‖ ^ 2 = ‖m‖ ^ 2 + 2 * (conj m * xi u).re + ‖xi u‖ ^ 2 := by
    intro u
    simp only [hxi, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have sx : ∑ u, xi u = 0 := by simp [hxi, s1]
  have en : ∑ u, ‖f u‖ ^ 2 = ‖al‖ ^ 2 + ∑ u, ‖xi u‖ ^ 2 := by
    simp only [ex, sum_add_distrib, ← mul_sum, ← Complex.re_sum, sx, ea2]
    simp
  let I : V → ℝ := fun u => if u ∈ Rm then 1 else 0
  have term : ∀ u, (p' u - o) * ‖f u‖ ^ 2 - (p u - o) * ‖xi u‖ ^ 2 ≤
      cost u * ‖m‖ ^ 2 + w * ‖m‖ ^ 2 * I u + 2 * w * √o * ‖m‖ * (I u * ‖xi u‖) := by
    intro u
    have i0 : 0 ≤ I u := by simp only [I]; split_ifs <;> norm_num
    have n1 : 0 ≤ cost u * ‖m‖ ^ 2 := mul_nonneg (hc0 u) (sq_nonneg _)
    have n2 : 0 ≤ w * ‖m‖ ^ 2 * I u := by positivity
    have n3 : 0 ≤ 2 * w * √o * ‖m‖ * (I u * ‖xi u‖) := by positivity
    rcases hu u with ⟨a1, a2⟩ | ⟨a1, a2, a3⟩ | ⟨τ, a1, a2, a3⟩
    · nlinarith [sq_nonneg ‖f u‖, sq_nonneg ‖xi u‖]
    · have i1 : I u = 1 := if_pos a1
      have b1 : |(conj m * xi u).re| ≤ ‖m‖ * ‖xi u‖ :=
        (Complex.abs_re_le_norm _).trans (by simp)
      have b2 : |p u - o| ≤ w := abs_le.mpr ⟨by linarith [(hp u).1], by linarith [(hp u).2]⟩
      have b3 : (p u - o) * (conj m * xi u).re ≤ w * (‖m‖ * ‖xi u‖) :=
        (le_abs_self _).trans (by rw [abs_mul]; gcongr)
      have b4 : 1 ≤ √o := Real.one_le_sqrt.mpr a3
      have b5 : w * (‖m‖ * ‖xi u‖) ≤ w * (‖m‖ * ‖xi u‖) * √o :=
        le_mul_of_one_le_right (by positivity) b4
      have b6 : (p' u - o) * ‖f u‖ ^ 2 ≤ (p u - o) * ‖f u‖ ^ 2 := by gcongr
      have b7 : (p u - o) * ‖m‖ ^ 2 ≤ w * ‖m‖ ^ 2 := by gcongr; linarith [(hp u).2]
      rw [i1]
      rw [ex u] at b6 ⊢
      nlinarith
    · have := drop_term (p u - o) (p' u - o) τ w (cost u) ‖f u‖ ‖xi u‖ ‖m‖ a1 (by linarith)
        (by linarith [(hp u).2]) (by linarith [hp' u]) a3 (hc0 u) (norm_nonneg _) (norm_nonneg _)
        (by rw [hxi]; exact norm_le_norm_sub_add _ _)
        (by rw [hxi]; exact norm_sub_le _ _)
      linarith
  have tot := sum_le_sum fun u (_ : u ∈ univ) => term u
  simp only [sub_mul, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, en] at tot
  rw [chance_eq, div_le_iff₀ hM] at hRm
  rw [div_le_iff₀ hM] at hc
  have c1 : (∑ u, cost u) * ‖m‖ ^ 2 ≤ c * ‖al‖ ^ 2 := by
    rw [ea2, ← mul_assoc]; gcongr
  have c2 : w * ‖m‖ ^ 2 * ∑ u, I u ≤ w * r ^ 2 * ‖al‖ ^ 2 := by
    refine (mul_le_mul_of_nonneg_left hRm (by positivity)).trans (le_of_eq ?_)
    rw [ea2]; ring
  have c3 : ∑ u, I u * ‖xi u‖ ≤ r * √(Fintype.card V) * √(∑ u, ‖xi u‖ ^ 2) := by
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
    gcongr
    rw [← Real.sqrt_sq hr, ← Real.sqrt_mul (sq_nonneg _)]
    refine Real.sqrt_le_sqrt (le_trans (le_of_eq ?_) hRm)
    exact sum_congr rfl fun u _ => by simp [I]
  have c4 := mul_le_mul_of_nonneg_left c3 (show 0 ≤ 2 * w * √o * ‖m‖ by positivity)
  have c5 : 2 * w * √o * ‖m‖ * (r * √(Fintype.card V) * √(∑ u, ‖xi u‖ ^ 2)) =
      2 * w * r * (√o * ‖al‖) * √(∑ u, ‖xi u‖ ^ 2) := by rw [ea]; ring
  linarith

theorem call_pot [Nonempty V] (om : DB C V → ℝ) (om' : V → DB C V → ℝ) (Rc : DB C V) (j : C)
    (q : ℕ) (w r c : ℝ) (hj : Rc j = none) (h0 : ∀ D, 0 ≤ om D ∧ om D ≤ w)
    (h0' : ∀ v D, 0 ≤ om' v D)
    (hr : 0 ≤ r) (hc : 0 ≤ c) (hok : CallOk om om' Rc j q w r c) (Ψ : B → (C → V) → ℂ)
    (hA : Agrees Rc Ψ) (hT : Thin Rc q Ψ) :
    √(∑ v, pot (om' v) (Rc.put j v) (cut j v Ψ)) ≤
      √(pot om Rc Ψ + (c + w * r ^ 2) * nrm Ψ) + w * r * √(∑ b, rough j (Ψ b)) := by
  have hw : 0 ≤ w := (h0 Rc).1.trans (h0 Rc).2
  have hθ : angle Rc j = Real.pi / 2 := by simp [angle, hj]
  have hput : ∀ (E : DB C V) u, E.put j u j = some u := fun E u => by simp [DB.put]
  let φ : B → DB C V → ℂ := fun b => comp (angle Rc) (Ψ b)
  let f : B → DB C V → V → ℂ := fun b E u => comp (Function.update (angle Rc) j 0) (Ψ b) (E.put j u)
  have hal : ∀ b E, E j = none → φ b E = (∑ u, f b E u) / (√(Fintype.card V) : ℝ) := by
    intro b E hE
    have := comp_split (angle Rc) (Ψ b) E j none
    rw [← hE, Function.update_eq_self, hE] at this
    simp only [φ, f, this, hθ, cell, Real.sin_pi_div_two, sum_div]
    exact sum_congr rfl fun u _ => by push_cast; ring
  have hxi : ∀ b (E : DB C V) u, φ b (E.put j u) = f b E u - (∑ u, f b E u) / Fintype.card V := by
    intro b E u
    have := comp_split (angle Rc) (Ψ b) E j (some u)
    simp only [φ, f, DB.put, this, hθ, cell, Real.cos_pi_div_two, sum_div] at this ⊢
    push_cast
    simp only [sub_mul, sum_sub_distrib, apply_ite Complex.ofReal]
    congr 1
    · simp
    · exact sum_congr rfl fun u _ => by ring
  have after : ∑ v, pot (om' v) (Rc.put j v) (cut j v Ψ) =
      ∑ b, ∑ E : DB C V, if E j = none then ∑ u, om' u (E.put j u) * ‖f b E u‖ ^ 2 else 0 := by
    simp only [pot, rho, mul_sum, angle_put]
    rw [sum_comm]
    simp only [sum_comm (s := (univ : Finset V)) (t := (univ : Finset B))]
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_split j]
    refine sum_congr rfl fun E _ => ?_
    have cc := fun v D => comp_cut (Function.update (angle Rc) j 0) (Ψ b) j v (by simp) D
    split_ifs with hE
    · simp only [show ∀ v, cut j v Ψ b = fun h => if h j = v then Ψ b h else 0 from fun _ => rfl,
        cc, hE, hput]
      simp only [reduceCtorEq, if_false, norm_zero, Option.some.injEq]
      rw [sum_eq_zero (fun _ _ => by simp), zero_add]
      refine sum_congr rfl fun u _ => ?_
      rw [sum_eq_single u (fun v _ hv => by simp [Ne.symm hv]) (by simp)]
      simp [f]
    · rfl
  have before : pot om Rc Ψ = ∑ b, ∑ E : DB C V, if E j = none then
      om E * ‖φ b E‖ ^ 2 + ∑ u, om (E.put j u) * ‖φ b (E.put j u)‖ ^ 2 else 0 := by
    simp only [pot, rho, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun b _ => sum_split j _
  let x : B × DB C V → ℝ := fun p => if p.2 j = none then om p.2 * ‖φ p.1 p.2‖ ^ 2 else 0
  let y : B × DB C V → ℝ := fun p => if p.2 j = none then ∑ u, ‖φ p.1 (p.2.put j u)‖ ^ 2 else 0
  have x0 : ∀ p, 0 ≤ x p := fun p => by
    simp only [x]; split_ifs
    · exact mul_nonneg (h0 _).1 (sq_nonneg _)
    · exact le_rfl
  have y0 : ∀ p, 0 ≤ y p := fun p => by simp only [y]; split_ifs <;> positivity
  have one : ∀ b (E : DB C V),
      (if E j = none then ∑ u, om' u (E.put j u) * ‖f b E u‖ ^ 2 else 0) ≤
      (if E j = none then om E * ‖φ b E‖ ^ 2 + ∑ u, om (E.put j u) * ‖φ b (E.put j u)‖ ^ 2 else 0) +
        (c + w * r ^ 2) * ‖φ b E‖ ^ 2 + 2 * w * r * (√(x (b, E)) * √(y (b, E))) := by
    intro b E
    by_cases hE : E j = none
    · simp only [x, y, hE, if_true]
      by_cases hz : ∀ u, f b E u = 0
      · simp [hz, hal b E hE, hxi]
      · obtain ⟨u0, hu0⟩ := not_forall.mp hz
        obtain ⟨D, d1, d2⟩ := comp_support (angle Rc) _ {j}
          (fun c hc => by rw [Function.update_of_ne (by simpa using hc)]) _ _ hu0
        have d3 : ∀ c, c ≠ j → D c = E c := fun c hc => by
          rw [d2 c (by simpa using hc), DB.put, Function.update_of_ne hc]
        have hW : Rc.Within E := fun c u hc => by
          rw [← d3 c (by rintro rfl; simp [hj] at hc)]
          refine within_of_rho hA D (fun h => d1 ?_) c u hc
          simpa using (sum_eq_zero_iff_of_nonneg fun b _ => by positivity).mp h b (mem_univ b)
        have hL : Loose Rc E q := by
          refine le_trans (Set.encard_le_encard fun c hc => ?_) (hT.at b D d1)
          exact ⟨by rw [d3 c (by rintro rfl; exact hc.1 hE)]; exact hc.1, hc.2⟩
        obtain ⟨Rm, cost, k1, k2, k3, k4⟩ := hok E hE hW hL
        refine (call_cell (f b E) (om E) (fun u => om (E.put j u)) (fun u => om' u (E.put j u)) cost
          Rm w r c (h0 E) (fun u => h0 _) (fun u => h0' _ _) hr k1 k2 k3 k4 _ _ (hal b E hE)
          (hxi b E)).trans (le_of_eq ?_)
        rw [Real.sqrt_mul (h0 E).1, Real.sqrt_sq (norm_nonneg _)]
        ring
    · simp only [hE, if_false]; positivity
  have cs := Real.sum_sqrt_mul_sqrt_le univ x0 y0
  have xle : ∑ p, x p ≤ pot om Rc Ψ := by
    rw [before, Fintype.sum_prod_type]
    refine sum_le_sum fun b _ => sum_le_sum fun E _ => ?_
    simp only [x]
    split_ifs
    · exact le_add_of_nonneg_right (sum_nonneg fun u _ => mul_nonneg (h0 _).1 (sq_nonneg _))
    · exact le_rfl
  have yle : ∑ p, y p ≤ ∑ b, rough j (Ψ b) := by
    rw [Fintype.sum_prod_type]
    exact sum_le_sum fun b _ => held_le (angle Rc) (Ψ b) j hθ
  have nφ : ∑ b, ∑ E, ‖φ b E‖ ^ 2 = nrm Ψ := sum_congr rfl fun b _ => comp_iso _ _
  have tot := sum_le_sum fun b (_ : b ∈ univ) => sum_le_sum fun E (_ : E ∈ univ) => one b E
  simp only [sum_add_distrib, ← mul_sum, nφ] at tot
  rw [← after, ← before, ← Fintype.sum_prod_type' (fun b E => √(x (b, E)) * √(y (b, E)))] at tot
  have hn : 0 ≤ (c + w * r ^ 2) * nrm Ψ := mul_nonneg (by positivity) (by unfold nrm; positivity)
  have hp : 0 ≤ pot om Rc Ψ := (sum_nonneg fun p _ => x0 p).trans xle
  have cs2 : √(∑ p, x p) * √(∑ p, y p) ≤
      √(pot om Rc Ψ + (c + w * r ^ 2) * nrm Ψ) * √(∑ b, rough j (Ψ b)) := by
    gcongr; linarith
  have cs3 := mul_le_mul_of_nonneg_left (cs.trans cs2) (show 0 ≤ 2 * w * r by positivity)
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  nlinarith [Real.sq_sqrt (add_nonneg hp hn), sq_nonneg (w * r * √(∑ b, rough j (Ψ b)))]

end Aggregate.Iop.Oracle.Flow
