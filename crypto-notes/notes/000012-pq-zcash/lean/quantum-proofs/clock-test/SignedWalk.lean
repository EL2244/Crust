import Mathlib
import TimeFrameBounds
/-! The test as a walk on two projectors: Jordan's lemma, and the projectors A and B of the clock. -/
open Finset Real
open scoped RealInnerProductSpace
noncomputable section
namespace RealClock
variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- W = (1 − 2A)(2B − 1). -/
def walk (A B : F →ₗ[ℝ] F) : F →ₗ[ℝ] F := (1 - (2:ℝ) • A) * ((2:ℝ) • B - 1)
/-- The weight with which the counter of the signed walk of length L − 1 has left the uniform state.  With the counter
at n the walk applies W^(2n − L + 1); the common factor W^(1 − L) is unitary and is left out. -/
def walkAccept (A B : F →ₗ[ℝ] F) (L : ℕ) (x : F) : ℝ := ‖x‖^2 - ‖(L:ℝ)⁻¹ • ∑ n ∈ range L, (walk A B ^ (2*n)) x‖^2

theorem plane {A B : F →ₗ[ℝ] F} (hA : Proj A) {b : F} {θ : ℝ} (hb : B b = b) (e : B (A b) = sin θ^2 • b) (n : ℕ) :
    ∃ p s : ℝ, (walk A B ^ n) b = p • (b - A b) + s • A b ∧ p * cos θ = cos ((1 - 2*n) * θ) ∧ s * sin θ = sin ((1 - 2*n) * θ) := by
  induction n with
  | zero => exact ⟨1, 1, by simp, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨p, s, a, c, d⟩ := ih
    refine ⟨(1 - 2 * sin θ^2) * p + 2 * sin θ^2 * s, -2 * (1 - sin θ^2) * p + (1 - 2 * sin θ^2) * s, ?_, ?_, ?_⟩
    · rw [pow_succ', Module.End.mul_apply, a]
      simp only [walk, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_add,
        map_sub, map_smul, hb, e, hA.idem]
      module
    · rw [show (1 - 2 * ((n + 1 : ℕ) : ℝ)) * θ = (1 - 2*n) * θ - 2 * θ by push_cast; ring, cos_sub, ← c, ← d, cos_two_mul,
        sin_two_mul]
      linear_combination (-2 * p * cos θ) * sin_sq_add_cos_sq θ
    · rw [show (1 - 2 * ((n + 1 : ℕ) : ℝ)) * θ = (1 - 2*n) * θ - 2 * θ by push_cast; ring, sin_sub, ← c, ← d, cos_two_mul,
        sin_two_mul]
      linear_combination (2 * p * sin θ - 2 * s * sin θ) * sin_sq_add_cos_sq θ
theorem a_trig (L : ℕ) (θ : ℝ) : 1 - Short.a L θ = ((L:ℝ)⁻¹ * ∑ n ∈ range L, cos ((1 - 2 * (2*n : ℕ)) * θ))^2
    + ((L:ℝ)⁻¹ * ∑ n ∈ range L, sin ((1 - 2 * (2*n : ℕ)) * θ))^2 := by
  have k : ∀ n : ℕ, Complex.exp (4 * n * θ * Complex.I)
      = Complex.exp (θ * Complex.I) * Complex.exp ((-((1 - 2 * (2*n : ℕ)) * θ) : ℝ) * Complex.I) := fun n => by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [Short.a, sub_sub_cancel, norm_div, div_pow]
  simp only [k, ← mul_sum, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.sq_norm, Complex.normSq_apply,
    Complex.re_sum, Complex.im_sum, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, cos_neg, sin_neg,
    sum_neg_distrib, Complex.natCast_re, Complex.natCast_im]
  generalize ∑ n ∈ range L, cos ((1 - 2 * (2*n : ℕ)) * θ) = x
  generalize ∑ n ∈ range L, sin ((1 - 2 * (2*n : ℕ)) * θ) = y
  by_cases z : (L:ℝ) = 0
  · simp [z]
  · field_simp; ring
variable {κ : Type*} [Fintype κ] [DecidableEq κ] {T : ℕ}
/-- Lemma 2 for a form h on lists that A and B realize through the isometry α. -/
theorem walk_spec {A B : F →ₗ[ℝ] F} (hA : Proj A) (hB : Proj B) (α : (ℕ → E) →ₗ[ℝ] F) {h : (ℕ → E) → ℝ}
    (iso : ∀ ψ χ, ⟪α ψ, α χ⟫ = ip T ψ χ) (fix : ∀ ψ, B (α ψ) = α ψ) (rng : ∀ y, ∃ ψ, B y = α ψ)
    (form : ∀ ψ, ‖A (α ψ)‖^2 = h ψ) {ε : κ → ℕ → E} {θ : κ → ℝ} (s : Spec T h ε θ) (L : ℕ) (ψ : ℕ → E) :
    walkAccept A B L (α ψ) = ∑ k, Short.a L (θ k) * ip T (ε k) ψ^2 := by
  have add : ∀ k ψ χ, ip T (ε k) (ψ + χ) = ip T (ε k) ψ + ip T (ε k) χ := fun k ψ χ => by
    simp only [← iso, map_add, inner_add_right]
  have o : ∀ k l, ⟪α (ε k), α (ε l)⟫ = if k = l then 1 else 0 := fun k l => by rw [iso, s.orth]
  have exp : ∀ ψ, α ψ = ∑ k, ip T (ε k) ψ • α (ε k) := fun ψ => by
    rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ), inner_sub_left, inner_sub_right, inner_sub_right, iso, s.full,
      real_inner_comm (α ψ)]
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, o, conj_trivial, mul_ite, mul_one, mul_zero,
      sum_ite_eq', mem_univ, if_true, real_inner_comm (α (ε _)) (α ψ), iso, ← sq, sub_self]
  have pol : ∀ k l, ⟪A (α (ε k)), A (α (ε l))⟫ = if k = l then sin (θ k)^2 else 0 := fun k l => by
    have := form (ε k + ε l)
    rw [map_add, map_add, norm_add_sq_real, form, form, s.val, s.val, s.diag] at this
    simp only [add, s.orth, add_sq, mul_add, sum_add_distrib, ite_pow, one_pow, mul_ite, mul_one, mul_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_ite_eq', mem_univ, if_true] at this
    split_ifs at this ⊢ with c d d
    · subst c; linarith
    · exact absurd c.symm d
    · exact absurd d.symm c
    · linarith
  have pol' : ∀ k l, ⟪α (ε k), A (α (ε l))⟫ = if k = l then sin (θ k)^2 else 0 := fun k l => by
    rw [← pol, hA.sym, hA.idem]
  have eig : ∀ k, B (A (α (ε k))) = sin (θ k)^2 • α (ε k) := fun k => by
    obtain ⟨χ, c⟩ := rng (A (α (ε k)))
    rw [c, exp χ, sum_eq_single k (fun l _ ne => by rw [← iso, ← c, ← hB.sym, fix, pol', if_neg ne, zero_smul]) (by simp),
      ← iso, ← c, ← hB.sym, fix, pol', if_pos rfl]
  choose p q a c d using fun k n => plane hA (fix (ε k)) (eig k) n
  have e : (L:ℝ)⁻¹ • ∑ n ∈ range L, (walk A B ^ (2*n)) (α ψ) = ∑ k, ip T (ε k) ψ •
      (((L:ℝ)⁻¹ * ∑ n ∈ range L, p k (2*n)) • (α (ε k) - A (α (ε k))) + ((L:ℝ)⁻¹ * ∑ n ∈ range L, q k (2*n)) • A (α (ε k))) := by
    rw [exp ψ]
    simp only [map_sum, map_smul, a]
    rw [sum_comm, smul_sum]
    refine sum_congr rfl fun k _ => ?_
    simp only [← smul_sum, sum_add_distrib, ← sum_smul]
    module
  rw [walkAccept, e, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, iso, s.full, sum_inner, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [inner_sum, sum_eq_single k (fun l _ ne => ?_) (by simp)]
  · have := a_trig L (θ k)
    simp only [← c k, ← d k, ← sum_mul] at this
    simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, o, pol,
      pol', hA.sym (α (ε k)) (α (ε k)), if_true, conj_trivial]
    rw [show Short.a L (θ k) = 1 - (1 - Short.a L (θ k)) by ring, this]
    linear_combination (ip T (ε k) ψ^2 * ((L:ℝ)⁻¹ * ∑ n ∈ range L, p k (2*n))^2) * sin_sq_add_cos_sq (θ k)
  · simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, o, pol,
      pol', hA.sym (α (ε k)) (α (ε l)), if_neg ne.symm, conj_trivial]
    simp

/-- Σ_i j_i R_i d_i is a projector if the j_i are orthogonal isometries with adjoints d_i. -/
theorem proj_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (j : ι → G →ₗ[ℝ] F) (d : ι → F →ₗ[ℝ] G) (R : ι → G →ₗ[ℝ] G)
    (adj : ∀ i ∈ s, ∀ x y, ⟪j i x, y⟫ = ⟪x, d i y⟫) (o : ∀ i ∈ s, ∀ k ∈ s, ∀ x, d i (j k x) = if i = k then x else 0)
    (hR : ∀ i, Proj (R i)) : Proj (∑ i ∈ s, j i ∘ₗ R i ∘ₗ d i) ∧
      ∀ y, ‖(∑ i ∈ s, j i ∘ₗ R i ∘ₗ d i) y‖^2 = ∑ i ∈ s, ‖R i (d i y)‖^2 := by
  have p : Proj (∑ i ∈ s, j i ∘ₗ R i ∘ₗ d i) := ⟨fun x y => by
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, sum_inner, inner_sum]
    exact sum_congr rfl fun i hi => by rw [adj i hi, (hR i).sym, real_inner_comm _ x, adj i hi, real_inner_comm], fun x => by
    simp only [LinearMap.sum_apply, LinearMap.comp_apply]
    refine sum_congr rfl fun i hi => ?_
    rw [map_sum, sum_eq_single_of_mem i hi fun k hk ne => by rw [o i hi k hk, if_neg ne.symm], o i hi i hi, if_pos rfl,
      (hR i).idem]⟩
  refine ⟨p, fun y => ?_⟩
  rw [← p.sq]
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, inner_sum]
  exact sum_congr rfl fun i hi => by rw [real_inner_comm, adj i hi, real_inner_comm, (hR i).sq]
theorem Proj.one : Proj (1 : E →ₗ[ℝ] E) := ⟨fun _ _ => rfl, fun _ => rfl⟩
theorem Proj.zero : Proj (0 : E →ₗ[ℝ] E) := ⟨fun _ _ => by simp, fun _ => rfl⟩
theorem Proj.compl {P : E →ₗ[ℝ] E} (h : Proj P) : Proj (1 - P) :=
  ⟨fun x y => by simp [inner_sub_left, inner_sub_right, h.sym], fun x => by simp [h.idem]⟩

/-- A register with basis ι beside E. -/
abbrev Reg (ι : Type*) (E : Type*) := PiLp 2 fun _ : ι => E
/-- ⟨i| and |i⟩. -/
def bra {ι : Type*} [Fintype ι] (i : ι) : Reg ι E →ₗ[ℝ] E := PiLp.projₗ 2 (fun _ : ι => E) i
def ket {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) : E →ₗ[ℝ] Reg ι E :=
  (WithLp.linearEquiv 2 ℝ (ι → E)).symm.toLinearMap ∘ₗ LinearMap.single ℝ (fun _ => E) i
theorem bra_ket {ι : Type*} [Fintype ι] [DecidableEq ι] (i k : ι) (x : E) : bra i (ket k x) = if i = k then x else 0 := by
  simp [bra, ket, Pi.single_apply]
theorem ket_adj {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (x : E) (y : Reg ι E) : ⟪ket i x, y⟫ = ⟪x, bra i y⟫ := by
  rw [PiLp.inner_apply, sum_eq_single i (fun k _ ne => by simp [ket, Pi.single_apply, ne]) (by simp)]
  simp [ket, bra]
/-- The time t on the clock. -/
def tm (T t : ℕ) : Fin (T+1) := Fin.ofNat (T+1) t
theorem tm_eq {s t : ℕ} (hs : s ≤ T) (ht : t ≤ T) : tm T s = tm T t ↔ s = t := by
  simp [tm, Fin.ext_iff, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hs), Nat.mod_eq_of_lt (Nat.lt_succ_of_le ht)]
/-- Π⁰ and Π¹: the edges (t, t+1) with t of parity c, and losing at time T if T has parity c. -/
def edges (T c : ℕ) (Pi : E →ₗ[ℝ] E) : Reg (Fin (T+1)) E →ₗ[ℝ] Reg (Fin (T+1)) E :=
  ∑ t ∈ (range (T+1)).filter (· % 2 = c),
    (if t < T then (√2)⁻¹ • (ket (tm T (t+1)) - ket (tm T t)) else ket (tm T T)) ∘ₗ (if t < T then 1 else 1 - Pi) ∘ₗ
      if t < T then (√2)⁻¹ • (bra (tm T (t+1)) - bra (tm T t)) else bra (tm T T)
/-- Π^g: the cell is uniform on valid answers at a marked time. -/
def marks (T : ℕ) (M : Finset ℕ) (P' : ℕ → E →ₗ[ℝ] E) : Reg (Fin (T+1)) E →ₗ[ℝ] Reg (Fin (T+1)) E :=
  ∑ t ∈ M, ket (tm T t) ∘ₗ P' t ∘ₗ bra (tm T t)
/-- A applies Π⁰, Π¹, Π^g or 0 according to the class. -/
def clockA (T : ℕ) (M : Finset ℕ) (Pi : E →ₗ[ℝ] E) (P' : ℕ → E →ₗ[ℝ] E) :
    Reg (Fin 4) (Reg (Fin (T+1)) E) →ₗ[ℝ] Reg (Fin 4) (Reg (Fin (T+1)) E) :=
  ∑ c, ket c ∘ₗ ![edges T 0 Pi, edges T 1 Pi, marks T M P', 0] c ∘ₗ bra c
/-- The amplitudes of the four classes, |𝗉⟩ and B = |𝗉⟩⟨𝗉|. -/
def cls (g : ℝ) : Fin 4 → ℝ := ![√0.499, √0.499, √g, √(1 - 2 * 0.499 - g)]
def prep (g : ℝ) : G →ₗ[ℝ] Reg (Fin 4) G := ∑ c, cls g c • ket c
def clockB (g : ℝ) : Reg (Fin 4) G →ₗ[ℝ] Reg (Fin 4) G := prep g ∘ₗ ∑ c, cls g c • bra c
/-- A list as a state of the clock. -/
def lst (T : ℕ) : (ℕ → E) →ₗ[ℝ] Reg (Fin (T+1)) E :=
  (WithLp.linearEquiv 2 ℝ (Fin (T+1) → E)).symm.toLinearMap ∘ₗ LinearMap.funLeft ℝ E Fin.val
/-- The test of length L on u. -/
def clockTest (T L : ℕ) (M : Finset ℕ) (g : ℝ) (Pi : E →ₗ[ℝ] E) (P' : ℕ → E →ₗ[ℝ] E) (u : E) : ℝ :=
  walkAccept (clockA T M Pi P') (clockB g) L (prep g (lst T (J T u)))

theorem bra_lst {t : ℕ} (ht : t ≤ T) (ψ : ℕ → E) : bra (tm T t) (lst T ψ) = ψ t := by
  simp [bra, lst, tm, LinearMap.funLeft, Nat.mod_eq_of_lt (Nat.lt_succ_of_le ht)]
theorem edges_spec (c : ℕ) {Pi : E →ₗ[ℝ] E} (hPi : Proj Pi) : Proj (edges T c Pi) ∧ ∀ ψ, ‖edges T c Pi (lst T ψ)‖^2
    = ∑ t ∈ (range (T+1)).filter (· % 2 = c), if t < T then 1/2 * ‖ψ (t+1) - ψ t‖^2 else ‖ψ T - Pi (ψ T)‖^2 := by
  have r : (√2)⁻¹ * (√2)⁻¹ = (1/2 : ℝ) := by rw [← mul_inv, mul_self_sqrt two_pos.le, one_div]
  refine (proj_sum _ _ _ _ (fun i _ x y => ?_) (fun i hi k hk x => ?_) fun i => ?_).imp_right fun h ψ =>
    (h _).trans (sum_congr rfl fun t _ => ?_)
  · split_ifs
    · simp only [LinearMap.smul_apply, LinearMap.sub_apply, inner_smul_left, inner_smul_right, inner_sub_left,
        inner_sub_right, ket_adj, conj_trivial]
    · exact ket_adj _ _ _
  · simp only [mem_filter, mem_range] at hi hk
    by_cases a : i < T <;> by_cases b : k < T <;>
      simp only [a, b, if_true, if_false, LinearMap.smul_apply, LinearMap.sub_apply, map_smul, map_sub, bra_ket]
    · rw [if_neg (show ¬ tm T (i+1) = tm T k by rw [tm_eq (by omega) (by omega)]; omega),
        if_neg (show ¬ tm T i = tm T (k+1) by rw [tm_eq (by omega) (by omega)]; omega)]
      simp only [tm_eq (T := T) (s := i+1) (t := k+1) (by omega) (by omega), tm_eq (T := T) (s := i) (t := k) a.le b.le,
        add_left_inj]
      split_ifs
      · linear_combination (norm := module) r • ((2:ℝ) • x)
      · simp
    · rw [if_neg (show ¬ tm T (i+1) = tm T T by rw [tm_eq (by omega) le_rfl]; omega),
        if_neg (show ¬ tm T i = tm T T by rw [tm_eq (by omega) le_rfl]; omega), if_neg (by omega)]; simp
    · rw [if_neg (show ¬ tm T T = tm T (k+1) by rw [tm_eq le_rfl (by omega)]; omega),
        if_neg (show ¬ tm T T = tm T k by rw [tm_eq le_rfl (by omega)]; omega), if_neg (by omega)]; simp
    · rw [if_pos (by omega)]
  · split_ifs; exacts [Proj.one, hPi.compl]
  · split_ifs with a
    · simp only [LinearMap.smul_apply, LinearMap.sub_apply, Module.End.one_apply, bra_lst a, bra_lst a.le, norm_smul,
        mul_pow, norm_eq_abs, sq_abs]
      rw [sq (√2)⁻¹, r]
    · rw [bra_lst le_rfl]; rfl
theorem clock_walk [FiniteDimensional ℝ E] {M : Finset ℕ} {g : ℝ} {Pi : E →ₗ[ℝ] E} {P' : ℕ → E →ₗ[ℝ] E} (hPi : Proj Pi)
    (hP : ∀ t, Proj (P' t)) (hM : M ⊆ range (T+1)) (g0 : 0 ≤ g) (g1 : g ≤ 0.001) {ε : κ → ℕ → E} {θ : κ → ℝ}
    (s : Spec T (H M T g Pi P') ε θ) (L : ℕ) (u : E) : clockTest T L M g Pi P' u = test T L ε θ u := by
  have m : ∀ t ∈ M, t ≤ T := fun t h => Nat.lt_succ_iff.1 (mem_range.1 (hM h))
  have mk := proj_sum M (fun t => ket (tm T t)) (fun t => bra (tm T t)) P' (fun _ _ => ket_adj _)
    (fun i hi k hk x => by simp only [bra_ket, tm_eq (m i hi) (m k hk)]) hP
  have A := proj_sum univ (fun c : Fin 4 => ket c) (fun c => bra c) ![edges T 0 Pi, edges T 1 Pi, marks T M P', 0]
    (fun _ _ => ket_adj _) (fun i _ k _ => bra_ket i k) fun c => by
      fin_cases c; exacts [(edges_spec 0 hPi).1, (edges_spec 1 hPi).1, mk.1, Proj.zero]
  have c1 : ∑ c, cls g c * cls g c = 1 := by
    simp only [Fin.sum_univ_four, cls, Matrix.cons_val]
    rw [mul_self_sqrt (by norm_num), mul_self_sqrt g0, mul_self_sqrt (by linarith)]; ring
  have bp : ∀ c (x : Reg (Fin (T+1)) E), bra c (prep g x) = cls g c • x := fun c x => by
    simp [prep, bra_ket]
  have ad : ∀ (x : Reg (Fin (T+1)) E) y, ⟪prep g x, y⟫ = ⟪x, (∑ c, cls g c • bra c) y⟫ := fun x y => by
    simp only [prep, LinearMap.sum_apply, LinearMap.smul_apply, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      ket_adj, conj_trivial]
  have back : ∀ x : Reg (Fin (T+1)) E, (∑ c, cls g c • bra c) (prep g x) = x := fun x => by
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, bp, smul_smul, ← sum_smul, c1, one_smul]
  refine walk_spec A.1 ⟨fun x y => ?_, fun x => ?_⟩ (prep g ∘ₗ lst T) (fun ψ χ => ?_) (fun ψ => ?_) (fun y => ?_)
    (fun ψ => ?_) s L _
  · rw [clockB, LinearMap.comp_apply, LinearMap.comp_apply, ad, real_inner_comm _ x, ad, real_inner_comm]
  · simp only [clockB, LinearMap.comp_apply, back]
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, ad, back, ip, sum_range, PiLp.inner_apply]; rfl
  · simp only [clockB, LinearMap.comp_apply, back]
  · refine ⟨fun t => bra (tm T t) ((∑ c, cls g c • bra c) y), congrArg (prep g) ?_⟩
    ext1 i; simp [lst, bra, tm, LinearMap.funLeft]
  · rw [A.2, Fin.sum_univ_four]
    simp only [LinearMap.comp_apply, bp, map_smul, norm_smul, mul_pow, norm_eq_abs, sq_abs, cls, Matrix.cons_val,
      (edges_spec _ hPi).2, marks, mk.2, LinearMap.zero_apply, norm_zero, sq_sqrt g0, sq_sqrt (show (0:ℝ) ≤ 0.499 by norm_num)]
    rw [← mul_add, show (range (T+1)).filter (· % 2 = 1) = (range (T+1)).filter (¬ · % 2 = 0) from
      filter_congr fun _ _ => by omega, sum_filter_add_sum_filter_not, sum_range_succ, if_neg (lt_irrefl T),
      sum_congr rfl fun t ht => if_pos (mem_range.1 ht), ← mul_sum, sum_congr (s₁ := M) rfl fun t ht => by rw [bra_lst (m t ht)], H]
    ring
end RealClock
