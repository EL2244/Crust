import Mathlib
/-! Correlated agreement over curves for Reed–Solomon codes, within half the distance (ePrint 2020/654, Theorem 6.1).
The proof follows the error locator of the syndromes over K[Z].  If the locator has a root x for all Z, puncture at x.
Otherwise count the pairs (x, ρ) at which it vanishes. -/
open Finset Polynomial
noncomputable section
namespace CurveAgreement
open Classical
variable {K Pos : Type} [Field K]

theorem det_deg {c l : ℕ} (M : Matrix (Fin c) (Fin c) K[X]) (h : ∀ i j, (M i j).natDegree ≤ l) : M.det.natDegree ≤ l * c := by
  rw [Matrix.det_apply']
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => natDegree_mul_le.trans ?_
  rw [natDegree_intCast, zero_add]
  exact (natDegree_prod_le _ _).trans ((sum_le_sum fun i _ => h _ _).trans_eq (by simp [mul_comm]))
theorem det_low {c : ℕ} (E : Finset Pos) (h : E.card < c) (A : Fin c → Pos → K) (B : Pos → Fin c → K) :
    (Matrix.of fun i j => ∑ x ∈ E, A i x * B x j).det = 0 := by
  by_contra n
  have e : (Matrix.of fun i j => ∑ x ∈ E, A i x * B x j)
      = (Matrix.of fun i (x : E) => A i x) * Matrix.of fun (x : E) j => B x j := by
    ext i j; simp [Matrix.mul_apply, sum_attach E fun x => A i x * B x j]
  have r := Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 (Ne.isUnit n))
  have := (Matrix.rank_mul_le_left (Matrix.of fun i (x : E) => A i x) (Matrix.of fun (x : E) j => B x j)).trans
    (Matrix.rank_le_card_width _)
  rw [← e, r] at this
  simp at this; omega
theorem zeros_le {p : K[X]} (h : p ≠ 0) (T : Finset K) : (T.filter fun ρ => p.eval ρ = 0).card ≤ p.natDegree :=
  not_lt.1 fun c => h (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' p _ (fun _ a => (mem_filter.1 a).2) c)

variable {θ : Pos → K} (hθ : Function.Injective θ)
include hθ in
theorem power_sums {E : Finset Pos} {e : ℕ} (hE : E.card ≤ e) {c : Pos → K} (h : ∀ i < e, ∑ x ∈ E, c x * θ x ^ i = 0) :
    ∀ x ∈ E, c x = 0 := fun x hx => by
  have d : (∏ y ∈ E.erase x, (X - C (θ y))).natDegree < e := by
    rw [natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
    have := card_pos.2 ⟨x, hx⟩
    simp [card_erase_of_mem hx]; omega
  have z : ∑ y ∈ E, c y * (∏ y ∈ E.erase x, (X - C (θ y))).eval (θ y) = 0 := by
    simp only [eval_eq_sum_range' d, mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun i hi => ?_
    simp only [mul_left_comm (c _), ← mul_sum, h i (mem_range.1 hi), mul_zero]
  rw [sum_eq_single_of_mem x hx fun y hy ne => by
    rw [eval_prod, prod_eq_zero (mem_erase.2 ⟨ne, hy⟩) (by simp), mul_zero]] at z
  refine (mul_eq_zero.1 z).resolve_right ?_
  rw [eval_prod]
  exact prod_ne_zero_iff.2 fun y hy => by simpa [sub_eq_zero] using fun e => (mem_erase.1 hy).1 (hθ e).symm

variable (θ) (u : Pos → K[X]) (P : K → K[X])
/-- The errors of the word u(ρ) on D, the weights of D and the syndromes. -/
def err (D : Finset Pos) (ρ : K) : Finset Pos := D.filter fun x => (P ρ).eval (θ x) ≠ (u x).eval ρ
def wt (D : Finset Pos) (x : Pos) : K := (∏ y ∈ D.erase x, (θ x - θ y))⁻¹
def syn (D : Finset Pos) (m : ℕ) : K[X] := ∑ x ∈ D, C (wt θ D x * θ x ^ m) * u x
def minor (D : Finset Pos) {c : ℕ} (σ τ : Fin c → ℕ) : K[X] := (Matrix.of fun i j => syn θ u D (σ i + τ j)).det
variable {θ u P} {k l : ℕ} (hu : ∀ x, (u x).natDegree ≤ l)
include hu in
theorem minor_deg (D : Finset Pos) {c : ℕ} (σ τ : Fin c → ℕ) : (minor θ u D σ τ).natDegree ≤ l * c :=
  det_deg _ fun _ _ => natDegree_sum_le_of_forall_le _ _ fun x _ => (natDegree_C_mul_le _ _).trans (hu x)
include hθ
theorem syn_eval {D : Finset Pos} {ρ : K} (hP : (P ρ).degree < k) {m : ℕ} (hm : m + k < D.card) : (syn θ u D m).eval ρ
    = ∑ x ∈ err θ u P D ρ, wt θ D x * ((u x).eval ρ - (P ρ).eval (θ x)) * θ x ^ m := by
  have d : (X ^ m * P ρ).degree < ((D.card - 1 : ℕ) : WithBot ℕ) := by
    by_cases z : P ρ = 0
    · simp [z]
    rw [degree_eq_natDegree z] at hP
    rw [degree_mul, degree_X_pow, degree_eq_natDegree z]
    norm_cast at hP ⊢; omega
  have c := Lagrange.coeff_eq_sum (s := D) hθ.injOn (d.trans_le (by exact_mod_cast Nat.sub_le _ _))
  rw [coeff_eq_zero_of_degree_lt d] at c
  rw [err, sum_filter_of_ne (by intro x _ n e; exact n (by rw [e, sub_self, mul_zero, zero_mul])), syn, eval_finset_sum, ← sub_zero (∑ _ ∈ _, _), c, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  simp only [eval_mul, eval_C, eval_pow, eval_X, wt, div_eq_mul_inv]; ring
theorem minor_eval {D : Finset Pos} {ρ : K} (hP : (P ρ).degree < k) {c : ℕ} {σ τ : Fin c → ℕ}
    (hm : ∀ i j, σ i + τ j + k < D.card) (h : (err θ u P D ρ).card < c) : (minor θ u D σ τ).eval ρ = 0 := by
  rw [minor, ← coe_evalRingHom, RingHom.map_det, ← det_low _ h
    (fun i x => wt θ D x * ((u x).eval ρ - (P ρ).eval (θ x)) * θ x ^ σ i) fun x j => θ x ^ τ j]
  congr 1; ext i j
  simp [syn_eval hθ hP (hm i j), pow_add, mul_assoc]

include hu
omit hθ in
/-- If l + 1 of the words have no error on D, every coefficient of u is a codeword on D. -/
theorem clean {D : Finset Pos} {S : Finset K} (hP : ∀ ρ ∈ S, (P ρ).degree < k) (hS : l < S.card)
    (h : ∀ ρ ∈ S, err θ u P D ρ = ∅) : ∃ v : ℕ → K[X], (∀ i, (v i).degree < k) ∧ ∀ x ∈ D, ∀ i, (v i).eval (θ x) = (u x).coeff i := by
  refine ⟨fun i => ∑ ρ ∈ S, C ((Lagrange.basis S id ρ).coeff i) * P ρ, fun i => ?_, fun x hx i => ?_⟩
  · refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun ρ a => ?_)
    rw [← smul_eq_C_mul]; exact (degree_smul_le _ _).trans_lt (hP ρ a)
  · have e := Lagrange.eq_interpolate (s := S) (v := id) (f := u x) (Set.injOn_id _)
      (degree_le_natDegree.trans_lt (by exact_mod_cast (hu x).trans_lt hS))
    rw [e, Lagrange.interpolate_apply, finset_sum_coeff, eval_finset_sum]
    refine sum_congr rfl fun ρ a => ?_
    have := not_not.1 (filter_eq_empty_iff.1 (h ρ a) hx)
    simp [this, mul_comm]
theorem punctured {e : ℕ} (k0 : 0 < k) {S : Finset K} (hP : ∀ ρ ∈ S, (P ρ).degree < k) : ∀ b ≤ e, ∀ D : Finset Pos,
    k + e + b ≤ D.card → l * D.card < S.card → (∀ ρ ∈ S, (err θ u P D ρ).card ≤ e) →
    l * (b + 1) < (S.filter fun ρ => (err θ u P D ρ).card ≤ b).card →
    ∃ W : Finset Pos, W.card ≤ b ∧ ∃ v : ℕ → K[X], (∀ i, (v i).degree < k) ∧
      ∀ x ∈ D, x ∉ W → ∀ i, (v i).eval (θ x) = (u x).coeff i := by
  intro b
  induction b using Nat.strong_induction_on with | _ b ih => ?_
  intro be D hD hS he hb
  let Q : ℕ → Prop := fun c => ∃ σ : Fin c → ℕ, (∀ i, σ i < e) ∧ minor θ u D σ (↑) ≠ 0
  have q0 : Q 0 := ⟨nofun, nofun, by simp [minor]⟩
  obtain ⟨σ, hσ, Δ⟩ : Q (Nat.findGreatest Q (b + 1)) := Nat.findGreatest_spec (Nat.zero_le _) q0
  have mx := @Nat.findGreatest_is_greatest (Nat.findGreatest Q (b + 1) + 1) Q _ (b + 1) (Nat.lt_succ_self _)
  have ab := Nat.findGreatest_le (P := Q) (b + 1)
  generalize Nat.findGreatest Q (b + 1) = a at *
  replace ab : a ≤ b := by
    refine Nat.le_of_lt_succ (ab.lt_of_ne ?_)
    rintro rfl
    refine Δ (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ _ (fun ρ r => ?_) ((minor_deg hu _ _ _).trans_lt hb))
    exact minor_eval hθ (hP ρ (mem_filter.1 r).1) (fun i j => by have := hσ i; omega) (Nat.lt_succ_of_le (mem_filter.1 r).2)
  -- the cofactors c j, and the locator as a polynomial in Z at x and in X at ρ
  let c : Fin (a + 1) → K[X] := fun j => (-1) ^ (j : ℕ) * minor θ u D σ fun i => j.succAbove i
  have cd : ∀ j, (c j).natDegree ≤ l * a := fun j => natDegree_mul_le.trans (by
    rw [show ((-1 : K[X]) ^ (j : ℕ)).natDegree = 0 by simp, zero_add]; exact minor_deg hu _ _ _)
  let lx : Pos → K[X] := fun x => ∑ j : Fin (a + 1), C (θ x ^ (j : ℕ)) * c j
  let lr : K → K[X] := fun ρ => ∑ j, C ((c j).eval ρ) * X ^ (j : ℕ)
  have ll : ∀ x ρ, (lx x).eval ρ = (lr ρ).eval (θ x) := fun x ρ => by
    simp only [lx, lr, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X, mul_comm]
  have ann : ∀ i < e, ∑ j : Fin (a + 1), syn θ u D (i + (j : ℕ)) * c j = 0 := fun i hi => by
    have : minor θ u D (Fin.cons i σ : Fin (a + 1) → ℕ) (↑) = 0 :=
      by_contra fun n => mx (by omega) ⟨_, fun i => Fin.cases hi hσ i, n⟩
    rw [← this, minor, Matrix.det_succ_row_zero]
    exact sum_congr rfl fun j _ => by simp only [c, minor]; rw [mul_left_comm, mul_assoc]; rfl
  have root : ∀ ρ ∈ S, ∀ x ∈ err θ u P D ρ, (lx x).eval ρ = 0 := fun ρ r x hx => by
    have := power_sums hθ (he ρ r) (c := fun x => wt θ D x * ((u x).eval ρ - (P ρ).eval (θ x)) * (lx x).eval ρ) (fun i hi => by
      rw [← eval_zero (x := ρ), ← ann i hi, eval_finset_sum]
      simp only [lx, eval_finset_sum, mul_sum, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [eval_mul, syn_eval hθ (hP ρ r) (by omega), sum_mul]
      exact sum_congr rfl fun x _ => by simp only [eval_mul, eval_C, pow_add]; ring) x hx
    refine (mul_eq_zero.1 this).resolve_left (mul_ne_zero (inv_ne_zero (prod_ne_zero_iff.2 fun y hy => ?_)) ?_)
    · exact sub_ne_zero.2 fun e => (mem_erase.1 hy).1 (hθ e).symm
    · exact sub_ne_zero.2 (mem_filter.1 hx).2.symm
  have few : ∀ ρ ∈ S, (err θ u P D ρ).card < a → ∀ j, (c j).eval ρ = 0 := fun ρ r h j => by
    rw [eval_mul, minor_eval hθ (hP ρ r) (fun i i' => by have := hσ i; have := (j.succAbove i').2; omega) h, mul_zero]
  have top : c (Fin.last a) ≠ 0 := mul_ne_zero (by simp) (by simpa using Δ)
  by_cases W : ∃ x ∈ D, lx x = 0
  · obtain ⟨x, hx, z⟩ := W
    have key : ∀ ρ ∈ S, (c (Fin.last a)).eval ρ ≠ 0 → (err θ u P (D.erase x) ρ).card < a := fun ρ r n => by
      have nz : lr ρ ≠ 0 := fun z => n (by
        have := congrArg (coeff · a) z
        simp only [lr, finset_sum_coeff, coeff_C_mul, coeff_X_pow, coeff_zero] at this
        rwa [sum_eq_single (Fin.last a) (fun j _ ne => by
          rw [if_neg fun e => ne (Fin.ext e.symm), mul_zero]) (by simp), Fin.val_last, if_pos rfl, mul_one] at this)
      have dg : (lr ρ).natDegree ≤ a := natDegree_sum_le_of_forall_le _ _ fun j _ =>
        (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ j.2)
      have nm : x ∉ err θ u P (D.erase x) ρ := fun h => (mem_erase.1 (mem_filter.1 h).1).1 rfl
      have := zeros_le nz ((insert x (err θ u P (D.erase x) ρ)).image θ)
      rw [filter_true_of_mem fun t ht => by
        obtain ⟨y, hy, rfl⟩ := mem_image.1 ht
        rw [← ll]
        rcases mem_insert.1 hy with rfl | hy
        · rw [z, eval_zero]
        · exact root ρ r y (mem_filter.2 ⟨mem_of_mem_erase (mem_filter.1 hy).1, (mem_filter.1 hy).2⟩),
        card_image_of_injective _ hθ, card_insert_of_notMem nm] at this
      omega
    have cnt := card_filter_add_card_filter_not (s := S) fun ρ => (c (Fin.last a)).eval ρ = 0
    have zl := (zeros_le top S).trans (cd _)
    have big : l * a + l * a ≤ l * D.card := by rw [← mul_add]; exact Nat.mul_le_mul_left _ (by omega)
    have sub : (S.filter fun ρ => ¬ (c (Fin.last a)).eval ρ = 0) ⊆ S.filter fun ρ => (err θ u P (D.erase x) ρ).card ≤ a - 1 :=
      fun ρ r => mem_filter.2 ⟨(mem_filter.1 r).1, Nat.le_sub_one_of_lt (key ρ (mem_filter.1 r).1 (mem_filter.1 r).2)⟩
    have a0 : 0 < a := by
      obtain ⟨ρ, r⟩ := card_pos.1 (show 0 < (S.filter fun ρ => ¬ (c (Fin.last a)).eval ρ = 0).card by omega)
      exact (Nat.zero_le _).trans_lt (key ρ (mem_filter.1 r).1 (mem_filter.1 r).2)
    obtain ⟨W, w, v, dv, hv⟩ := ih (a - 1) (by omega) (by omega) (D.erase x) (by rw [card_erase_of_mem hx]; omega)
      ((Nat.mul_le_mul_left _ (card_erase_le)).trans_lt hS)
      (fun ρ r => (card_le_card (filter_subset_filter _ (erase_subset _ _))).trans (he ρ r))
      (by rw [Nat.sub_add_cancel a0]; have := card_le_card sub; omega)
    exact ⟨insert x W, (card_insert_le _ _).trans (by omega), v, dv, fun y hy n =>
      hv y (mem_erase.2 ⟨fun e => n (e ▸ mem_insert_self _ _), hy⟩) fun m => n (mem_insert_of_mem m)⟩
  · push Not at W
    rcases Nat.eq_zero_or_pos a with rfl | a0
    · obtain ⟨v, dv, hv⟩ := clean hu hP (D := D) ((Nat.le_mul_of_pos_right _ (by omega)).trans_lt hS) fun ρ r =>
        eq_empty_of_forall_notMem fun x hx => by simpa [lx, c, minor] using root ρ r x hx
      exact ⟨∅, by simp, v, dv, fun x hx _ => hv x hx⟩
    · have := card_mul_le_card_mul (fun ρ x => (lx x).eval ρ = 0) (s := S) (t := D) (m := a) (n := l * a)
        (fun ρ r => by
          by_cases h : (err θ u P D ρ).card < a
          · rw [bipartiteAbove, filter_true_of_mem fun x _ => by simp [lx, eval_finset_sum, few ρ r h]]; omega
          · exact (not_lt.1 h).trans (card_le_card fun x hx => mem_filter.2 ⟨(mem_filter.1 hx).1, root ρ r x hx⟩))
        fun x hx => (zeros_le (W x hx) S).trans (natDegree_sum_le_of_forall_le _ _ fun j _ =>
          (natDegree_C_mul_le _ _).trans (cd j))
      nlinarith
/-- u x is a polynomial of degree at most l in Z for each position x.  If more than l·n of the words u(ρ) are within e of
polynomials of degree below k, and k + 2e ≤ n, then all coefficients of u are codewords outside one set of at most e positions. -/
theorem curve [Fintype Pos] {e : ℕ} (k0 : 0 < k) (n : k + 2 * e ≤ Fintype.card Pos) {S : Finset K}
    (hS : l * Fintype.card Pos < S.card) (h : ∀ ρ ∈ S, (P ρ).degree < k ∧ (err θ u P univ ρ).card ≤ e) :
    ∃ W : Finset Pos, W.card ≤ e ∧ ∃ v : ℕ → K[X], (∀ i, (v i).degree < k) ∧
      ∀ x ∉ W, ∀ i, (v i).eval (θ x) = (u x).coeff i := by
  obtain ⟨W, w, v, dv, hv⟩ := punctured hθ hu k0 (fun ρ r => (h ρ r).1) e le_rfl univ (by rw [card_univ]; omega) hS
    (fun ρ r => (h ρ r).2) (by
      rw [filter_true_of_mem fun ρ r => (h ρ r).2]; exact (Nat.mul_le_mul_left _ (by omega)).trans_lt hS)
  exact ⟨W, w, v, dv, fun x => hv x (mem_univ _)⟩
end CurveAgreement
