import Indifferentiability.Records
/-! The decompression bound of order N^(-1/2) at every size (Lemmas 8 and 9). -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding
noncomputable section
namespace QueryEngine.IdealPermModel

open Classical
variable {X : Type} [Fintype X] [DecidableEq X] {R Q : Finset X} {ψ χ : H X} {j t : ℕ} {x y : X} {η : ℝ}
/-- Against a harmonic vector, V keeps inner products up to the factor 1 + η/2 and the error η/2. -/
theorem bil (e : R.card = Q.card) (h : 2 * t < R.card) (l : j ≤ t) (η0 : 0 < η) (hη : (t : ℝ) / (R.card - 2 * t) ≤ η)
    (o' : On R Q (· = j) χ) (o : On R Q (· = j) ψ) (n : Nul ψ) :
    |(⟪V R Q χ, V R Q ψ⟫_ℂ).re - (1 + η / 2) * (⟪χ, ψ⟫_ℂ).re| ≤ (‖χ‖ ^ 2 + η ^ 2 * ‖ψ‖ ^ 2) / 4 := by
  obtain ⟨γ, φ, a, b, c, d, f⟩ := split e o'
  have ou := o'.sub a
  have k : ‖χ - γ‖ ^ 2 ≤ ‖χ‖ ^ 2 := by
    have := nadd γ (χ - γ); rw [c _ ou b, add_sub_cancel] at this; simp only [Complex.zero_re] at this; linarith [sq_nonneg ‖γ‖]
  rw [show ⟪V R Q χ, V R Q ψ⟫_ℂ = ⟪V R Q (χ - γ), V R Q ψ⟫_ℂ by
      rw [map_sub, inner_sub_left, f, orth e o n (d.mono (by omega)), sub_zero],
    show ⟪χ, ψ⟫_ℂ = ⟪χ - γ, ψ⟫_ℂ by rw [inner_sub_left, c _ o n, sub_zero]]
  generalize χ - γ = u at *
  have q : ∀ s : ℝ, ‖u + (s : ℂ) • ψ‖ ^ 2 ≤ ‖V R Q (u + (s : ℂ) • ψ)‖ ^ 2 ∧
      ‖V R Q (u + (s : ℂ) • ψ)‖ ^ 2 ≤ (1 + η) * ‖u + (s : ℂ) • ψ‖ ^ 2 := fun s => by
    have := iso e h _ le_rfl _ ((ou.add (o.smul s)).mono (by omega)) (b.add (n.smul s))
    exact ⟨this.1, this.2.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))⟩
  have q1 := q η
  have q2 := q (-η)
  simp only [map_add, map_smul, nadd, re_smul_right, nsmul] at q1 q2
  rw [abs_le]
  constructor <;> refine le_of_mul_le_mul_left ?_ η0 <;> nlinarith [q1.1, q1.2, q2.1, q2.2, mul_le_mul_of_nonneg_left k η0.le]
theorem size2 (h : 2 * t + 1 < Fintype.card X) (η0 : 0 < η) (hη : (t : ℝ) / (Fintype.card X - 1 - 2 * t) ≤ η) (l : j ≤ t)
    (o : On univ univ (· = j) ψ) (n : Nul ψ) : ∃ γ ω : X → H X,
    (∀ y, On (univ.erase x) (univ.erase y) (· = j) (γ y) ∧ On (univ.erase x) (univ.erase y) (· + 1 = j) (ω y) ∧
      Nul (an (x, y) (up x ψ) - γ y + ω y) ∧ V (univ.erase x) (univ.erase y) (ω y) = V (univ.erase x) (univ.erase y) (γ y)) ∧
    (Fintype.card X - t) * (Fintype.card X - 2 * t) * ∑ y, ‖γ y‖ ^ 2 ≤ Fintype.card X * ‖ψ‖ ^ 2 ∧ ∑ y, ‖ω y‖ ^ 2 ≤ η ^ 2 * ‖ψ‖ ^ 2 := by
  obtain ⟨γ, ω, a, -⟩ := size1 (x := x) h l o n
  have ec := er_card x
  have h' : 2 * t < (univ.erase x).card := by omega
  have ov := fun y => (o.up (x := x) (y := y)).sub (a y).1
  have g2 : ∀ y, Nul (an (x, y) (up x ψ) - γ y) ∧ Nul (ω y) := fun y => by
    have p := (a y).2.2.1.pj (· = j)
    have q := (a y).2.2.1.pj (¬ · = j)
    rw [map_add, pj_fix_iff.2 fun D z => (ov y D z).2, show pj _ (ω y) = 0 by
      ext D; exact by_contra fun z => by have := ((a y).2.1 D (pj_nz z).2).2; have := (pj_nz z).1; omega, add_zero] at p
    rw [map_add, (pj_fix_iff (x := ω y)).2 fun D z => by have := ((a y).2.1 D z).2; omega, show pj _ (an (x, y) (up x ψ) - γ y) = 0 by
      ext D; exact by_contra fun z => (pj_nz z).1 (ov y D (pj_nz z).2).2, zero_add] at q
    exact ⟨p, q⟩
  have g3 : ∀ y u, On (univ.erase x) (univ.erase y) (· = j) u → Nul u → ⟪γ y, u⟫_ℂ = 0 := fun y => by
    obtain ⟨γ', φ, b1, b2, b3, b4, b5⟩ := split (er_eq x y) (a y).1
    have ou := (a y).1.sub b1
    have := (iso (er_eq x y) h' (j + 1) (by omega) _ (ou.mono (by omega)) b2).1
    rw [← nsq (V _ _ _)] at this
    nth_rw 1 [map_sub] at this
    rw [inner_sub_left, b5, ← (a y).2.2.2, orth (er_eq x y) ou b2 (b4.mono (by omega)),
      orth (er_eq x y) ou b2 ((a y).2.1.mono (by omega))] at this
    rwa [show γ y = γ' from sub_eq_zero.1 (by simpa using this)]
  have n1 : (2 * t + 2 : ℝ) ≤ Fintype.card X := by exact_mod_cast h
  have j1 : (j : ℝ) ≤ t := by exact_mod_cast l
  have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have e1 : ((univ.erase x).card : ℝ) = Fintype.card X - 1 := by rw [← ec]; simp
  have p1 : ψ - e0 x ψ = pj (fun D => x ∈ rows D) ψ := by
    ext D; by_cases z : ψ D = 0 <;> by_cases c : x ∈ rows D <;> simp [e0, pj_ap, z, c, (o D ·)]
  have p0 : e0 x ψ = pj (fun D => x ∉ rows D) ψ := by rw [pj_not, LinearMap.sub_apply, ← p1]; simp
  have py : ‖e0 x ψ‖ ^ 2 + ‖ψ - e0 x ψ‖ ^ 2 = ‖ψ‖ ^ 2 := (pj_proj _).pyth ψ
  have r1 := (o.row (x := x)).norm
  simp only [map_sub, an_e0, sub_zero] at r1
  refine ⟨γ, ω, a, ?_, ?_⟩
  · have ar : ∀ a b (u : H X), an (a, b) (pj (fun D => x ∉ rows D) u) = pj (fun D => x ∉ rows D) (an (a, b) u)
        - if a = x then pj (fun D => x ∉ rows D) (an (a, b) u) else 0 := fun a b u => by
      ext C; by_cases c : (a, b) ∈ C <;> by_cases d : a = x <;> simp [an_ap, pj_ap, c, d, rows, eq_comm (a := x), -mem_image]
    have ac : ∀ y a b (u : H X), an (a, b) (pj (fun D => y ∉ cols D) u) = pj (fun D => y ∉ cols D) (an (a, b) u)
        - if b = y then pj (fun D => y ∉ cols D) (an (a, b) u) else 0 := fun y a b u => by
      ext C; by_cases c : (a, b) ∈ C <;> by_cases d : b = y <;> simp [an_ap, pj_ap, c, d, cols, eq_comm (a := y), -mem_image]
    have k : ∀ y, (Fintype.card X - 2 * t) * ‖γ y‖ ^ 2
        ≤ (Fintype.card X - j : ℝ)⁻¹ * (∑ a, ‖an (a, y) (e0 x ψ)‖ ^ 2 + ∑ b, ‖an (x, b) ψ‖ ^ 2) := fun y => by
      obtain ⟨v, v1, v2, v3⟩ := near (er_eq x y) (by linarith) (o.up (x := x) (y := y))
      have a : ‖γ y‖ ^ 2 ≤ ‖an (x, y) (up x ψ) - v‖ ^ 2 := by
        rw [show an (x, y) (up x ψ) - v = γ y + (an (x, y) (up x ψ) - γ y - v) by abel, nadd, inner_sub_right, g3 y _ (ov y) (g2 y).1,
          g3 y v v1 v2]; simp
      refine (mul_le_mul (by linarith) a (sq_nonneg _) (by linarith)).trans (v3.trans ?_)
      rw [show an (x, y) (up x ψ) = (((√(Fintype.card X - j))⁻¹ : ℝ) : ℂ) • pj (fun D => y ∉ cols D) (e0 x ψ) by
        ext C
        by_cases z : ψ C = 0
        · simp [an_up, e0, pj_ap, z]
        · simp only [an_up, e0, pj_ap, mt_er, (o C z).2, Nat.cast_sub (show j ≤ Fintype.card X by omega), PiLp.smul_apply,
            smul_eq_mul]
          by_cases a : x ∈ rows C <;> by_cases b : y ∈ cols C <;> simp [a, b, (o C z).1]]
      simp only [map_smul, ← smul_sum, nsmul, inv_sqrt_sq' (show (0 : ℝ) ≤ Fintype.card X - j by linarith), ← mul_sum, ← mul_add]
      refine mul_le_mul_of_nonneg_left (add_le_add (sum_le_sum fun a _ => ?_) (sum_le_sum fun b _ => ?_)) (inv_nonneg.2 (by linarith))
      · have : ∑ b, an (a, b) (e0 x ψ) = 0 := by
          simp only [p0, ar, sum_sub_distrib, sum_ite_irrel, ← map_sum, n.1, map_zero]; simp
        simp only [ac, sum_sub_distrib, sum_ite_eq', mem_univ, if_true, ← map_sum, this, map_zero, zero_sub, norm_neg]
        exact (pj_proj _).le _
      · have : ∑ a, an (a, b) (e0 x ψ) = -pj (fun D => x ∉ rows D) (an (x, b) ψ) := by
          simp only [p0, ar, sum_sub_distrib, sum_ite_eq', mem_univ, if_true, ← map_sum, n.2, map_zero, zero_sub]
        simp only [ac, sum_sub_distrib, sum_ite_irrel, ← map_sum, this, sum_const_zero]
        split_ifs
        · simp
        · rw [sub_zero, map_neg, norm_neg]; exact ((pj_proj _).le _).trans ((pj_proj _).le _)
    have b := an_all (ψ := e0 x ψ) (j := j) fun D z => (o D (pj_nz z).2).2.le
    have c := sum_le_sum fun y (_ : y ∈ univ) => k y
    rw [← mul_sum, ← mul_sum, sum_add_distrib, ← Fintype.sum_prod_type_right' fun a y => ‖an (a, y) (e0 x ψ)‖ ^ 2, r1, sum_const, card_univ,
      nsmul_eq_mul, le_inv_mul_iff₀ (by linarith)] at c
    have d : 0 ≤ (Fintype.card X - 2 * t : ℝ) * ∑ y, ‖γ y‖ ^ 2 := mul_nonneg (by linarith) (sum_nonneg fun _ _ => sq_nonneg _)
    rw [← py, mul_assoc]
    nlinarith [sq_nonneg ‖e0 x ψ‖]
  rcases j with _ | i
  · rw [sum_eq_zero fun y _ => by rw [show ω y = 0 by ext D; exact by_contra fun z => nomatch ((a y).2.1 D z).2]; simp]; positivity
  have s : ∀ y D, (an (x, y))† (ω y) D ≠ 0 → (x, y) ∈ D ∧ Mt univ univ D ∧ D.card = i + 1 := fun y D z => by
    obtain ⟨c, k⟩ := ite_ne_right_iff.1 ((adj_an (x, y) _ D).symm.trans_ne z)
    exact ⟨c, insert_erase c ▸ (mt_er'.1 ((a y).2.1 _ k).1).2, by have := ((a y).2.1 _ k).2; have := card_erase_add_one c; omega⟩
  have aa : ∀ y y', an (x, y) ((an (x, y'))† (ω y')) = if y' = y then ω y' else 0 := fun y y' => by
    ext C
    split_ifs with c
    · subst c
      rw [an_ap, adj_an, if_pos (mem_insert_self _ _)]; split_ifs with k
      exacts [(by_contra fun z => (mt_er'.1 ((a y').2.1 C z).1).1 k : ω y' C = 0).symm, by rw [erase_insert k]]
    · exact ite_eq_left_iff.2 fun _ => by_contra fun z => c (congrArg Prod.snd
        ((s _ _ z).2.1.2 _ (s _ _ z).1 _ (mem_insert_self _ _) (Or.inl rfl)))
  have d : ∀ y, ⟪V univ univ ((an (x, y))† (ω y)), V univ univ ψ⟫_ℂ = ⟪V (univ.erase x) (univ.erase y) (ω y),
      V (univ.erase x) (univ.erase y) (an (x, y) ψ)⟫_ℂ + ⟪V (univ.erase x) (univ.erase y) (ω y), V (univ.erase x) (univ.erase y) (ω y)⟫_ℂ :=
    fun y => by
    have c := V_an (y := y) (u := (an (x, y))† (ω y)) fun D z => ⟨(s y D z).2.1, mem_rows.2 ⟨y, (s y D z).1⟩⟩
    rw [aa, if_pos rfl] at c
    have g := LinearMap.congr_fun (gram_eq (pj_proj _) (an_norm (x, y))) (V univ univ ((an (x, y))† (ω y)))
    have f := orth (er_eq x y) (ov y) (g2 y).1 ((a y).2.1.mono (by omega))
    rw [map_sub, V_K o, ← (a y).2.2.2, inner_sub_right, inner_sub_right, sub_sub, sub_eq_zero] at f
    rw [← f, c, ← adjoint_inner_left (an (x, y))]
    refine (congrArg (⟪·, _⟫_ℂ) (g.trans (pj_fix_iff.2 fun π z => ?_))).symm
    obtain ⟨D, -, k⟩ := exists_ne_zero_of_sum_ne_zero z
    exact (ite_ne_right_iff.1 k).1.2 (s y D (right_ne_zero_of_mul (ite_ne_right_iff.1 k).2)).1
  have ow : ∀ D, (∑ y, (an (x, y))† (ω y)) D ≠ 0 → (Mt univ univ D ∧ D.card = i + 1) ∧ x ∈ rows D := fun D z => by
    obtain ⟨y, -, k⟩ := exists_ne_zero_of_sum_ne_zero (sum_ap _ _ D ▸ z)
    exact ⟨(s y D k).2, mem_rows.2 ⟨y, (s y D k).1⟩⟩
  have t0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have b1 := (abs_le.1 (bil (t := t) rfl (by rw [card_univ]; omega) l η0 (le_trans (by
    rw [card_univ]; exact div_le_div_of_nonneg_left t0 (by linarith) (by linarith)) hη) (fun D z => (ow D z).1) o n)).2
  have b2 := sum_le_sum fun y (_ : y ∈ univ) => (abs_le.1 (bil (er_eq x y) h' (j := i) (by omega) η0 (e1 ▸ hη)
    ((a y).2.1.mono (by omega)) (o.an.mono fun _ => Nat.succ.inj) (n.an _))).1
  have b3 := sum_le_sum fun y (_ : y ∈ univ) => (iso (er_eq x y) h' (i + 1) (by omega) _ ((a y).2.1.mono (by omega)) (g2 y).2).1
  rw [← Row.norm (x := x) fun D z => ⟨(ow D z).1.1, (ow D z).2⟩] at b1
  simp only [map_sum, aa, sum_ite_eq', mem_univ, if_true, sum_inner, d, adjoint_inner_left, Complex.re_sum, Complex.add_re, nsq,
    sum_add_distrib] at b1
  simp only [sum_neg_distrib, sum_sub_distrib, ← sum_div, sum_add_distrib, ← mul_sum, r1] at b2
  nlinarith [mul_nonneg (sq_nonneg η) (sq_nonneg ‖e0 x ψ‖)]
variable (h : 2 * t + 1 < Fintype.card X) (η0 : 0 < η) (hη : (t : ℝ) / (Fintype.card X - 1 - 2 * t) ≤ η)
include h η0 hη
theorem steps2 (j : ℕ) (l : j ≤ t + 1) : ∀ ψ, On univ univ (· < j) ψ → Nul ψ → ∃ γ ω : X → H X,
    (∀ y, On (univ.erase x) (univ.erase y) (· < j) (γ y) ∧ On (univ.erase x) (univ.erase y) (· + 1 < j) (ω y) ∧
      Nul (an (x, y) (up x ψ) - γ y + ω y) ∧ V (univ.erase x) (univ.erase y) (ω y) = V (univ.erase x) (univ.erase y) (γ y)) ∧
    (Fintype.card X - t) * (Fintype.card X - 2 * t) * ∑ y, ‖γ y‖ ^ 2 ≤ Fintype.card X * ‖ψ‖ ^ 2 ∧ ∑ y, ‖ω y‖ ^ 2 ≤ η ^ 2 * ‖ψ‖ ^ 2 := by
  induction j with
  | zero =>
    intro ψ o _
    obtain rfl : ψ = 0 := by ext D; exact by_contra fun z => Nat.not_lt_zero _ (o D z).2
    exact ⟨0, 0, fun y => ⟨fun _ z => absurd rfl z, fun _ z => absurd rfl z, ⟨by simp, by simp⟩, rfl⟩, by simp⟩
  | succ j ih =>
    intro ψ o n
    have t1 := (o.pj (· = j)).mono fun _ a => a.2
    have t2 : On univ univ (· < j) _ := (o.pj (¬ · = j)).mono (by omega)
    obtain ⟨γ, ω, a, b⟩ := size2 (x := x) h η0 hη (by omega) t1 (n.pj (· = j))
    obtain ⟨γ', ω', a', b'⟩ := ih (by omega) _ t2 (n.pj (¬ · = j))
    rw [cutp j ψ, disj t1 t2 (by omega)]
    refine ⟨γ + γ', ω + ω', fun y => ⟨((a y).1.mono (by omega)).add ((a' y).1.mono (by omega)),
      ((a y).2.1.mono (by omega)).add ((a' y).2.1.mono (by omega)), ?_, by
        simp only [Pi.add_apply, map_add, (a y).2.2.2, (a' y).2.2.2]⟩, ?_⟩
    · convert (a y).2.2.1.add (a' y).2.2.1 using 1
      simp only [Pi.add_apply, map_add]; abel
    · simp only [Pi.add_apply, fun y => disj (a y).1 (a' y).1 (by omega), fun y => disj (a y).2.1 (a' y).2.1 (by omega),
        sum_add_distrib]
      constructor <;> linarith [b.1, b.2, b'.1, b'.2]
/-- Lemma 9, for V without rescaling. -/
theorem core_sharp {c : ℝ} (c0 : 0 ≤ c) (hc : (Fintype.card X : ℝ) ≤ c ^ 2 * ((Fintype.card X - t) * (Fintype.card X - 2 * t))) :
    SpongeIndiff.Core X t (c + η) := fun x ψ ⟨o, n⟩ => by
  obtain ⟨γ, ω, a, b, b'⟩ := steps2 (x := x) h η0 hη _ le_rfl ψ o n
  have n1 : (2 * t + 2 : ℝ) ≤ Fintype.card X := by exact_mod_cast h
  have t0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  rw [K_val o n]
  refine ⟨WithLp.toLp 2 fun y => an (x, y) ψ + (an (x, y) (up x ψ) - γ y + ω y),
    fun y => ⟨(o.an.mono (by omega)).add ((o.up.sub (a y).1).add ((a y).2.1.mono (by omega))), (n.an _).add (a y).2.2.1, by
      simp only [map_add, map_sub, (a y).2.2.2, V_K o]; abel⟩, ?_⟩
  rw [show col (fun y => an (x, y)) (ψ - e0 x ψ + up x ψ) - WithLp.toLp 2 (fun y => an (x, y) ψ + (an (x, y) (up x ψ) - γ y + ω y))
    = (WithLp.toLp 2 γ - WithLp.toLp 2 ω : Reg X (H X)) by
      ext1 y; simp only [PiLp.sub_apply, PiLp.add_apply, col_ap, map_add, map_sub, an_e0]; abel, add_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_) <;> refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2 <;> rw [reg_norm, mul_pow]
  · refine le_of_mul_le_mul_left (b.trans ?_) (mul_pos (by linarith) (by linarith))
    rw [← mul_assoc, mul_comm _ (c ^ 2)]; exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)
  · exact b'

end QueryEngine.IdealPermModel
