import QuantumEngine.SwapCallBounds
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding
noncomputable section
namespace QueryEngine.IdealPermModel

open Classical
variable {X : Type} [Fintype X] [DecidableEq X] {R Q : Finset X} {D C π : Rc X} {ψ χ u : H X} {j t : ℕ} {s : ℕ → Prop} {x y : X}
theorem size1 (h : 2 * t + 1 < Fintype.card X) (l : j ≤ t) (o : On univ univ (· = j) ψ) (n : Nul ψ) : ∃ γ ω : X → H X,
    (∀ y, On (univ.erase x) (univ.erase y) (· = j) (γ y) ∧ On (univ.erase x) (univ.erase y) (· + 1 = j) (ω y) ∧
      Nul (an (x, y) (up x ψ) - γ y + ω y) ∧ V (univ.erase x) (univ.erase y) (ω y) = V (univ.erase x) (univ.erase y) (γ y)) ∧
    ∑ y, ‖γ y‖ ^ 2 + ∑ y, ‖ω y‖ ^ 2 ≤ 2 * (t + 1) / (Fintype.card X - 2 * t) * ‖ψ‖ ^ 2 := by
  have ec := er_card x
  have h' : 2 * t < (univ.erase x).card := by omega
  choose γ φ g1 g2 g3 g4 g5 using fun y => split (er_eq x y) (o.up (x := x) (y := y))
  choose ω w1 w2 w3 using fun y => reach (er_eq x y) j _ ((g4 y).mono (by omega))
  have ov := fun y => (o.up (y := y)).sub (g1 y)
  refine ⟨γ, ω, fun y => ⟨g1 y, ?_, (g2 y).add (w2 y), (w3 y).trans (g5 y).symm⟩, ?_⟩
  · rcases j with _ | i
    · exact (w1 y).mono (by omega)
    have lo : On _ _ (· < i) _ := ((w1 y).pj (¬ · = i)).mono (by omega)
    have hi := ((w1 y).pj (· = i)).mono fun _ a => a.2
    have a := (iso (er_eq x y) h' i (by omega) _ lo ((w2 y).pj (¬ · = i))).1
    have b := (congrArg _ (cutp i (ω y))).symm.trans ((w3 y).trans (g5 y).symm)
    rw [cutp i (ω y)]
    generalize pj (fun D : Rc X => ¬ D.card = i) (ω y) = v at *
    have s : ∀ D, (an (x, y))† v D ≠ 0 → (x, y) ∈ D ∧ Mt univ univ D ∧ D.card < i + 1 := fun D z => by
      obtain ⟨c, k⟩ := ite_ne_right_iff.1 ((adj_an (x, y) v D).symm.trans_ne z)
      exact ⟨c, insert_erase c ▸ (mt_er'.1 (lo _ k).1).2, by have := (lo _ k).2; have := card_erase_add_one c; omega⟩
    have c := V_an (y := y) (u := (an (x, y))† v) fun D z => ⟨(s D z).2.1, mem_rows.2 ⟨y, (s D z).1⟩⟩
    rw [show an (x, y) ((an (x, y))† v) = v by
      ext C; rw [an_ap, adj_an, if_pos (mem_insert_self _ _)]; split_ifs with k
      exacts [(by_contra fun z => (mt_er'.1 (lo C z).1).1 k : v C = 0).symm, by rw [erase_insert k]]] at c
    have d : ⟪V (univ.erase x) (univ.erase y) v, an (x, y) (V univ univ ψ)⟫_ℂ = 0 := by
      have g := LinearMap.congr_fun (gram_eq (pj_proj _) (an_norm (x, y))) (V univ univ ((an (x, y))† v))
      rw [c, ← adjoint_inner_left]
      refine (congrArg (⟪·, _⟫_ℂ) (g.trans (pj_fix_iff.2 fun π z => ?_))).trans (orth rfl o n fun D z => (s D z).2)
      obtain ⟨D, -, k⟩ := exists_ne_zero_of_sum_ne_zero z
      exact (ite_ne_right_iff.1 k).1.2 (s D (right_ne_zero_of_mul (ite_ne_right_iff.1 k).2)).1
    have f := orth (er_eq x y) (ov y) (g2 y) (lo.mono (by omega))
    rw [map_sub, V_K o, ← b, map_add, inner_sub_right, inner_sub_right, inner_add_right, d, orth (er_eq x y) hi ((w2 y).pj (· = i)) lo,
      orth (er_eq x y) (o.an.mono fun _ => Nat.succ.inj) (n.an _) lo] at f
    rw [show V _ _ v = 0 by simpa using f] at a
    rw [show v = 0 by simpa using a, add_zero]
    exact hi.mono (by omega)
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
  have bγ : (Fintype.card X - 2 * t) * ∑ y, ‖γ y‖ ^ 2 ≤ (t + 2) / 2 * ‖ψ‖ ^ 2 := by
    have ar : ∀ a b (u : H X), an (a, b) (pj (fun D => x ∉ rows D) u) = pj (fun D => x ∉ rows D) (an (a, b) u)
        - if a = x then pj (fun D => x ∉ rows D) (an (a, b) u) else 0 := fun a b u => by
      ext C; by_cases c : (a, b) ∈ C <;> by_cases d : a = x <;> simp [an_ap, pj_ap, c, d, rows, eq_comm (a := x), -mem_image]
    have ac : ∀ y a b (u : H X), an (a, b) (pj (fun D => y ∉ cols D) u) = pj (fun D => y ∉ cols D) (an (a, b) u)
        - if b = y then pj (fun D => y ∉ cols D) (an (a, b) u) else 0 := fun y a b u => by
      ext C; by_cases c : (a, b) ∈ C <;> by_cases d : b = y <;> simp [an_ap, pj_ap, c, d, cols, eq_comm (a := y), -mem_image]
    have k : ∀ y, (Fintype.card X - 2 * t) * ‖γ y‖ ^ 2
        ≤ (Fintype.card X - j : ℝ)⁻¹ * (∑ a, ‖an (a, y) (e0 x ψ)‖ ^ 2 + ∑ b, ‖an (x, b) ψ‖ ^ 2) := fun y => by
      obtain ⟨v, v1, v2, v3⟩ := near (er_eq x y) (by linarith) (o.up (x := x) (y := y))
      have a : ‖γ y‖ ^ 2 ≤ ‖an (x, y) (up x ψ) - v‖ ^ 2 := by
        rw [show an (x, y) (up x ψ) - v = γ y + (an (x, y) (up x ψ) - γ y - v) by abel, nadd, inner_sub_right, g3 y _ (ov y) (g2 y),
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
    rw [mul_sum]
    refine (sum_le_sum fun y _ => k y).trans ?_
    rw [← mul_sum, sum_add_distrib, ← Fintype.sum_prod_type_right' fun a y => ‖an (a, y) (e0 x ψ)‖ ^ 2, r1, sum_const, card_univ,
      nsmul_eq_mul, inv_mul_le_iff₀ (by linarith), ← mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (show (Fintype.card X : ℝ) ≤ _ by nlinarith) (sq_nonneg _))
    nlinarith [sq_nonneg ‖e0 x ψ‖]
  have bω : ∀ y, ‖ω y‖ ^ 2 + ‖an (x, y) (up x ψ)‖ ^ 2 ≤ ‖an (x, y) (V univ univ (e0 x ψ))‖ ^ 2 + ‖γ y‖ ^ 2 := fun y => by
    have a := (iso (er_eq x y) h' j (by omega) _ (w1 y) (w2 y)).1
    have b := (iso (er_eq x y) h' (j + 1) (by omega) _ ((ov y).mono (by omega)) (g2 y)).1
    have c := nadd (γ y) (an (x, y) (up x ψ) - γ y)
    have d := nadd (V (univ.erase x) (univ.erase y) (φ y)) (V (univ.erase x) (univ.erase y) (an (x, y) (up x ψ) - γ y))
    rw [orth (er_eq x y) (ov y) (g2 y) ((g4 y).mono (by omega)), ← g5, ← map_add, add_sub_cancel, V_up] at d
    rw [g3 y _ (ov y) (g2 y), add_sub_cancel] at c
    rw [w3, ← g5] at a
    simp only [Complex.zero_re] at c d; linarith
  have b1 := sum_le_sum fun y (_ : y ∈ univ) => bω y
  rw [sum_add_distrib, sum_add_distrib, (up_row' ψ).norm, up_norm, (V_row x _).norm] at b1
  have ε : ∀ i m : ℝ, i ≤ t → Fintype.card X - 2 * t ≤ m → i / m ≤ t / (Fintype.card X - 2 * t) := fun i m a b =>
    div_le_div₀ (by linarith) a (by linarith) b
  have b2 : ‖V univ univ (ψ - e0 x ψ)‖ ^ 2 ≤ (1 + t / (Fintype.card X - 2 * t)) * ‖ψ - e0 x ψ‖ ^ 2 := by
    rw [← (V_row x _).norm, ← r1, mul_sum]
    refine sum_le_sum fun y _ => ?_
    rw [← V_an o.row, map_sub, an_e0, sub_zero]
    rcases j with _ | i
    · rw [show an (x, y) ψ = 0 by ext C; exact by_contra fun z => nomatch (o.an C z).2]; simp
    refine (iso (er_eq x y) (t := i) (by omega) (i + 1) le_rfl _ (o.an.mono (by omega)) (n.an _)).2.trans
      (mul_le_mul_of_nonneg_right (add_le_add le_rfl ?_) (sq_nonneg _))
    push_cast at j1; exact ε _ _ (by linarith) (by linarith)
  have q0 := (gform rfl o n (by rw [card_univ]; omega) fun k => x ∉ k.1).2
  have q1 := (gform rfl o n (by rw [card_univ]; omega) fun k => x ∈ k.1).1
  rw [← p1] at q1; rw [← p0, card_univ] at q0
  have q2 := mul_le_mul_of_nonneg_right (ε j (Fintype.card X - 2 * j) j1 (by linarith)) (sq_nonneg ‖e0 x ψ‖)
  rw [map_sub, nsub, ← inner_conj_symm, Complex.conj_re] at b2
  rw [map_sub, inner_sub_left, Complex.sub_re, nsq] at q1
  have := (le_div_iff₀' (by linarith)).2 bγ
  rw [← py] at this ⊢
  simp only [div_eq_mul_inv] at *
  linarith
theorem disj {s s' : ℕ → Prop} (a : On R Q s ψ) (b : On R Q s' χ) (d : ∀ i, s i → ¬ s' i) : ‖ψ + χ‖ ^ 2 = ‖ψ‖ ^ 2 + ‖χ‖ ^ 2 := by
  simp only [reg_norm, ← sum_add_distrib, PiLp.add_apply]
  refine sum_congr rfl fun D _ => ?_
  by_cases z : ψ D = 0
  · simp [z]
  · simp [show χ D = 0 from by_contra fun k => d _ (a D z).2 (b D k).2]
variable (h : 2 * t + 1 < Fintype.card X)
include h
theorem steps (j : ℕ) (l : j ≤ t + 1) : ∀ ψ, On univ univ (· < j) ψ → Nul ψ → ∃ γ ω : X → H X,
    (∀ y, On (univ.erase x) (univ.erase y) (· < j) (γ y) ∧ On (univ.erase x) (univ.erase y) (· + 1 < j) (ω y) ∧
      Nul (an (x, y) (up x ψ) - γ y + ω y) ∧ V (univ.erase x) (univ.erase y) (ω y) = V (univ.erase x) (univ.erase y) (γ y)) ∧
    ∑ y, ‖γ y‖ ^ 2 + ∑ y, ‖ω y‖ ^ 2 ≤ 2 * (t + 1) / (Fintype.card X - 2 * t) * ‖ψ‖ ^ 2 := by
  induction j with
  | zero =>
    intro ψ o _
    obtain rfl : ψ = 0 := by ext D; exact by_contra fun z => Nat.not_lt_zero _ (o D z).2
    exact ⟨0, 0, fun y => ⟨fun _ z => absurd rfl z, fun _ z => absurd rfl z, ⟨by simp, by simp⟩, rfl⟩, by simp⟩
  | succ j ih =>
    intro ψ o n
    have t1 := (o.pj (· = j)).mono fun _ a => a.2
    have t2 : On univ univ (· < j) _ := (o.pj (¬ · = j)).mono (by omega)
    obtain ⟨γ, ω, a, b⟩ := size1 (x := x) h (by omega) t1 (n.pj (· = j))
    obtain ⟨γ', ω', a', b'⟩ := ih (by omega) _ t2 (n.pj (¬ · = j))
    rw [cutp j ψ, disj t1 t2 (by omega)]
    refine ⟨γ + γ', ω + ω', fun y => ⟨((a y).1.mono (by omega)).add ((a' y).1.mono (by omega)),
      ((a y).2.1.mono (by omega)).add ((a' y).2.1.mono (by omega)), ?_, by
        simp only [Pi.add_apply, map_add, (a y).2.2.2, (a' y).2.2.2]⟩, ?_⟩
    · convert (a y).2.2.1.add (a' y).2.2.1 using 1
      simp only [Pi.add_apply, map_add]; abel
    · simp only [Pi.add_apply, fun y => disj (a y).1 (a' y).1 (by omega), fun y => disj (a y).2.1 (a' y).2.1 (by omega),
        sum_add_distrib]
      linarith
/-- δ. -/
def del (n t : ℕ) : ℝ := 2 * √((t + 1) / (n - 2 * t))
theorem core (o : On univ univ (· < t + 1) ψ) (n : Nul ψ) : Row x ((1 - 2 * Qx x) ψ) ∧ ∃ θ : Reg X (H X),
    (∀ y, On (univ.erase x) (univ.erase y) (· < t + 1) (θ y) ∧ Nul (θ y) ∧
      V (univ.erase x) (univ.erase y) (θ y) = an (x, y) (V univ univ ψ)) ∧
    ‖col (fun y => an (x, y)) ((1 - 2 * Qx x) ψ) - θ‖ ≤ del (Fintype.card X) t * ‖ψ‖ := by
  obtain ⟨γ, ω, a, b⟩ := steps (x := x) h _ le_rfl ψ o n
  have n1 : (2 * t + 2 : ℝ) ≤ Fintype.card X := by exact_mod_cast h
  rw [K_val o n]
  refine ⟨by simpa using o.row.sub (up_row' (-ψ)), WithLp.toLp 2 fun y => an (x, y) ψ + (an (x, y) (up x ψ) - γ y + ω y),
    fun y => ⟨(o.an.mono (by omega)).add ((o.up.sub (a y).1).add ((a y).2.1.mono (by omega))), (n.an _).add (a y).2.2.1, by
      simp only [map_add, map_sub, (a y).2.2.2, V_K o]; abel⟩, abs_le_of_sq_le_sq' ?_ (by unfold del; positivity) |>.2⟩
  rw [reg_norm, del, mul_pow, mul_pow, Real.sq_sqrt (div_nonneg (by positivity) (by linarith))]
  refine (sum_le_sum (g := fun y => 2 * (‖γ y‖ ^ 2 + ‖ω y‖ ^ 2)) fun y _ => ?_).trans ?_
  · simp only [PiLp.sub_apply, PiLp.add_apply, col_ap, map_add, map_sub, an_e0]
    rw [show ∀ a b c d : H X, a - 0 + b - (a + (b - c + d)) = c - d from fun _ _ _ _ => by abel]
    linarith [nsub (γ y) (ω y), nadd (γ y) (ω y), sq_nonneg ‖γ y + ω y‖]
  · rw [← mul_sum, sum_add_distrib]
    exact (mul_le_mul_of_nonneg_left b two_pos.le).trans_eq (by ring)
omit h in
theorem Row.col (a : Row x u) : ‖col (fun y => an (x, y)) u‖ = ‖u‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ((col_norm _ _).trans a.norm)
omit h in
theorem an_O (ph : X → ℂ) (a : Row x u) : an (x, y) (Oq x ph u) = ph y • an (x, y) u := by
  ext C
  simp only [an_ap, Oq, dg_ap, PiLp.smul_apply, smul_eq_mul, mul_ite, mul_zero]
  refine if_congr Iff.rfl rfl ?_
  by_cases z : u (insert (x, y) C) = 0
  · simp [z]
  · rw [if_pos (a _ z).1, one_y (a _ z).1 (mem_insert_self _ _)]
/-- Lemma 3(a), before the cap on the rest. -/
theorem record_call_uncapped {ph : X → ℂ} (hp : ∀ y, ‖ph y‖ = 1) (o : On univ univ (· < t + 1) ψ) (n : Nul ψ) (o' : On univ univ (· < t + 1) χ)
    (n' : Nul χ) (e : V univ univ χ = Oq x ph (V univ univ ψ)) :
    ‖χ - cq (Qx x) (Oq x ph) ψ‖ ≤ del (Fintype.card X) t * (‖χ‖ + ‖ψ‖) := by
  obtain ⟨r1, θ, a, b⟩ := core (x := x) h o n
  obtain ⟨r2, θ', a', b'⟩ := core (x := x) h o' n'
  have ec := er_card x
  have k : ∀ y, θ' y = ph y • θ y := fun y => by
    have := (iso (er_eq x y) (t := t) (by omega) _ le_rfl _ ((a' y).1.add ((a y).1.smul (-ph y)))
      ((a' y).2.1.add ((a y).2.1.smul _))).1
    rw [map_add, map_smul, (a y).2.2, (a' y).2.2, e, an_O ph (V_row x ψ), neg_smul, neg_smul, add_neg_cancel] at this
    exact add_neg_eq_zero.1 (by simpa using this)
  have u := Uni.refl (Qx_proj (x := x))
  have kk : (1 - 2 * Qx x) * (1 - 2 * Qx x) = 1 := by
    rw [show (1 - 2 * Qx x) * (1 - 2 * Qx x) = 1 - 4 * Qx x + 4 * (Qx x * Qx x) by noncomm_ring, Qx_proj.idem, sub_add_cancel]
  rw [show χ - cq (Qx x) (Oq x ph) ψ = (1 - 2 * Qx x) ((1 - 2 * Qx x) χ - Oq x ph ((1 - 2 * Qx x) ψ)) by
    rw [map_sub, ← Module.End.mul_apply _ _ χ, kk]; rfl]
  refine (uni_bd u _).trans ?_
  rw [one_mul, ← (r2.sub fun D z => r1 D fun k => z (by rw [Oq, dg_ap, k, mul_zero])).col, map_sub, mul_add]
  refine (norm_sub_le_norm_sub_add_norm_sub _ θ' _).trans (add_le_add b' (le_trans (le_of_eq ?_) b))
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), reg_norm, reg_norm]
  exact sum_congr rfl fun y _ => by
    rw [PiLp.sub_apply, PiLp.sub_apply, norm_sub_rev, col_ap, col_ap, an_O ph r1, k, ← smul_sub, norm_smul, hp, one_mul]
/-- Lemma 3(b), before K. -/
theorem held_pair_bound (o : On univ univ (· < t + 1) ψ) (n : Nul ψ) (e : ∀ π, V univ univ ψ π ≠ 0 → (x, y) ∈ π) :
    ‖pj (fun D => (x, y) ∉ D) ((1 - 2 * Qx x) ψ)‖ ≤ del (Fintype.card X) t * ‖ψ‖ := by
  obtain ⟨r1, θ, a, b⟩ := core (x := x) h o n
  have ec := er_card x
  refine le_trans ?_ b
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, ← Row.norm (x := x) fun D z => r1 D (pj_nz z).2,
    reg_norm]
  refine sum_le_sum fun y' _ => ?_
  rw [an_norm]
  by_cases c : y' = y
  · rw [← Module.End.mul_apply, pj_mul, pj_false fun D k => k.2 (c ▸ k.1)]; simp
  have := (iso (er_eq x y') (t := t) (by omega) _ le_rfl _ (a y').1 (a y').2.1).1
  rw [(a y').2.2, show an (x, y') (V univ univ ψ) = 0 by
    ext π; exact ite_eq_left_iff.2 fun _ => by_contra fun z => c (congrArg Prod.snd
      ((V_row x ψ _ z).1.2 (x, y') (mem_insert_self _ _) (x, y) (e _ z) (Or.inl rfl)))] at this
  rw [PiLp.sub_apply, show θ y' = 0 by simpa using this, sub_zero, col_ap, an_norm, ← Module.End.mul_apply, pj_comm]
  exact (pj_proj _).le _

end QueryEngine.IdealPermModel
