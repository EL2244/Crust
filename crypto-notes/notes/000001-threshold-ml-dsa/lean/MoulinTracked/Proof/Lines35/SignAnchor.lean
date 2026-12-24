import MoulinTracked.Proof.Lines35.SignWalk

open Finset Polynomial
open scoped Classical

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Lines35.Sign

open MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs35 MoulinTracked.Proof.Signs35.Names List

variable {ι Pt : Type} [Fintype ι] [DecidableEq ι] [Fintype Pt] [DecidableEq Pt] {XS : ℕ}

noncomputable def mk (O : Finset (ι × Fin XS)) (e : ι × Fin XS) : ℕ := if e ∈ O then 1 else 0
noncomputable def Nw (O : Finset (ι × Fin XS)) (W : ι × Fin XS → ℝ) (e : ι × Fin XS) : ℝ := if e ∈ O then 0 else W e
noncomputable def Cw (O : Finset (ι × Fin XS)) (e : ι × Fin XS) : ℝ := if e ∈ O then 1 else 0
noncomputable def Fw (O : Finset (ι × Fin XS)) (W : ι × Fin XS → ℝ) : ι × Fin XS → ℝ := Nw O W + Cw O

noncomputable def Tot (G : PLines ι Pt XS) (ws : List (ι × Fin XS → ℝ)) (b : Bool) (e : ι × Fin XS) : ℝ :=
  Wm G (fun _ => 0) ws b e fun _ _ => 1

structure Par (G : PLines ι Pt XS) (W : ι × Fin XS → ℝ) (ν K : ℕ) (μ : Bool → ℕ → ℕ) : Prop where
  nn : ∀ e, 0 ≤ W e
  le : ∀ e, W e ≤ ν
  long : ∀ b g e, 4 ≤ g → g ≤ K → (ν : ℝ) ^ 3 * Tot G (replicate (g - 3) W) b e ≤ μ b g

noncomputable def gap (ν f j : ℕ) : ℕ[X] := C ν ^ f * (C ν + X) ^ j

structure TauEq (ν m K : ℕ) (μ : Bool → ℕ → ℕ) (τ : ℕ → ℕ → Bool → ℕ[X]) : Prop where
  small : ∀ k f b, k ≤ 3 → f ≤ k → τ k f b = gap ν f (k - f)
  big : ∀ k f b, 4 ≤ k → k ≤ K → f ≤ 3 → τ k f b =
    ∑ d ∈ Ioc f 4, gap ν f (d - 1 - f) * (C m * X * τ (k - d) (4 - d) (fl b d)) +
      (∑ d ∈ Ioc 4 k, C (μ b (d - 1)) * (C m * X * τ (k - d) 0 (fl b d)) + C (μ b k))

variable {G : PLines ι Pt XS} {D ν K m : ℕ} {W : ι × Fin XS → ℝ} {μ : Bool → ℕ → ℕ} {O : Finset (ι × Fin XS)}

lemma Nw_nn (h : ∀ e, 0 ≤ W e) (e) : 0 ≤ Nw O W e := by unfold Nw; split_ifs; exacts [le_rfl, h e]
lemma Cw_nn (e) : 0 ≤ Cw O e := by unfold Cw; split_ifs <;> norm_num
lemma Fw_nn (h : ∀ e, 0 ≤ W e) (e) : 0 ≤ Fw O W e := add_nonneg (Nw_nn h e) (Cw_nn e)
lemma Tot_nn {ws} (h : Pos ws) (b e) : 0 ≤ Tot G ws b e := Wm_nn h b e fun _ _ => zero_le_one

lemma Wm_N (h : ∀ e, 0 ≤ W e) : ∀ (n b e) {g : ℕ → ℝ}, (∀ u, 0 ≤ g u) →
    Wm G (mk O) (replicate n (Nw O W)) b e (fun _ u => g u) ≤ g 0 * Tot G (replicate n W) b e
  | 0, _, _, _, _ => (mul_one _).ge
  | n + 1, b, e, g, hg => by
    simp only [Tot, replicate_succ, Wm, Finset.mul_sum]
    refine Finset.sum_le_sum fun e' _ => ?_
    rw [mul_left_comm (g 0)]
    refine mul_le_mul_of_nonneg_left ?_ (St_nn (G := G) b e e')
    by_cases he : e' ∈ O
    · rw [Nw, if_pos he, zero_mul]
      exact mul_nonneg (hg 0) (mul_nonneg (h e') (Tot_nn (G := G) (pos_rep h n) (!b) e'))
    · rw [Nw, if_neg he, mul_left_comm (g 0), mk, if_neg he]
      exact mul_le_mul_of_nonneg_left (Wm_N h n (!b) e' hg) (h e')

lemma lb_gap (hP : Par G W ν K μ) (f j : ℕ) : Forall₂ (LB (mk O)) (replicate f (Nw O W) ++ replicate j (Fw O W))
    (replicate f (C ν) ++ replicate j (C ν + X)) := by
  have r : ∀ {w P} n, LB (mk O) w P → Forall₂ (LB (mk O)) (replicate n w) (replicate n P) := fun n h => by
    induction n with
    | zero => exact .nil
    | succ n ih => exact .cons h ih
  refine rel_append (r f fun e => ⟨Nw_nn hP.nn e, ?_⟩) (r j fun e => ⟨Fw_nn hP.nn e, ?_⟩)
  · by_cases he : e ∈ O <;> simp [Nw, mk, he, hP.le e]
  · by_cases he : e ∈ O <;> simp [Fw, Nw, Cw, mk, he, hP.le e, coeff_X]

lemma gap_le (hG : Geo8 G D) (hP : Par G W ν K μ) {f j : ℕ} (h : f + j ≤ 3) (b e r) {g : ℕ → ℝ} (hg : ∀ u, 0 ≤ g u) :
    Cl G (mk O) (replicate f (Nw O W) ++ replicate j (Fw O W)) b e r g ≤ pr (gap ν f j) g := by
  have := short_le hG (lb_gap (O := O) hP f j) (by simpa using h) b e r hg
  rwa [prod_append, prod_replicate, prod_replicate] at this

lemma long_le (hG : Geo8 G D) (hP : Par G W ν K μ) {n : ℕ} (h4 : 4 ≤ n) (hK : n ≤ K) (b e r) {g : ℕ → ℝ}
    (hg : ∀ u, 0 ≤ g u) : Cl G (mk O) (replicate n (Nw O W)) b e r g ≤ μ b n * g 0 := by
  rw [show n = (n - 3) + 3 by omega, replicate_add, Cl_append, show n - 3 + 3 = n by omega]
  refine (Wm_mono (pos_rep (Nw_nn hP.nn) _) b e (Ψ := fun _ u => (ν : ℝ) ^ 3 * g u) fun e' u => ?_).trans ?_
  · have := gap_le (O := O) hG hP (f := 3) (j := 0) le_rfl (fl b (replicate (n - 3) (Nw O W)).length) e' r
      (g := fun v => g (v + u)) fun _ => hg _
    rw [gap, pow_zero, mul_one, ← C_pow, pr_C] at this
    simpa using this
  · refine (Wm_N hP.nn _ b e fun u => mul_nonneg (by positivity) (hg u)).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (hP.long b n e h4 hK) (hg 0)

lemma cut_le (hm : O.card ≤ m) {ws ws'} (hw : Pos ws) {b e r} {g : ℕ → ℝ} (hg : ∀ u, 0 ≤ g u) {P Q : ℕ[X]}
    (hP : ∀ a {h : ℕ → ℝ}, (∀ u, 0 ≤ h u) → Cl G (mk O) ws b e a h ≤ pr P h)
    (hQ : ∀ a {h : ℕ → ℝ}, (∀ u, 0 ≤ h u) → Cl G (mk O) ws' (fl b (ws.length + 1)) a r h ≤ pr Q h) :
    Cl G (mk O) (ws ++ Cw O :: ws') b e r g ≤ pr (P * (C m * X * Q)) g := by
  have h0 : ∀ u, 0 ≤ pr Q fun v => g (v + 1 + u) := fun u => pr_nonneg _ fun _ => hg _
  rw [show P * (C m * X * Q) = C m * (P * (X * Q)) by ring, pr_C_mul, pr_mul, Cl_cut]
  simp only [pr_X_mul]
  calc _ ≤ ∑ a, Cw O a * pr P fun u => pr Q fun v => g (v + 1 + u) := Finset.sum_le_sum fun a _ => by
        by_cases ha : a ∈ O
        · refine mul_le_mul_of_nonneg_left (le_trans (Wm_mono hw b e fun e' u => ?_) (hP a h0)) (Cw_nn a)
          rw [mk, if_pos ha]
          exact mul_le_mul_of_nonneg_left (hQ a fun _ => hg _) (St_nn _ _ _)
        · simp [Cw, ha]
    _ ≤ _ := by
        rw [← sum_mul]
        refine mul_le_mul_of_nonneg_right ?_ (pr_nonneg _ h0)
        simpa [Cw] using hm

theorem anchor_le (hG : Geo8 G D) (hP : Par G W ν K μ) (hm : O.card ≤ m) {τ} (hτ : TauEq ν m K μ τ) (r) :
    ∀ k, k ≤ K → ∀ f, f ≤ k → f ≤ 3 → ∀ (b e) {g : ℕ → ℝ}, (∀ u, 0 ≤ g u) →
      Cl G (mk O) (replicate f (Nw O W) ++ replicate (k - f) (Fw O W)) b e r g ≤ pr (τ k f b) g := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hK f hf h3 b e g hg
  by_cases hk : k ≤ 3
  · rw [hτ.small k f b hk hf]; exact gap_le hG hP (by omega) b e r hg
  have pN := fun n => pos_rep (Nw_nn (O := O) hP.nn) n
  have pF := fun n => pos_rep (Fw_nn (O := O) hP.nn) n
  have lng : ∀ i n, 4 ≤ n → n + i = k → Cl G (mk O) (replicate n (Nw O W) ++ replicate i (Fw O W)) b e r g ≤
      pr (∑ d ∈ Ioc n k, C (μ b (d - 1)) * (C m * X * τ (k - d) 0 (fl b d)) + C (μ b k)) g := by
    intro i
    induction i with
    | zero =>
      intro n h4 hn
      obtain rfl : n = k := hn
      rw [Ioc_self, sum_empty, zero_add, pr_C, replicate_zero, append_nil]
      exact long_le hG hP h4 hK b e r hg
    | succ i ihi =>
      intro n h4 hn
      rw [replicate_succ, Fw, Cl_split, ← Fw, ← singleton_append, ← append_assoc, ← replicate_succ',
        ← Finset.insert_Ioc_add_one_left_eq_Ioc (show n < k by omega), sum_insert (by simp), add_assoc, pr_add, add_comm]
      refine add_le_add ?_ (ihi (n + 1) (by omega) (by omega))
      refine cut_le hm (pN n) hg (fun a h hh => ?_) fun a h hh => ?_
      · rw [pr_C, Nat.add_sub_cancel]; exact long_le hG hP h4 (by omega) b e a hh
      · have := ih (k - (n + 1)) (by omega) (by omega) 0 (by omega) (by omega) (fl b (n + 1)) a hh
        rw [replicate_zero, nil_append, show k - (n + 1) - 0 = i by omega] at this
        rwa [length_replicate]
  have sht : ∀ j, f + j ≤ 4 → Cl G (mk O) ((replicate f (Nw O W) ++ replicate j (Fw O W)) ++
      (replicate (4 - f - j) (Nw O W) ++ replicate (k - 4) (Fw O W))) b e r g ≤
      pr (∑ d ∈ Ioc f (f + j), gap ν f (d - 1 - f) * (C m * X * τ (k - d) (4 - d) (fl b d)) +
        (∑ d ∈ Ioc 4 k, C (μ b (d - 1)) * (C m * X * τ (k - d) 0 (fl b d)) + C (μ b k))) g := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [replicate_zero, append_nil, ← append_assoc, ← replicate_add, show f + (4 - f - 0) = 4 by omega, add_zero,
        Ioc_self, sum_empty, zero_add]
      exact lng (k - 4) 4 le_rfl (by omega)
    | succ j ihj =>
      intro hj
      rw [replicate_succ', ← append_assoc (replicate f _), append_assoc, singleton_append, Fw, Cl_split, ← Fw,
        ← cons_append, ← replicate_succ, show 4 - f - (j + 1) + 1 = 4 - f - j by omega, ← add_assoc f,
        sum_Ioc_succ_top (Nat.le_add_right f j), add_right_comm, pr_add]
      refine add_le_add (ihj (by omega)) ?_
      refine cut_le hm ((pN f).append (pF j)) hg (fun a h hh => ?_) fun a h hh => ?_
      · rw [show f + j + 1 - 1 - f = j by omega]; exact gap_le hG hP (by omega) b e a hh
      · have := ih (k - (f + j + 1)) (by omega) (by omega) (4 - (f + j + 1)) (by omega) (by omega) (fl b (f + j + 1)) a hh
        rw [show k - (f + j + 1) - (4 - (f + j + 1)) = k - 4 by omega] at this
        rwa [length_append, length_replicate, length_replicate, show 4 - f - (j + 1) = 4 - (f + j + 1) by omega]
  have := sht (4 - f) (by omega)
  rw [show f + (4 - f) = 4 by omega, ← hτ.big k f b (by omega) hK h3, show 4 - f - (4 - f) = 0 by omega, replicate_zero,
    nil_append, append_assoc, ← replicate_add, show 4 - f + (k - 4) = k - f by omega] at this
  exact this

end MoulinTracked.Proof.Lines35.Sign
