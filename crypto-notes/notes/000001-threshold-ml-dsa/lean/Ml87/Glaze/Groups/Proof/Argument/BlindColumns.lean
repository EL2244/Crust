import Ml87.Glaze.Groups.Proof.Argument.BlindLines
import Ml87.Glaze.Groups.Proof.Argument.Gaps
-- A copy of `Ml87.Glaze.Joined.Proof.Argument.BlindColumns` for keys on small groups.
/-! # The columns of a block: each matrix is held equally often, and the messages of honest columns have the simulator's distribution -/
noncomputable section
namespace Glaze.Game.Joined.Argument.Blinding
open Common hiding Vec
open Polynomial Function Classical
open Finset hiding image
open scoped ENNReal
open Glaze.Game.Argument (mean_bijective mean_given_unif two_lists coeff_poly coeffs_poly poly_inj poly_nil far_ne far_zero low_zero)
variable {Γ : Setting} {κ : Kind}

theorem column_cases (g : Fin κ.cols) : g = 0 ∨ (∃ r, g = rowCol r) ∨ (∃ j, ∃ c < 4, g = maskCol j c) ∨ κ.rows + 21 ≤ g.val := by
  by_cases z : g.val = 0
  · exact .inl (Fin.ext z)
  by_cases a : g.val ≤ κ.rows
  · exact .inr (.inl ⟨⟨g - 1, by omega⟩, Fin.ext (by rw [rowCol_val]; simp only; omega)⟩)
  by_cases b : g.val < κ.rows + 21
  · exact .inr (.inr (.inl ⟨⟨(g - 1 - κ.rows) / 4, by omega⟩, (g - 1 - κ.rows) % 4, by omega, Fin.ext (by rw [maskCol_val _ (by omega)]; simp only; omega)⟩))
  exact .inr (.inr (.inr (by omega)))
theorem maskOf_eq {S : Type} [CommRing S] [Algebra Score S] (e : S) (v : Fin κ.cols → S) (j) :
    maskOf e v j = ∑ c ∈ range 3, v (maskCol j c) * e ^ (17 * c) + v (maskCol j 3) * e ^ 37 := by
  rw [maskOf, sum_range_succ, if_neg (by norm_num)]
  exact congrArg (· + _) (sum_congr rfl fun c hc => by rw [if_pos (mem_range.1 hc)])
theorem maskOf_congr {S : Type} [CommRing S] [Algebra Score S] (e : S) {v v' : Fin κ.cols → S} (j) (h : ∀ c < 4, v (maskCol j c) = v' (maskCol j c)) :
    maskOf e v j = maskOf e v' j := sum_congr rfl fun c hc => by rw [h c (mem_range.1 hc)]
/-- The form of masks and last columns reads the columns after the rows alone. -/
theorem fair_congr {P P'} {c c' : Cols κ} (h : ∀ g, κ.rows < g.val → c' g = c g) (hP : P' (held c')) (fair : Fair P c) : Fair P' c' := by
  have m (j) {n} (hn : n < 4) : c' (maskCol j n) = c (maskCol j n) := h _ (by rw [maskCol_val j hn]; omega)
  refine ⟨hP, fun j => ⟨fun r hr => ?_, ?_⟩, fun g hg => (h g (by omega)).trans (fair.2.2 g hg)⟩
  · rw [m j (by norm_num), (fair.2.1 j).1 r hr]
  · rw [maskOf_congr (v' := fun g => poly (c g)) X j fun n hn => congrArg poly (m j hn), (fair.2.1 j).2]
theorem fair_blind {P} {c c' : Cols κ} (h : ∀ g ≠ 0, c' g = c g) (fair : Fair P c) : Fair P c' := by
  have ne {g : Fin κ.cols} (hg : 0 < g.val) : g ≠ 0 := fun e => by simp [e] at hg
  have same : held c' = held c := by funext x; rw [held, held, h _ (ne (by rw [rowCol_val]; omega))]
  exact fair_congr (fun g hg => h g (ne (by omega))) (by rw [same]; exact fair.1) fair

/-! ## Each matrix is held equally often -/
/-- Columns that hold the matrix `w` and nothing else. -/
def lift (w : Spot κ → Score) : Cols κ := fun g => if h : 0 < g.val ∧ g.val ≤ κ.rows then coeffs 22 (through fun c => w (⟨g - 1, by omega⟩, c)) else 0
theorem lift_far (w : Spot κ → Score) {g : Fin κ.cols} (h : κ.rows < g.val) : lift w g = 0 := dif_neg (by omega)
theorem held_add_lift (c : Cols κ) (a : Score) (w) : held (c + a • lift w) = held c + a • w := funext fun x => by
  have v := rowCol_val x.1
  have e : lift w (rowCol x.1) = coeffs 22 (through fun c => w (x.1, c)) :=
    (dif_pos (by omega)).trans (by simp only [v, Nat.add_sub_cancel_left])
  have := through_eval (n := 17) (by norm_num) (fun c => w (x.1, c)) x.2
  rw [← poly_coeffs (n := 22) ((natDegree_through (n := 16) (by norm_num) _).trans_lt (by norm_num)), ← e, poly_eval] at this
  simp only [held, poly_eval, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, sum_add_distrib, ← this, mul_sum, mul_left_comm]
theorem fair_lift {P P'} {c : Cols κ} (a : Score) (w) (fair : Fair P c) (h : P' (held c + a • w)) : Fair P' (c + a • lift w) :=
  fair_congr (fun g hg => by rw [Pi.add_apply, Pi.smul_apply, lift_far w hg, smul_zero, add_zero]) (by rwa [held_add_lift]) fair
theorem fair_zero : Fair (· = 0) (0 : Cols κ) :=
  ⟨funext fun _ => by simp [held, poly_nil], fun _ => ⟨fun _ _ => rfl, by simp [maskOf, poly_nil, overΩ_zero]⟩, fun _ _ => rfl⟩
theorem fair_exists {P : (Spot κ → Score) → Prop} (h : ∃ w, P w) : ∃ c, Fair P c :=
  h.elim fun w hw => ⟨_, fair_lift 1 w fair_zero (by rwa [fair_zero.1, zero_add, one_smul])⟩
theorem mean_fair {P : (Spot κ → Score) → Prop} (h : ∃ w, P w) (φ : Cols κ → ℝ≥0∞) : mean (given (Common.unif _) (Fair P)) φ =
    mean (given (Common.unif _) P) fun w => mean (given (Common.unif _) (Fair (· = 0))) fun c => φ (c + (1 : Score) • lift w) := by
  have := nonempty_subtype.2 h
  have := nonempty_subtype.2 (fair_exists h)
  have : Nonempty {c : Cols κ // Fair (· = 0) c} := ⟨⟨0, fair_zero⟩⟩
  have bij : Bijective fun u : {w // P w} × {c : Cols κ // Fair (· = 0) c} =>
      (⟨u.2.1 + (1 : Score) • lift u.1.1, fair_lift 1 _ u.2.2 (by rw [u.2.2.1, zero_add, one_smul]; exact u.1.2)⟩ : {c // Fair P c}) := by
    refine ⟨fun u u' e => ?_, fun c => ⟨(⟨_, c.2.1⟩, ⟨_, fair_lift (-1) (held c.1) c.2 (by simp)⟩), Subtype.ext (by simp)⟩⟩
    replace e : u.2.1 + (1 : Score) • lift u.1.1 = u'.2.1 + (1 : Score) • lift u'.1.1 := congrArg Subtype.val e
    have w := congrArg held e
    rw [held_add_lift, held_add_lift, u.2.2.1, u'.2.2.1, zero_add, zero_add, one_smul, one_smul] at w
    rw [w] at e
    exact Prod.ext (Subtype.ext w) (Subtype.ext (add_right_cancel e))
  simp only [mean_given_unif]
  rw [← mean_bijective bij, mean_unif_prod]

/-! ## The messages of the columns -/
/-- The columns whose values the verifier takes as they were sent. -/
def Free (g : Fin κ.cols) : Prop := g.val < κ.rows + 21 ∧ ∀ j, g ≠ maskCol j 0
theorem row_free (r : Fin κ.rows) : Free (rowCol r) := ⟨by rw [rowCol_val]; omega, fun j e => by
  have := congrArg Fin.val e
  rw [rowCol_val, maskCol_val _ (by norm_num)] at this; omega⟩
theorem mask_free (j) {c} (pos : c ≠ 0) (h : c < 4) : Free (maskCol j c : Fin κ.cols) := ⟨by rw [maskCol_val _ h]; omega, fun j' e => by
  have := congrArg Fin.val e
  rw [maskCol_val _ h, maskCol_val _ (by norm_num)] at this; omega⟩
variable (s : κ.Says) (γ : Fin 5 → Mix κ)
theorem solved_congr (q e) {v v' : Fin κ.cols → Score} (h : ∀ g, Free g → v g = v' g) : solved Γ s γ q e v = solved Γ s γ q e v' := funext fun g => by
  by_cases m : ∃ j, g = maskCol j 0
  · obtain ⟨j, rfl⟩ := m
    have a (c) (pos : c ≠ 0) (lt : c < 4) := h _ (mask_free j pos lt)
    simp only [solved_mask s γ q e _ j (show 0 < 4 by norm_num), if_true, h _ (row_free _), maskOf_eq, sum_range_succ, sum_range_zero,
      a 1 (by norm_num) (by norm_num), a 2 (by norm_num) (by norm_num), a 3 (by norm_num) (by norm_num)]
    ring
  · have m (j) : g ≠ maskCol j 0 := fun e => m ⟨j, e⟩
    simp only [solved, if_neg (m _)]
    split_ifs with last
    exacts [rfl, by rw [h g ⟨not_le.1 last, m⟩]]
/-- The quotients of the honest prover. -/
def quotients (Γ : Setting) (s : κ.Says) (γ : Fin 5 → Mix κ) (col : Cols κ) : Quotients :=
  fun j => coeffs 58 (maskOf X (fun g => poly (col g)) j + spread (mixed Γ s (γ j)) basis fun r => poly (col (rowCol r)) + added s r).divX
variable {s} {w : Spot κ → Score} (solves : Solves Γ s (w + offset s))
include solves
theorem honest_mask {col} (fair : Fair (· = w) col) (j) : maskOf X (fun g => poly (col g)) j =
    whole (mixed Γ s (γ j)) (quotients Γ s γ col j) - spread (mixed Γ s (γ j)) basis fun r => poly (col (rowCol r)) + added s r := by
  have := honest_gap s col (γ j) j (fair.2.1 j).2 (fair.1.symm ▸ solves)
  rw [gap, sub_right_comm, sub_eq_zero] at this
  exact this.symm
theorem honest_solved {col} (fair : Fair (· = w) col) (e) :
    solved Γ s γ (quotients Γ s γ col) e (fun g => (poly (col g)).eval e) = fun g => (poly (col g)).eval e := funext fun g => by
  unfold solved
  split_ifs with last
  · rw [fair.2.2 g last, poly_nil, eval_zero]
  · rw [sum_eq_zero fun j _ => ?_, add_zero]
    rw [← eval_maskOf, honest_mask γ solves fair j, eval_sub, eval_spread]
    simp only [eval_add, sub_self, ite_self]

section
variable {e : Fin 5 → Score} (inj : Injective e) (far : ∀ i, 2 ^ 20 ≤ (e i).val)
include inj far
omit solves in
theorem nodes_inj : Injective (Sum.elim (fun c : Fin 17 => ((c.val + 1 : ℕ) : Score)) e) :=
  (node_inj 17 (by norm_num)).sumElim inj fun c i => (far_ne (far i) (by omega)).symm
/-- Honest columns are fixed by their matrix, the blind column on `Ω`, the quotients and the values at the five points. -/
theorem columns_once {col col'} (fair : Fair (· = w) col) (fair' : Fair (· = w) col') (hq : quotients Γ s γ col = quotients Γ s γ col')
    (blind : ∀ c : Fin 17, (poly (col 0)).eval ((c.val + 1 : ℕ) : Score) = (poly (col' 0)).eval ((c.val + 1 : ℕ) : Score))
    (values : ∀ i g, (poly (col g)).eval (e i) = (poly (col' g)).eval (e i)) : col = col' := by
  have gap (g) : (poly (col g) - poly (col' g)).natDegree < 22 :=
    Nat.lt_succ_of_le ((natDegree_sub_le_of_le (natDegree_poly _) (natDegree_poly _)).trans (by norm_num))
  have known (g) (h : ∀ c : Fin 17, (poly (col g)).eval ((c.val + 1 : ℕ) : Score) = (poly (col' g)).eval ((c.val + 1 : ℕ) : Score)) : col g = col' g := by
    refine poly_inj (sub_eq_zero.1 (eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (nodes_inj inj far) (fun c => ?_) ?_))
    · rw [eval_sub, sub_eq_zero]
      rcases c with c | i
      exacts [h c, values i _]
    · rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; exact gap _
  have rows (r) : col (rowCol r) = col' (rowCol r) := known _ fun c => congrFun (fair.1.trans fair'.1.symm) (r, c)
  funext g
  rcases column_cases g with rfl | ⟨r, rfl⟩ | ⟨j, c, hc, rfl⟩ | h
  · exact known 0 blind
  · exact rows r
  · have h := honest_mask γ solves fair j
    simp only [hq, rows] at h
    rw [← honest_mask γ solves fair' j, maskOf_eq, maskOf_eq] at h
    obtain ⟨r, hr⟩ := low_zero (fair.2.1 j).1 (by norm_num)
    obtain ⟨r', hr'⟩ := low_zero (fair'.2.1 j).1 (by norm_num)
    obtain ⟨low, top⟩ := split_zero inj (fun i => far_zero (far i)) (fun c => poly (col (maskCol j c)) - poly (col' (maskCol j c))) 3 (r - r') (fun c _ => gap _)
      (fun c hc i => by rw [eval_sub, values, sub_self]) (by
        rw [hr, hr'] at h
        simp only [sub_mul, sum_sub_distrib]
        linear_combination h)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hc with hc | rfl
    · exact poly_inj (sub_eq_zero.1 (low c hc))
    · exact poly_inj (by rw [hr, hr', sub_eq_zero.1 top])
  · rw [fair.2.2 g h, fair'.2.2 g h]
set_option maxRecDepth 4000 in
/-- Each choice of the blind column on `Ω`, of quotients and of values at the free columns comes from honest columns. -/
theorem columns_onto (q : Quotients) (b : Fin 17 → Score) (v : Fin 5 → Fin κ.cols → Score) : ∃ col : Cols κ, Fair (· = w) col ∧ quotients Γ s γ col = q ∧
    (∀ c : Fin 17, (poly (col 0)).eval ((c.val + 1 : ℕ) : Score) = b c) ∧ ∀ i g, Free g → (poly (col g)).eval (e i) = v i g := by
  have ne (i) := far_zero (far i)
  choose p dp low high using fun (u : Fin 17 → Score) (g : Fin κ.cols) => two_lists univ univ (nodes_inj inj far) u (v · g)
  replace dp (u g) : (p u g).natDegree ≤ 21 := natDegree_le_iff_degree_le.2 (degree_lt_iff_le_pred.1 (dp u g))
  let rows (r : Fin κ.rows) := p (fun c => w (r, c)) (rowCol r) + added s r
  let M (j) := whole (mixed Γ s (γ j)) (q j) - spread (mixed Γ s (γ j)) basis rows
  choose B a dB da vB hB using fun j => split_any inj ne (fun c i => if c = 0 then (M j).eval (e i) - maskOf (e i) (v i) j + v i (maskCol j 0) else v i (maskCol j c)) 3
    (D := 8) (by norm_num) (M j) ((natDegree_sub_le_of_le (natDegree_whole ..) (natDegree_spread (fun r => natDegree_add_le_of_degree_le (dp ..)
      (natDegree_through (by norm_num) _)) (mixed_columnwise _ _ _))).trans_lt (by norm_num))
  let part (g : Fin κ.cols) : Score[X] := if g = 0 then p b 0 else if h : g.val - 1 < κ.rows then p (fun c => w (⟨g - 1, h⟩, c)) g else
    if h : g.val < κ.rows + 21 then (fun (j : Fin 5) c => if c < 3 then B j c else a j * X ^ 14) ⟨(g - 1 - κ.rows) / 4, by omega⟩ ((g - 1 - κ.rows) % 4) else 0
  have deg (g) : (part g).natDegree < 22 := by
    simp only [part]
    split_ifs
    exacts [Nat.lt_succ_of_le (dp ..), Nat.lt_succ_of_le (dp ..), dB .., (natDegree_mul_le_of_le (Nat.le_of_lt_succ (da _)) (natDegree_X_pow_le 14)).trans_lt (by norm_num), by simp]
  have ne₀ {g : Fin κ.cols} (hg : 0 < g.val) : g ≠ 0 := fun e => by simp [e] at hg
  have row (r) : part (rowCol r) = p (fun c => w (r, c)) (rowCol r) := by
    have v := rowCol_val r
    exact (if_neg (ne₀ (by omega))).trans ((dif_pos (by omega)).trans (by simp only [v, Nat.add_sub_cancel_left]))
  have mask (j c) (hc : c < 4) : part (maskCol j c) = if c < 3 then B j c else a j * X ^ 14 := by
    have v := maskCol_val (κ := κ) j hc
    exact (if_neg (ne₀ (by omega))).trans ((dif_neg (by omega)).trans ((dif_pos (by omega)).trans
      (congrArg₂ (fun (j : Fin 5) c => if c < 3 then B j c else a j * X ^ 14) (Fin.ext (by simp only; omega)) (by omega))))
  have total (j) : maskOf X part j = M j := by
    rw [hB j, maskOf_eq, mask j 3 (by norm_num), if_neg (by norm_num), mul_assoc, ← pow_add]
    exact congrArg (· + _) (sum_congr rfl fun c hc => by rw [mask j c ((mem_range.1 hc).trans (by norm_num)), if_pos (mem_range.1 hc)])
  have back (g) : poly (coeffs 22 (part g)) = part g := poly_coeffs (deg g)
  refine ⟨fun g => coeffs 22 (part g), ⟨funext fun c => ?_, fun j => ⟨fun r hr => ?_, ?_⟩, fun g hg => ?_⟩, funext fun j => funext fun k => ?_, fun c => ?_, fun i g free => ?_⟩
  · rw [held, back, row]; exact low _ _ c.2 (mem_univ _)
  · simp only [coeffs]; rw [mask j 3 (by norm_num), if_neg (by norm_num), coeff_mul_X_pow', if_neg (by omega)]
  · simp only [back]
    rw [total, overΩ_sub, overΩ_whole, overΩ_spread (w := w + offset s) (mixed_columnwise _ _ _) fun r c => by rw [eval_add, added_eval, low _ _ c (mem_univ _)]; rfl,
      eval_mixed, sum_eq_zero fun l _ => by rw [solves l, mul_zero]]
    ring
  · have : part g = 0 := (if_neg (ne₀ (by omega))).trans ((dif_neg (by omega)).trans (dif_neg (by omega)))
    simp only [this]; rfl
  · simp only [quotients, back]
    simp only [total, row, M, rows, sub_add_cancel]
    rw [coeffs, whole, coeff_divX, coeff_add, coeff_mul_X, coeff_C_succ, add_zero, coeff_poly]
  · rw [back]; exact (congrArg (Polynomial.eval _) (if_pos rfl)).trans (low _ _ c (mem_univ _))
  · rw [back]
    rcases column_cases g with rfl | ⟨r, rfl⟩ | ⟨j, c, hc, rfl⟩ | h
    · exact (congrArg (Polynomial.eval _) (if_pos rfl)).trans (high _ _ i (mem_univ _))
    · rw [row]; exact high _ _ i (mem_univ _)
    · have pos : c ≠ 0 := fun z => free.2 j (z ▸ rfl)
      have some (c) (hc : c < 3) := (congrArg (Polynomial.eval (e i)) ((mask j c (by omega)).trans (if_pos hc))).trans (vB j c hc i)
      rcases Nat.lt_succ_iff_lt_or_eq.1 hc with hc | rfl
      · rw [some c hc, if_neg pos]
      · have := congrArg (Polynomial.eval (e i)) (total j)
        rw [eval_maskOf, maskOf_eq, sum_congr rfl fun c hc => by rw [some c (mem_range.1 hc)]] at this
        simp only [sum_range_succ, sum_range_zero, maskOf_eq, if_true, one_ne_zero, two_ne_zero, if_false] at this
        exact mul_right_cancel₀ (pow_ne_zero 37 (ne i)) (by linear_combination this)
    · exact absurd free.1 (not_lt.2 h)
end

/-- **The columns.** For a matrix that meets the laws, the quotients are uniform, and the values at the points are those that the verifier solves from uniform values. -/
theorem columns (e : Quotients → Fin 5 → Score) (far : ∀ q, Injective (e q) ∧ ∀ i, 2 ^ 20 ≤ (e q i).val) (φ : Quotients → (Fin 5 → Fin κ.cols → Score) → ℝ≥0∞) :
    mean (given (Common.unif _) (Fair (· = w))) (fun col => φ (quotients Γ s γ col) fun i g => (poly (col g)).eval (e (quotients Γ s γ col) i)) =
      mean (Common.unif Quotients) fun q => mean (Common.unif (Fin 5 → Fin κ.cols → Score)) fun u => φ q fun i => solved Γ s γ q (e q i) (u i) := by
  let ρ : (Fin 5 → Fin κ.cols → Score) →+ Fin 5 → {g : Fin κ.cols // Free g} → Score := AddMonoidHom.mk' (fun v i g => v i g) fun _ _ => rfl
  refine two_messages (quotients Γ s γ) (fun col (c : Fin 17) => (poly (col 0)).eval ((c.val + 1 : ℕ) : Score))
    (fun col i g => (poly (col g)).eval (e (quotients Γ s γ col) i)) (fun q u i => solved Γ s γ q (e q i) (u i)) ρ
    (fun t => ⟨fun i g => if h : Free g then t i ⟨g, h⟩ else 0, ?_⟩) (fun _ fair => ?_) (fun _ _ _ h => ?_) (fun q b v => ?_) (fun col col' fair fair' hq blind values => ?_) φ
  · funext i g; exact dif_pos g.2
  · funext i; exact honest_solved γ solves fair _
  · funext i; exact solved_congr s γ _ _ fun g hg => congrFun (congrFun h i) ⟨g, hg⟩
  · obtain ⟨col, fair, rfl, blind, values⟩ := columns_onto γ solves (far q).1 (far q).2 q b v
    exact ⟨col, fair, rfl, funext blind, by funext i g; exact values i g g.2⟩
  · rw [← hq] at values
    exact columns_once γ solves (far _).1 (far _).2 fair fair' hq (congrFun blind) fun i g => congrFun (congrFun values i) g

end Glaze.Game.Joined.Argument.Blinding
