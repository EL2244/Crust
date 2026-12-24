import Glaze.Game.Quantum.At228.Proof.Argument.ColumnsParts
/-! # The messages that honest columns give have the simulator's distribution -/
namespace Glaze.Game.At228.Argument
export Glaze.Game.Argument (coeff_poly coeffs_poly degree_lt_iff_le_pred far_vanish far_zero laws_columnwise natDegree_poly natDegree_through natDegree_vanish offset_else offset_later offset_leaf overΩ_C overΩ_add overΩ_sub poly_coeffs poly_inj sixteen_ne two_lists two_messages vanish_monic witness_else witness_leaf)
end Glaze.Game.At228.Argument
noncomputable section
namespace Glaze.Game.At228.Argument
open Common hiding Vec
open Polynomial Function Classical
open Finset hiding image
variable {Γ : Setting}

/-- The last column of a masking polynomial. -/
def IsLast (g : Fin 236) : Prop := ∃ j, g.val = (atOne j 10).val ∨ g.val = (atTwo j 3).val
theorem col_val (v : Fin 7 → Fin 236 → Score) (i) (g : Fin 236) : Values.col (v, 0) i (g.castLE (by norm_num)) = v i g := dif_pos g.2
theorem row_free (r : Fin 146) : ¬ IsLast (r.castLE (by norm_num)) := fun ⟨j, h⟩ => by
  rw [atOne_val j (by norm_num), atTwo_val j (by norm_num), Fin.val_castLE] at h; omega
theorem one_free (j) {c} (hc : c < 10) {g : Fin 236} (h : g.val = (atOne j c).val) : ¬ IsLast g := fun ⟨j', h'⟩ => by
  rw [atOne_val j' (by norm_num), atTwo_val j' (by norm_num), h, atOne_val j (by omega)] at h'; omega
theorem two_free (j) {c} (hc : c < 3) {g : Fin 236} (h : g.val = (atTwo j c).val) : ¬ IsLast g := fun ⟨j', h'⟩ => by
  rw [atOne_val j' (by norm_num), atTwo_val j' (by norm_num), h, atTwo_val j (by omega)] at h'; omega

/-- The identities fix the values of the last columns. -/
theorem identities_fix (t : Start Γ) (γ q) {e : Fin 7 → Score} (far : ∀ i, 2 ^ 20 ≤ (e i).val) {v v' : Fin 7 → Fin 236 → Score}
    (h : Identities t γ q e v) (h' : Identities t γ q e v') (same : ∀ i g, ¬ IsLast g → v i g = v' i g) : v = v' := by
  have free (i) (g : Fin 236) (lt : g.val < 236) (hg : ¬ IsLast ⟨g, lt⟩) : Values.col (v, 0) i g = Values.col (v', 0) i g :=
    (col_val v i ⟨g, lt⟩).trans ((same i _ hg).trans (col_val v' i ⟨g, lt⟩).symm)
  have rows (i) (r : Fin 146) := free i (r.castLE (by norm_num)) (r.2.trans (by norm_num)) (row_free r)
  funext i g
  by_cases last : IsLast g
  swap; · exact same i g last
  obtain ⟨j, hj⟩ := last
  obtain ⟨a, b⟩ := h j i
  obtain ⟨a', b'⟩ := h' j i
  simp only [rows] at a b
  rw [← col_val v, ← col_val v']
  rcases hj with hj | hj
  · have m := sub_right_injective (mul_left_cancel₀ (far_vanish (far i)) (a.trans a'.symm))
    rw [maskOne_eq, maskOne_eq, sum_congr rfl fun c hc => congrArg (· * e i ^ (16 * c))
      (free i (atOne j c) (by rw [atOne_val j (by have := mem_range.1 hc; omega)]; have := mem_range.1 hc; omega) (one_free j (mem_range.1 hc) rfl))] at m
    rw [show g.castLE (by norm_num) = atOne j 10 from Fin.ext hj]
    exact mul_right_cancel₀ (pow_ne_zero _ (far_zero (far i))) (add_left_cancel m)
  · have m := add_right_cancel (b.symm.trans b')
    rw [maskTwo_eq, maskTwo_eq, sum_congr rfl fun c hc => congrArg (· * e i ^ (16 * c))
      (free i (atTwo j c) (by rw [atTwo_val j (by have := mem_range.1 hc; omega)]; have := mem_range.1 hc; omega) (two_free j (mem_range.1 hc) rfl))] at m
    rw [show g.castLE (by norm_num) = atTwo j 3 from Fin.ext hj]
    exact mul_right_cancel₀ (pow_ne_zero _ (far_zero (far i))) (add_left_cancel m)

/-- The quotients of the honest prover. -/
def quotients (t : Start Γ) (γ : Fin 6 → Mix) (col : Fin 236 → Fin 23 → Score) : Quotients :=
  let P (g) := poly (col g); let rows (r : Fin 146) := P (r.castLE (by norm_num)) + added t.2.2.2.1 t.2.2.2.2.2.2 r
  (fun j => coeffs 183 (maskOne X P j + (γ j).rules rows /ₘ vanish), fun j => coeffs 59 (maskTwo X P j + spread ((γ j).laws Γ.ρ t.2.1) basis rows).divX)
theorem rules_div {p : Fin 146 → Score[X]} (hp : ∀ r, (p r).natDegree ≤ 22) (γ : Mix) : (γ.rules p /ₘ vanish).natDegree ≤ 182 := by
  have := natDegree_rules hp γ
  rw [natDegree_divByMonic _ vanish_monic, natDegree_vanish]; omega
theorem low_zero {a : Fin 23 → Score} {n : ℕ} (h : ∀ r : Fin 23, r.val < n → a r = 0) (hn : n ≤ 23) : ∃ r, poly a = r * X ^ n := by
  obtain ⟨r, hr⟩ := X_pow_dvd_iff.2 fun d (hd : d < n) => (coeff_poly a ⟨d, by omega⟩).trans (h _ hd)
  exact ⟨r, hr.trans (mul_comm ..)⟩

section
variable {e : Fin 7 → Score} (inj : Injective e) (far : ∀ i, 2 ^ 20 ≤ (e i).val)
include inj far
/-- Honest columns are fixed by their matrix, quotients and values at the seven points. -/
theorem columns_once (t : Start Γ) (γ) {κ col col'} (fair : Fair κ col) (fair' : Fair κ col') (matrix : ∀ c, held col c = held col' c)
    (hq : quotients t γ col = quotients t γ col') (values : ∀ i g, g.val < 236 → (poly (col g)).eval (e i) = (poly (col' g)).eval (e i)) :
    col = col' := by
  have ne (i) := far_zero (far i)
  have hP (col : Fin 236 → Fin 23 → Score) (g) : (poly (col g)).natDegree ≤ 22 := natDegree_poly _
  have gap (g) : (poly (col g) - poly (col' g)).natDegree < 23 :=
    Nat.lt_succ_of_le ((natDegree_sub_le_of_le (hP ..) (hP ..)).trans (by norm_num))
  have rows (r : Fin 146) : col (r.castLE (by norm_num)) = col' (r.castLE (by norm_num)) := by
    refine poly_inj (sub_eq_zero.1 (eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (nodes_inj inj far) (fun c => ?_) ?_))
    · rw [eval_sub, sub_eq_zero]
      rcases c with c | i
      · exact matrix (r, c)
      · exact values i _ (r.2.trans (by norm_num))
    · rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; exact gap _
  have hp := natDegree_rows col' t.2.2.2.1 t.2.2.2.2.2.2
  obtain ⟨q₁, q₂⟩ := Prod.mk.inj hq
  simp only [rows] at q₁ q₂
  have parts (n a b : ℕ) (at' : ℕ → Fin 236) (lt : ∀ c < n, (at' c).val < 236) (hab : a + b = 16 * n) (ha : a ≤ 23)
      (z : ∀ r : Fin 23, r.val < a → col (at' n) r = 0) (z' : ∀ r : Fin 23, r.val < a → col' (at' n) r = 0)
      (h : ∑ c ∈ range n, poly (col (at' c)) * X ^ (16 * c) + poly (col (at' n)) * X ^ b =
        ∑ c ∈ range n, poly (col' (at' c)) * X ^ (16 * c) + poly (col' (at' n)) * X ^ b) : ∀ c < n + 1, col (at' c) = col' (at' c) := by
    obtain ⟨r, hr⟩ := low_zero z ha
    obtain ⟨r', hr'⟩ := low_zero z' ha
    obtain ⟨low, top⟩ := split_zero inj ne (fun c => poly (col (at' c)) - poly (col' (at' c))) n (r - r') (fun c _ => gap _)
      (fun c hc i => by rw [eval_sub, values i _ (lt c hc), sub_self]) (by
        rw [hr, hr', mul_assoc, mul_assoc, ← pow_add, hab] at h
        simp only [sub_mul, sum_sub_distrib]
        linear_combination h)
    intro c hc
    rcases Nat.lt_succ_iff_lt_or_eq.1 hc with hc | rfl
    · exact poly_inj (sub_eq_zero.1 (low c hc))
    · exact poly_inj (by rw [hr, hr', sub_eq_zero.1 top])
  have one (j) : ∀ c < 11, col (atOne j c) = col' (atOne j c) := by
    refine parts 10 0 160 (atOne j) (fun c hc => by rw [atOne_val j (by omega)]; omega) rfl (by norm_num)
      (fun r hr => atOne_last j ▸ ((fair.2.1 j).1 r).1 hr) (fun r hr => atOne_last j ▸ ((fair'.2.1 j).1 r).1 hr) ?_
    have d (col : Fin 236 → Fin 23 → Score) := Nat.lt_succ_of_le (natDegree_add_le_of_degree_le (natDegree_maskOne (hP col) j) (rules_div hp (γ j)))
    have := congrArg poly (congrFun q₁ j)
    rw [poly_coeffs (d col), poly_coeffs (d col')] at this
    rw [← maskOne_eq X fun g => poly (col g), ← maskOne_eq X fun g => poly (col' g), add_right_cancel this]
  have two (j) : ∀ c < 4, col (atTwo j c) = col' (atTwo j c) := by
    refine parts 3 11 37 (atTwo j) (fun c hc => by rw [atTwo_val j (by omega)]; omega) rfl (by norm_num)
      (fun r hr => atTwo_last j ▸ ((fair.2.1 j).1 r).2 hr) (fun r hr => atTwo_last j ▸ ((fair'.2.1 j).1 r).2 hr) ?_
    rw [← maskTwo_eq X fun g => poly (col g), ← maskTwo_eq X fun g => poly (col' g)]
    have s := (fair.2.1 j).2
    have s' := (fair'.2.1 j).2
    have d (col : Fin 236 → Fin 23 → Score) :=
      natDegree_add_le_of_degree_le (natDegree_maskTwo (hP col) j) (natDegree_spread hp (laws_columnwise (γ j) Γ.ρ t.2.1))
    have := congrArg poly (congrFun q₂ j)
    rw [poly_coeffs (by rw [natDegree_divX_eq_natDegree_tsub_one]; have := d col; omega),
      poly_coeffs (by rw [natDegree_divX_eq_natDegree_tsub_one]; have := d col'; omega), divX_add, divX_add] at this
    generalize maskTwo X (fun g => poly (col g)) j = M at *
    generalize maskTwo X (fun g => poly (col' g)) j = M' at *
    have same := add_right_cancel this
    have u := congrArg overΩ (divX_mul_X_add M)
    have u' := congrArg overΩ (divX_mul_X_add M')
    rw [overΩ_add, overΩ_C, s, same] at u
    rw [overΩ_add, overΩ_C, s'] at u'
    rw [← divX_mul_X_add M, ← divX_mul_X_add M', same, mul_left_cancel₀ sixteen_ne (add_left_cancel (u.trans u'.symm))]
  funext g
  rcases column_cases g with ⟨r, rfl⟩ | ⟨j, c, hc, rfl⟩ | ⟨j, c, hc, rfl⟩ | h
  · exact rows r
  · exact one j c hc
  · exact two j c hc
  · rw [fair.2.2 g h, fair'.2.2 g h]

/-- Each matrix, quotients and values outside the last columns come from some columns of the honest form. -/
theorem columns_onto (t : Start Γ) (γ : Fin 6 → Mix) (q : Quotients) (m : Spot → Score) (v : Fin 7 → Fin 236 → Score) :
    ∃ col : Fin 236 → Fin 23 → Score, (∀ c, held col c = m c) ∧
      (∀ j : Fin 6, (∀ r : Fin 23, (r.val < 0 → col (Fin.ofNat _ (156 + 11 * j)) r = 0) ∧ (r.val < 11 → col (Fin.ofNat _ (215 + 4 * j)) r = 0)) ∧
        overΩ (maskTwo X (fun g => poly (col g)) j) = 0) ∧ (∀ g, 236 ≤ g.val → col g = 0) ∧ quotients t γ col = q ∧
      ∀ i (g : Fin 236), ¬ IsLast g → (poly (col (g.castLE (by norm_num)))).eval (e i) = v i g := by
  have ne (i) := far_zero (far i)
  choose p dp lowp highp using fun r : Fin 146 => two_lists univ univ (nodes_inj inj far) (fun c => m (r, c)) fun i => v i (r.castLE (by norm_num))
  replace dp (r) : (p r).natDegree ≤ 22 := natDegree_le_iff_degree_le.2 (degree_lt_iff_le_pred.1 (dp r))
  let rows (r : Fin 146) := p r + added t.2.2.2.1 t.2.2.2.2.2.2 r
  have hp (r) : (rows r).natDegree ≤ 22 := natDegree_add_le_of_degree_le (dp r) (natDegree_through (by norm_num) _)
  let S (j) := spread ((γ j).laws Γ.ρ t.2.1) basis rows
  have d₁ (j) : (poly (q.1 j)).natDegree ≤ 182 := natDegree_poly _
  have d₂ (j) : (poly (q.2 j)).natDegree ≤ 58 := natDegree_poly _
  choose A a dA da vA hA using fun j => split_any inj ne (fun c i => Values.col (v, 0) i (atOne j c)) 10 (D := 23) (by norm_num)
    (poly (q.1 j) - (γ j).rules rows /ₘ vanish)
    ((natDegree_sub_le_of_le (d₁ j) (rules_div hp (γ j))).trans_lt (by norm_num))
  choose B b dB db vB hB using fun j => split_any inj ne (fun c i => Values.col (v, 0) i (atTwo j c)) 3 (D := 12) (by norm_num)
    (poly (q.2 j) * X + C ((overΩ (S j) - overΩ (poly (q.2 j) * X)) / 16) - S j)
    ((natDegree_sub_le_of_le (natDegree_add_le_of_degree_le (natDegree_mul_le_of_le (d₂ j) natDegree_X_le)
      ((natDegree_C _).trans_le (Nat.zero_le _))) (natDegree_spread hp (laws_columnwise _ _ _))).trans_lt (by norm_num))
  have top {r : Score[X]} {D n : ℕ} (h : r.natDegree < D) (hn : D + n = 23) : (r * X ^ n).natDegree < 23 :=
    (natDegree_mul_le_of_le le_rfl (natDegree_X_pow_le n)).trans_lt (by omega)
  obtain ⟨col, hrows, one, two, last⟩ := assemble p (fun j c => if c < 10 then A j c else a j * X ^ 0) (fun j c => if c < 3 then B j c else b j * X ^ 11)
    (fun r => Nat.lt_succ_of_le (dp r)) (fun j c => by split_ifs; exacts [dA j c, top (da j) rfl])
    (fun j c => by split_ifs; exacts [dB j c, top (db j) rfl])
  have one' (j c) (hc : c < 10) : poly (col (atOne j c)) = A j c := (one j c (by omega)).trans (if_pos hc)
  have two' (j c) (hc : c < 3) : poly (col (atTwo j c)) = B j c := (two j c (by omega)).trans (if_pos hc)
  have oneLast (j) : poly (col (atOne j 10)) = a j * X ^ 0 := (one j 10 (by omega)).trans (if_neg (by omega))
  have twoLast (j) : poly (col (atTwo j 3)) = b j * X ^ 11 := (two j 3 (by omega)).trans (if_neg (by omega))
  have M₁ (j) : maskOne X (fun g => poly (col g)) j = poly (q.1 j) - (γ j).rules rows /ₘ vanish := by
    rw [hA j, maskOne_eq, oneLast, mul_assoc, ← pow_add, sum_congr rfl fun c hc => congrArg (· * X ^ (16 * c)) (one' j c (mem_range.1 hc))]
  have M₂ (j) : maskTwo X (fun g => poly (col g)) j = poly (q.2 j) * X + C ((overΩ (S j) - overΩ (poly (q.2 j) * X)) / 16) - S j := by
    rw [hB j, maskTwo_eq, twoLast, mul_assoc, ← pow_add, sum_congr rfl fun c hc => congrArg (· * X ^ (16 * c)) (two' j c (mem_range.1 hc))]
  refine ⟨col, fun c => ?_, fun j => ⟨fun r => ⟨fun hr => ?_, fun hr => ?_⟩, ?_⟩, last, ?_, fun i g free => ?_⟩
  · rw [held, hrows]; exact lowp c.1 c.2 (mem_univ _)
  · rw [atOne_last, ← coeff_poly (col _), oneLast, coeff_mul_X_pow', if_neg (by omega)]
  · rw [atTwo_last, ← coeff_poly (col _), twoLast, coeff_mul_X_pow', if_neg (by omega)]
  · rw [M₂, overΩ_sub, overΩ_add, overΩ_C, mul_div_cancel₀ _ sixteen_ne, add_sub_cancel, sub_self]
  · have back (a : Fin 59 → Score) (c : Score) : coeffs 59 (poly a * X + C c).divX = a := funext fun k => by
      rw [coeffs, coeff_divX, coeff_add, coeff_mul_X, coeff_C_succ, add_zero, coeff_poly]
    simp only [quotients, hrows, M₁, M₂, S, rows, sub_add_cancel, coeffs_poly, back]
  · rw [← col_val v]
    rcases column_cases (g.castLE (by norm_num)) with ⟨r, hr⟩ | ⟨j, c, hc, h⟩ | ⟨j, c, hc, h⟩ | h
    · rw [hr, hrows, highp r i (mem_univ _)]
      exact (col_val v i (r.castLE (by norm_num))).symm
    · have lt : c < 10 := lt_of_le_of_ne (by omega) fun e => free ⟨j, .inl (e ▸ congrArg Fin.val h)⟩
      rw [h, one' j c lt, vA j c lt]
    · have lt : c < 3 := lt_of_le_of_ne (by omega) fun e => free ⟨j, .inr (e ▸ congrArg Fin.val h)⟩
      rw [h, two' j c lt, vB j c lt]
    · exact absurd g.2 (not_lt.2 h)
end

theorem told_eq (b : Name Γ) (s f x w γ e col) : told b s f x w γ e col =
    let leaf : Opened := fun c => x c - held col c; let later : Later := fun c => w c - held col c
    let t := startOf b s f leaf later; let q := quotients t (γ t) col
    (leaf, later, q, fun i g => (poly (col (g.castLE (by norm_num)))).eval (e t q i)) := by
  simp only [told, quotients, startOf]
theorem columns : Columns := by
  refine ⟨fair_exists, fun Γ b s f x y γ e solves far => ext_mean fun φ => ?_⟩
  let T (a : Opened × Later × Quotients) := startOf b s f a.1 a.2.1
  let head (col : Fin 236 → Fin 23 → Score) : Opened × Later × Quotients :=
    let leaf : Opened := fun c => x.entries c - held col c; let later : Later := fun c => x.witness y c - held col c
    (leaf, later, quotients (startOf b s f leaf later) (γ (startOf b s f leaf later)) col)
  have key := two_messages (S := Fair x.1.κ) head (fun col i (g : Fin 236) => (poly (col (g.castLE (by norm_num)))).eval (e (T (head col)) (head col).2.2 i))
    (fun a => Identities (T a) (γ (T a)) a.2.2 (e (T a) a.2.2)) (fun v i (g : {g // ¬ IsLast g}) => v i g)
    (fun col fair => (identities_iff ..).2 fun j i => by
      have := honest_gaps (T (head col)) col (γ (T (head col)) j) j (fair.2.1 j).2 ((funext (held_add_offset fair y)).symm ▸ solves)
      dsimp only [head, quotients, T] at this ⊢
      exact ⟨congrArg (fun u : Score[X] × Score[X] => u.1.eval _) this |>.trans eval_zero,
        congrArg (fun u : Score[X] × Score[X] => u.2.eval _) this |>.trans eval_zero⟩)
    (fun a v v' h h' same => identities_fix _ _ _ (far ..).2 h h' fun i g hg => congrFun (congrFun same i) ⟨g, hg⟩)
    (fun a v => by
      obtain ⟨col, matrix, masks, last, hq, values⟩ := columns_onto (far (T a) a.2.2).1 (far (T a) a.2.2).2 (T a) (γ (T a)) a.2.2
        (fun c => x.witness y c - offset a.1 a.2.1 c) v
      have leaf : (fun c => x.entries c - held col c : Opened) = a.1 := funext fun c => by rw [matrix, witness_leaf, offset_leaf, sub_sub_cancel]
      have later : (fun c => x.witness y c - held col c : Later) = a.2.1 := funext fun c => by rw [matrix, offset_later, sub_sub_cancel]
      have whole : head col = a := by simp only [head, leaf, later]; exact Prod.ext rfl (Prod.ext rfl (by dsimp only; exact hq))
      refine ⟨col, ⟨fun c h h' => ?_, masks, last⟩, whole, ?_⟩
      · rw [matrix, offset_else _ _ h h', sub_zero, witness_else x y h h']
      · rw [whole]; exact funext fun i => funext fun g => values i g g.2)
    (fun col col' fair fair' same values => by
      have matrix (c) : held col c = held col' c := by
        by_cases h : IsLeaf c
        · exact sub_right_injective (congrFun (congrArg (·.1) same) ⟨c, h⟩)
        by_cases h' : IsLater c
        · exact sub_right_injective (congrFun (congrArg (·.2.1) same) ⟨c, h'⟩)
        rw [fair.1 c h h', fair'.1 c h h']
      rw [← same] at values
      refine columns_once (far (T (head col)) (head col).2.2).1 (far ..).2 (T (head col)) (γ (T (head col))) fair fair' matrix ?_
        fun i g lt => congrFun (congrFun values i) ⟨g, lt⟩
      have := congrArg (·.2.2) same
      simp only [head, ← matrix] at this
      exact this)
    fun a v => φ (a.1, a.2.1, a.2.2, v)
  simp only [mean_unif_prod] at key
  simp only [drawn, mean_map, mean_bind, told_eq, mean_unif_prod]
  exact key

end Glaze.Game.At228.Argument
