import ExactSeeds.Statement.Views
import Common.Tools.RoundingCount
import Common.Regularity.Proof.CellsRound
/-! # One coefficient as a pair of high bits and a distance, and the parts of a nonce

A value modulo `q` is fixed by its high bits `top` and by `κ`. The pairs that occur have `κ` in `[0, G)`, with one more pair
`(15, -1)` for the lone point. Cells, far values and passing values are intervals of `κ`, and so intervals modulo `q`. -/
noncomputable section
namespace ExactSeeds.Proof
open Classical Finset Common
open Common.Regularity (span mem_span card_span)

/-! ## The pair of high bits and `κ` -/

/-- The pairs of high bits and `κ` that occur. -/
def Valid (α : ZMod 16) (k : ℤ) : Prop := (0 ≤ k ∧ k < 523776) ∨ (k = -1 ∧ α = 15)
/-- The value with high bits `α` and with `κ = k`. -/
def point (α : ZMod 16) (k : ℤ) : Fq := ((523776 * (α.val : ℤ) + 261888 - k : ℤ) : Fq)

theorem both_range (w : Fq) : -1 ≤ both w ∧ both w ≤ 8380415 := by
  have h : ((4190208 : Fq) - 16 * w).val < 8380417 := ZMod.val_lt _
  simp only [both, q, Nat.cast_ofNat]
  split_ifs <;> omega
theorem both_cast (w : Fq) : ((both w : ℤ) : Fq) = 4190208 - 16 * w := by
  simp only [both]
  split_ifs with h
  · have e : ((((4190208 : Fq) - 16 * w).val : ℤ) : Fq) = (((q : ℕ) : ℤ) - 1 : ℤ) := by rw [h]
    rw [Int.cast_natCast, ZMod.natCast_zmod_val] at e
    rw [e, Int.cast_sub, Int.cast_natCast, ZMod.natCast_self, zero_sub, Int.cast_neg]
  · rw [Int.cast_natCast, ZMod.natCast_zmod_val]
theorem both_of_int {w : Fq} {x : ℤ} (h : (x : Fq) = 4190208 - 16 * w) (h0 : -1 ≤ x) (h1 : x ≤ 8380415) : both w = x := by
  have r := both_range w
  have := Regularity.dvd_of_cast ((both_cast w).trans h.symm)
  omega
theorem top_val (w : Fq) : ((top w).val : ℤ) = both w % 16 := ZMod.val_intCast (both w)
theorem both_eq (w : Fq) : both w = 16 * kappa w + (top w).val := by
  rw [top_val, kappa]; omega
theorem val16 (α : ZMod 16) : 0 ≤ (α.val : ℤ) ∧ (α.val : ℤ) < 16 := by
  have : α.val < 16 := ZMod.val_lt α
  omega
theorem eq_15 {α : ZMod 16} : α = 15 ↔ (α.val : ℤ) = 15 := by
  revert α; decide
theorem eq_0 {α : ZMod 16} : α = 0 ↔ (α.val : ℤ) = 0 := by
  revert α; decide
theorem valid (w : Fq) : Valid (top w) (kappa w) := by
  have r := both_range w
  have e := both_eq w
  have v := val16 (top w)
  rw [Valid, eq_15]; omega
theorem kappa_range (w : Fq) : -1 ≤ kappa w ∧ kappa w < 523776 := by
  have := valid w
  rw [Valid] at this; omega
theorem both_point {α : ZMod 16} {k : ℤ} (h : Valid α k) : both (point α k) = 16 * k + α.val := by
  have v := val16 α
  rw [Valid, eq_15] at h
  refine both_of_int ?_ (by omega) (by omega)
  rw [point]; push_cast
  linear_combination (α.val : Fq) * q_zero
theorem top_point {α : ZMod 16} {k : ℤ} (h : Valid α k) : top (point α k) = α := by
  rw [top, both_point h]; push_cast
  rw [show (16 : ZMod 16) = 0 from rfl]; simp
theorem kappa_point {α : ZMod 16} {k : ℤ} (h : Valid α k) : kappa (point α k) = k := by
  have v := val16 α
  rw [kappa, both_point h]; omega
theorem point_top_kappa (w : Fq) : point (top w) (kappa w) = w := by
  have e := both_cast w
  rw [both_eq] at e
  rw [point]; push_cast at e ⊢
  linear_combination 523776 * e + (w - 261888 + (kappa w : Fq)) * q_zero * (-1)
/-- High bits and `κ` fix the value. -/
theorem ext_top_kappa {w w' : Fq} (h : top w = top w') (h' : kappa w = kappa w') : w = w' := by
  rw [← point_top_kappa w, h, h', point_top_kappa]
theorem eq_point_iff {α : ZMod 16} {k : ℤ} (h : Valid α k) {w : Fq} : w = point α k ↔ top w = α ∧ kappa w = k :=
  ⟨fun e => e ▸ ⟨top_point h, kappa_point h⟩, fun ⟨a, b⟩ => a ▸ b ▸ (point_top_kappa w).symm⟩
/-- The values modulo `q` are the pairs that occur. -/
def pairs : Fq ≃ {x : ZMod 16 × ℤ // Valid x.1 x.2} where
  toFun w := ⟨(top w, kappa w), valid w⟩
  invFun x := point x.1.1 x.1.2
  left_inv := point_top_kappa
  right_inv x := Subtype.ext (Prod.ext (top_point x.2) (kappa_point x.2))
theorem point_sub (α : ZMod 16) (k e : ℤ) : point α k - e = point α (k + e) := by
  simp only [point]; push_cast; ring
theorem point_add (α : ZMod 16) (k e : ℤ) : point α k + e = point α (k - e) := by
  simp only [point]; push_cast; ring
theorem point_eq (α : ZMod 16) (k : ℤ) : point α k = 523776 * (α.val : Fq) + ((261888 - k : ℤ) : Fq) := by
  simp only [point]; push_cast; ring
theorem high_point (α : ZMod 16) {k : ℤ} (h0 : 0 ≤ k) (h1 : k < 523776) : useHint false (point α k) = α :=
  Regularity.hi_of (point_eq α k) (by omega) (by omega)
theorem low_point (α : ZMod 16) {k : ℤ} (h0 : 0 ≤ k) (h1 : k < 523776) : (decompose (point α k)).2 = 261888 - k :=
  Regularity.lo_of (point_eq α k) (by omega) (by omega)
/-- Off the lone point the high bits are the standard's. -/
theorem top_eq_high {w : Fq} (h : kappa w ≠ -1) : top w = useHint false w := by
  have r := kappa_range w
  conv_rhs => rw [← point_top_kappa w, high_point _ (by omega) r.2]
/-- Off the lone point `κ = γ₂ - LowBits(w)`. -/
theorem kappa_eq_low {w : Fq} (h : kappa w ≠ -1) : kappa w = 261888 - (decompose w).2 := by
  have r := kappa_range w
  conv_rhs => rw [← point_top_kappa w, low_point _ (by omega) r.2]
  ring
/-- A value whose low part is not the least has the standard's high bits and `κ = γ₂ - LowBits(w)`. -/
theorem top_kappa_of_low {w : Fq} (h : -261888 < (decompose w).2) :
    top w = useHint false w ∧ kappa w = 261888 - (decompose w).2 := by
  have r := abs_le.1 (abs_low_le w)
  refine (eq_point_iff (.inl (by omega))).1 ?_
  rw [point_eq, sub_sub_cancel]; exact high_add_low w

/-! ## Counts and intervals in a cell -/

/-- In a cell, a set of values of `κ` that occur is met once each. -/
theorem card_kappa (α : ZMod 16) (S : Finset ℤ) (hS : ∀ k ∈ S, Valid α k) :
    #{w : Fq | top w = α ∧ kappa w ∈ S} = #S := by
  refine card_bij (fun w _ => kappa w) (fun w hw => (mem_filter.1 hw).2.2) (fun w hw w' hw' e => ?_) fun k hk => ?_
  · exact ext_top_kappa ((mem_filter.1 hw).2.1.trans (mem_filter.1 hw').2.1.symm) e
  · exact ⟨point α k, mem_filter.2 ⟨mem_univ _, top_point (hS k hk), by rwa [kappa_point (hS k hk)]⟩, kappa_point (hS k hk)⟩
/-- The values of a cell with `κ` in `[a, a + n)` form an interval modulo `q`. -/
theorem mem_span_cell (α : ZMod 16) {a : ℤ} {n : ℕ} (h : ∀ k, a ≤ k → k < a + n → Valid α k) (w : Fq) :
    w ∈ span (523776 * α.val + 261889 - a - n) n ↔ top w = α ∧ a ≤ kappa w ∧ kappa w < a + n := by
  rw [mem_span]
  constructor
  · rintro ⟨j, j0, j1, rfl⟩
    have v := h (523776 * α.val + 261888 - j) (by omega) (by omega)
    have e := (eq_point_iff v (w := j)).1 (by rw [point, sub_sub_cancel])
    exact ⟨e.1, by omega, by omega⟩
  · rintro ⟨rfl, h0, h1⟩
    exact ⟨_, by omega, by omega, (point_top_kappa w).symm⟩
/-- A cell is an interval of `G` values, with one more in cell 15. -/
theorem cell_span (α : ZMod 16) (w : Fq) :
    top w = α ↔ w ∈ span (523776 * α.val - 261887) (if α = 15 then 523777 else 523776) := by
  have v := valid w
  split_ifs with h
  · have := mem_span_cell α (a := -1) (n := 523777) (fun k _ _ => by rw [Valid]; simp only [h, and_true]; omega) w
    rw [show 523776 * (α.val : ℤ) - 261887 = 523776 * α.val + 261889 - -1 - (523777 : ℕ) by omega, this]
    rw [Valid] at v; exact ⟨fun e => ⟨e, by omega⟩, And.left⟩
  · have := mem_span_cell α (a := 0) (n := 523776) (fun k _ _ => .inl (by omega)) w
    rw [show 523776 * (α.val : ℤ) - 261887 = 523776 * α.val + 261889 - 0 - (523776 : ℕ) by omega, this]
    refine ⟨fun e => ⟨e, ?_⟩, And.left⟩
    rw [e, Valid] at v; simp only [h, and_false, or_false] at v; omega
theorem card_cell (α : ZMod 16) : #{w : Fq | top w = α} = if α = 15 then 523777 else 523776 := by
  rw [← card_span (523776 * α.val - 261887) (n := if α = 15 then 523777 else 523776) (by split_ifs <;> decide)]
  exact congrArg card (ext fun w => by rw [mem_filter, cell_span]; simp)

/-! ## Kinds by ranges -/

theorem both_lone {w : Fq} : both w = -1 ↔ kappa w = -1 := by
  have r := both_range w
  rw [kappa]; omega
theorem distW_cases (w : Fq) :
    kappa w < 261888 ∧ distW w = kappa w ∨ 261888 ≤ kappa w ∧ distW w = kappa w - 523776 := by
  simp only [distW, G]; split_ifs <;> omega
theorem distY_cases (y : ℤ) : y ≤ 0 ∧ distY y = y + 524288 ∨ 0 < y ∧ distY y = y - 524288 := by
  simp only [distY]; split_ifs <;> omega
theorem kindW_cases (w : Fq) : kindW w = .lone ∧ kappa w = -1 ∨
    kindW w = .live ∧ (0 ≤ kappa w ∧ kappa w ≤ 511 ∨ 523267 ≤ kappa w ∧ kappa w ≤ 523775) ∨
    kindW w = .edge ∧ 523264 ≤ kappa w ∧ kappa w ≤ 523266 ∨ kindW w = .far ∧ 512 ≤ kappa w ∧ kappa w ≤ 523263 := by
  have r := kappa_range w
  have d := distW_cases w
  simp only [kindW, both_lone]
  split_ifs <;> simp only [true_and, false_and, or_false, false_or] <;> omega
theorem kindW_lone {w : Fq} : kindW w = .lone ↔ kappa w = -1 := by
  rcases kindW_cases w with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp only [h, reduceCtorEq, true_iff, false_iff] <;> omega
theorem kindW_live {w : Fq} :
    kindW w = .live ↔ 0 ≤ kappa w ∧ kappa w ≤ 511 ∨ 523267 ≤ kappa w ∧ kappa w ≤ 523775 := by
  rcases kindW_cases w with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp only [h, reduceCtorEq, true_iff, false_iff] <;> omega
theorem kindW_edge {w : Fq} : kindW w = .edge ↔ 523264 ≤ kappa w ∧ kappa w ≤ 523266 := by
  rcases kindW_cases w with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp only [h, reduceCtorEq, true_iff, false_iff] <;> omega
theorem kindW_far {w : Fq} : kindW w = .far ↔ 512 ≤ kappa w ∧ kappa w ≤ 523263 := by
  rcases kindW_cases w with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp only [h, reduceCtorEq, true_iff, false_iff] <;> omega
theorem kindY_cases {y : ℤ} (h0 : -524287 ≤ y) (h1 : y ≤ 524288) : kindY y = .live ∧ (y ≤ -523776 ∨ 523780 ≤ y) ∨
    kindY y = .edge ∧ 523777 ≤ y ∧ y ≤ 523779 ∨ kindY y = .far ∧ -523775 ≤ y ∧ y ≤ 523776 := by
  have d := distY_cases y
  simp only [kindY]
  split_ifs <;> simp only [true_and, false_and, or_false, false_or] <;> omega
theorem kindY_ne_lone (y : ℤ) : kindY y ≠ .lone := by
  simp only [kindY]; split_ifs <;> simp
theorem kindY_live {y : ℤ} (h0 : -524287 ≤ y) (h1 : y ≤ 524288) : kindY y = .live ↔ y ≤ -523776 ∨ 523780 ≤ y := by
  rcases kindY_cases h0 h1 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp only [h, reduceCtorEq, true_iff, false_iff] <;> omega
theorem kindY_edge {y : ℤ} (h0 : -524287 ≤ y) (h1 : y ≤ 524288) : kindY y = .edge ↔ 523777 ≤ y ∧ y ≤ 523779 := by
  rcases kindY_cases h0 h1 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp only [h, reduceCtorEq, true_iff, false_iff] <;> omega
theorem kindY_far {y : ℤ} (h0 : -524287 ≤ y) (h1 : y ≤ 524288) : kindY y = .far ↔ -523775 ≤ y ∧ y ≤ 523776 := by
  rcases kindY_cases h0 h1 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp only [h, reduceCtorEq, true_iff, false_iff] <;> omega
/-- The far values of a cell form an interval of `G - 1024` values. -/
theorem far_span (α : ZMod 16) (w : Fq) : top w = α ∧ kindW w = .far ↔ w ∈ span (523776 * α.val - 261375) 522752 := by
  have := mem_span_cell α (a := 512) (n := 522752) (fun k _ _ => .inl (by omega)) w
  rw [show 523776 * (α.val : ℤ) - 261375 = 523776 * α.val + 261889 - 512 - (522752 : ℕ) by omega, this, kindW_far]
  exact and_congr_right fun _ => by omega

/-! ## The table and the marks -/

theorem table_iff (x : ℤ) : Table (x : Fp) ↔ (x + 196) % 1021 < 393 := by
  have := ZMod.val_intCast (n := 1021) (x + 196)
  push_cast at this
  rw [Table]; omega
theorem refused_leakAt (k : Kind) (a e : ℤ) :
    Refused (leakAt k a e) ↔ k = .lone ∨ (k = .live ∧ (a + e + 196) % 1021 < 393) := by
  simp only [Refused, leakAt, ← table_iff]
  exact or_congr_right (and_congr_right fun h => by rw [if_pos h])
/-- A place of the low part passes exactly if `u = κ + e` lies in `[197, G - 197]`. -/
theorem passW_iff (w : Fq) {e : ℤ} (he : |e| ≤ 196) :
    ¬ Refused (leakAt (kindW w) (distW w) e) ↔ 197 ≤ kappa w + e ∧ kappa w + e ≤ 523579 := by
  have d := distW_cases w
  rw [abs_le] at he
  rw [refused_leakAt, kindW_lone, kindW_live]
  have r := kappa_range w
  omega
/-- A place of the nonce passes exactly if `|y + e| < γ₁ - β`. -/
theorem passY_iff {y e : ℤ} (h0 : -524287 ≤ y) (h1 : y ≤ 524288) (he : |e| ≤ 196) :
    ¬ Refused (leakAt (kindY y) (distY y) e) ↔ -524091 ≤ y + e ∧ y + e ≤ 524091 := by
  have d := distY_cases y
  rw [abs_le] at he
  rw [refused_leakAt, kindY_live h0 h1]
  simp only [kindY_ne_lone, false_or]
  omega
theorem mem_near {n : ℕ} (l : Leak n) (i) : i ∈ near l ↔ (l i).1 ≠ .far := by simp [near]
theorem leakAt_kind (k : Kind) (a e : ℤ) : (leakAt k a e).1 = k := rfl
/-- The near places do not read the shift. -/
theorem near_leakW (w : Vec 6 Fq) (e e' : Vec 6 ℤ) : near (leakW w e) = near (leakW w e') :=
  ext fun i => by rw [mem_near, mem_near, leakW, leakW, leakAt_kind, leakAt_kind]
theorem near_leakY {n : ℕ} (y e e' : Vec n ℤ) : near (leakY y e) = near (leakY y e') := rfl

/-! ## The two parts of a nonce -/

theorem keptOf_join (k : Vec 3 ℤ) (f : Vec 2 ℤ) : keptOf (join k f) = k := funext fun i => by
  have : i.val < 768 := i.2
  simp only [keptOf, join, this, dif_pos]
theorem freshOf_join (k : Vec 3 ℤ) (f : Vec 2 ℤ) : freshOf (join k f) = f := funext fun i => by
  simp only [freshOf, join, show ¬ 768 + i.val < 768 by omega, dif_neg, not_false_eq_true, Nat.add_sub_cancel_left]
theorem join_parts (y : Vec 5 ℤ) : join (keptOf y) (freshOf y) = y := funext fun i => by
  simp only [keptOf, freshOf, join]
  split_ifs with h
  · rfl
  · exact congrArg y (Fin.ext (by simp only; omega))
/-- A property holds at all places exactly if it holds at those of both parts. -/
theorem forall_parts {α : Type} (y : Vec 5 α) (P : α → Prop) :
    (∀ i, P (y i)) ↔ (∀ i, P (keptOf y i)) ∧ ∀ i, P (freshOf y i) := by
  refine ⟨fun h => ⟨fun _ => h _, fun _ => h _⟩, fun ⟨a, b⟩ i => ?_⟩
  by_cases h : i.val < 768
  · exact a ⟨i, h⟩
  · have := b ⟨i - 768, by have := i.2; omega⟩
    rwa [freshOf, show (⟨_, _⟩ : Fin (5 * 256)) = i from Fin.ext (by simp only; omega)] at this
theorem keptOf_leakY (y e : Vec 5 ℤ) : keptOf (leakY y e) = leakY (keptOf y) (keptOf e) := rfl
theorem freshOf_leakY (y e : Vec 5 ℤ) : freshOf (leakY y e) = leakY (freshOf y) (freshOf e) := rfl
theorem nonce_range {n : ℕ} {y : Vec n ℤ} (h : y ∈ (nonce n).support) (i) : -524287 ≤ y i ∧ y i ≤ 524288 := by
  have := boxInt_range h i
  omega
theorem nonce_apply {n : ℕ} (y : Vec n ℤ) :
    nonce n y = if ∀ i, -524287 ≤ y i ∧ y i ≤ 524288 then (1048576 : ENNReal)⁻¹ ^ (n * 256) else 0 := by
  rw [nonce, boxInt_apply]; norm_num
/-- A nonce is the join of a kept part and an independent fresh part. -/
theorem nonce_join : nonce 5 = (nonce 3).bind fun k => (nonce 2).map (join k) := by
  ext y
  rw [PMF.bind_apply, tsum_eq_single (keptOf y) fun k hk => ?_,
    map_apply_of_unique _ _ (join_parts y) fun f e => by rw [← e, freshOf_join]]
  · simp only [nonce_apply, forall_parts y fun x => -524287 ≤ x ∧ x ≤ 524288]
    by_cases a : ∀ i, -524287 ≤ keptOf y i ∧ keptOf y i ≤ 524288 <;>
      by_cases b : ∀ i, -524287 ≤ freshOf y i ∧ freshOf y i ≤ 524288 <;>
      simp only [a, b, implies_true, and_self, if_true, if_false, and_false, false_and, mul_zero, zero_mul, ← pow_add]
  · refine mul_eq_zero_of_right _ ((PMF.apply_eq_zero_iff _ _).2 fun h => hk ?_)
    obtain ⟨f, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
    exact (keptOf_join k f).symm
theorem mean_nonce_join (g : Vec 5 ℤ → ENNReal) :
    mean (nonce 5) g = mean (nonce 3) fun k => mean (nonce 2) fun f => g (join k f) := by
  rw [nonce_join, mean_bind]; simp only [mean_map]
end ExactSeeds.Proof
