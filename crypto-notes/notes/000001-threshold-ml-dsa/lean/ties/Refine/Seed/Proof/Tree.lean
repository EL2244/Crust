import Refine.Seed.Statement.Tree
import Refine.Seed.Proof.Pack

/-! # The plan, sets of parties, the tree and the rows -/

namespace Refine.Seed.Proof.Trees

open Aeneas Aeneas.Std Aeneas.Std.WP varve Refine.Seed Rust Result ControlFlow

/-! ## The plan -/

theorem width_val : setup.WIDTH.val = 21 := by unfold setup.WIDTH; rfl
theorem tail_val : setup.TAIL.val = 205 := by unfold setup.TAIL; rfl

theorem keyedBelow_le (p : setup.Plan) (u : ℕ) : keyedBelow p u ≤ p.count.val := by
  unfold keyedBelow; split
  · exact Nat.zero_le _
  · exact min_le_right ..

theorem padLen_cases (p : setup.Plan) (u : ℕ) : padLen p u = 21 ∨ padLen p u = 226 := by
  unfold padLen; split <;> simp

@[step] theorem rows_spec (p : setup.Plan) (h : PlanOk p) : setup.Plan.rows p ⦃ r => r.val = rowsOf p ⦄ := by
  obtain ⟨-, h1, h2, -⟩ := h
  have := usize_big
  unfold setup.Plan.rows rowsOf
  step*

@[step] theorem keyed_spec (p : setup.Plan) (k : Usize) (h : PlanOk p) (hk : k.val ≤ p.count.val) :
    setup.Plan.keyed p k ⦃ r => r.val = p.first.val + k.val * p.every.val ⦄ := by
  obtain ⟨-, -, -, h1, -, h2, -, h3, -⟩ := h
  have := usize_big
  have : k.val * p.every.val ≤ 2 ^ 14 * 2 ^ 16 := Nat.mul_le_mul (by omega) h3
  unfold setup.Plan.keyed
  step*

@[step] theorem keyed_below_spec (p : setup.Plan) (u : Usize) (h : PlanOk p) :
    setup.Plan.keyed_below p u ⦃ r => r.val = keyedBelow p u.val ⦄ := by
  obtain ⟨-, -, -, -, -, -, h1, -⟩ := h
  unfold setup.Plan.keyed_below keyedBelow
  step*
  have := Nat.div_le_self i1.val p.every.val
  scalar_tac

@[step] theorem rank_spec (p : setup.Plan) (u : Usize) (h : PlanOk p) :
    setup.Plan.rank p u ⦃ r => r.map (·.val) = rankOf p u.val ⦄ := by
  unfold setup.Plan.rank rankOf
  step as ⟨below, hb⟩
  split
  · step as ⟨i, hi⟩
    split
    · simp only [spec_ok]
      rw [if_pos ⟨hb ▸ ‹below < p.count›, by rw [← hb, ← hi, ‹i = u›]⟩, ← hb]; rfl
    · simp only [spec_ok]
      rw [if_neg (fun c => ‹¬ i = u› (UScalar.eq_of_val_eq (by rw [hi, hb]; exact c.2)))]; rfl
  · simp only [spec_ok]
    rw [if_neg (by rw [← hb]; scalar_tac)]; rfl

@[step] theorem pad_len_spec (p : setup.Plan) (u : Usize) (h : PlanOk p) :
    setup.Plan.pad_len p u ⦃ r => r.val = padLen p u.val ⦄ := by
  have hW := width_val
  have hT := tail_val
  unfold setup.Plan.pad_len padLen
  step as ⟨o, ho⟩
  rw [← ho, Option.isSome_map]
  step*

@[step] theorem pad_at_spec (p : setup.Plan) (u : Usize) (h : PlanOk p) (h1 : 1 ≤ u.val) (h2 : u.val ≤ rowsOf p + 1) :
    setup.Plan.pad_at p u ⦃ r => r.val = padAt p u.val ⦄ := by
  have hW := width_val
  have hT := tail_val
  have := usize_big
  have := keyedBelow_le p u.val
  have ⟨_, _, _, _, _⟩ := h
  unfold rowsOf at h2
  unfold setup.Plan.pad_at padAt
  step*

theorem padAt_le (p : setup.Plan) (h : PlanOk p) (u : ℕ) (h2 : u ≤ rowsOf p + 1) : padAt p u ≤ 2 ^ 25 := by
  have := keyedBelow_le p u
  have ⟨_, _, _, _, _⟩ := h
  unfold rowsOf at h2
  unfold padAt
  omega

@[step] theorem mask_at_spec (p : setup.Plan) (u : Usize) (h : PlanOk p) (h1 : 1 ≤ u.val) (h2 : u.val ≤ rowsOf p + 1) :
    setup.Plan.mask_at p u ⦃ r => r.val = maskAt p u.val ⦄ := by
  have hW := width_val
  have := usize_big
  have := padAt_le p h _ le_rfl
  have : rowsOf p ≤ 2 ^ 21 := by have ⟨_, _, _, _⟩ := h; unfold rowsOf; omega
  unfold setup.Plan.mask_at maskAt
  step*

@[step] theorem pairs_len_spec (p : setup.Plan) (h : PlanOk p) : setup.Plan.pairs_len p ⦃ r => r.val = pairsLen p ⦄ := by
  have := usize_big
  have : rowsOf p ≤ 2 ^ 21 := by have ⟨_, _, _, _⟩ := h; unfold rowsOf; omega
  unfold setup.Plan.pairs_len pairsLen
  step*

theorem cast_usize {ty : UScalarTy} (x : UScalar ty) (h : x.val < 2 ^ 32) : (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  rcases System.Platform.numBits_eq with e | e <;> simp only [UScalarTy.numBits, e] <;> omega

theorem size_big : 2 ^ 32 ≤ Usize.size := by
  rcases System.Platform.numBits_eq with e | e <;> simp only [Usize.size, Usize.numBits, UScalarTy.numBits, e] <;> omega

theorem one_shl (k : I32) (n : ℕ) (hk : k.val = n) (hn : n ≤ 31) :
    (1#usize <<< k : Result Usize) ⦃ r => r.val = 2 ^ n ⦄ := by
  have lt : 2 ^ n < Usize.size := lt_of_lt_of_le (Nat.pow_lt_pow_right (by norm_num) (by omega)) size_big
  step as ⟨r, hr⟩
  · rcases System.Platform.numBits_eq with e | e <;> omega
  · rw [hr, hk, Int.toNat_natCast, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt lt]

@[step] theorem valid_spec (p : setup.Plan) : setup.Plan.valid p ⦃ b => b = true ↔ PlanOk p ⦄ := by
  have := usize_big
  obtain ⟨a20, e20, v20⟩ := spec_imp_exists (one_shl 20#i32 20 rfl (by omega))
  obtain ⟨a14, e14, v14⟩ := spec_imp_exists (one_shl 14#i32 14 rfl (by omega))
  obtain ⟨a16, e16, v16⟩ := spec_imp_exists (one_shl 16#i32 16 rfl (by omega))
  unfold setup.Plan.valid PlanOk
  simp only [e20, e14, e16, bind_tc_ok]
  apply spec_bind (Pₘ := fun b : Bool => b = true ↔
    1 ≤ p.views.val ∧ p.views.val ≤ 2 ^ 20 ∧ p.spare.val ≤ 960 ∧ p.count.val ≤ 2 ^ 14)
  · split_ifs <;> simp only [spec_ok, decide_eq_true_eq, Bool.false_eq_true, false_iff] <;> scalar_tac
  intro s hs
  apply spec_bind (Pₘ := fun b : Bool => b = true ↔
    1 ≤ p.first.val ∧ p.first.val ≤ 2 ^ 20 ∧ 1 ≤ p.every.val ∧ p.every.val ≤ 2 ^ 16)
  · split_ifs <;> simp only [spec_ok, decide_eq_true_eq, Bool.false_eq_true, false_iff] <;> scalar_tac
  intro t ht
  split
  · have s := hs.1 ‹_›
    split
    · have t := ht.1 ‹_›
      have : (p.count.val - 1) * p.every.val ≤ 2 ^ 14 * 2 ^ 16 := Nat.mul_le_mul (by omega) t.2.2.2
      split
      · simp only [spec_ok, true_iff]
        exact ⟨s.1, s.2.1, s.2.2.1, s.2.2.2, t.1, t.2.1, t.2.2.1, t.2.2.2, .inl (by scalar_tac)⟩
      · have nz : p.count.val ≠ 0 := by scalar_tac
        step as ⟨i, hi⟩
        step as ⟨i1, hi1⟩
        step as ⟨i2, hi2⟩
        have e : i2.val = p.first.val + (p.count.val - 1) * p.every.val := by rw [hi2, hi1, hi]
        rw [decide_eq_true_iff, UScalar.le_equiv, e]
        exact ⟨fun c => ⟨s.1, s.2.1, s.2.2.1, s.2.2.2, t.1, t.2.1, t.2.2.1, t.2.2.2, .inr c⟩,
          fun c => c.2.2.2.2.2.2.2.2.resolve_left nz⟩
    · simp only [spec_ok, Bool.false_eq_true, false_iff]
      exact fun c => ‹¬ t = true› (ht.2 ⟨c.2.2.2.2.1, c.2.2.2.2.2.1, c.2.2.2.2.2.2.1, c.2.2.2.2.2.2.2.1⟩)
  · simp only [spec_ok, Bool.false_eq_true, false_iff]
    exact fun c => ‹¬ s = true› (hs.2 ⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1⟩)

/-- The loop of row finds the least a with x / 2^a below 32. -/
theorem row_loop_spec (x : U128) (hx : x.val < 2 ^ 65) :
    setup.Plan.row_loop x 0#usize ⦃ a => a.val ≤ 60 ∧ x.val / 2 ^ a.val < 32 ∧ (a.val = 0 ∨ 32 ≤ x.val / 2 ^ (a.val - 1)) ⦄ := by
  have := usize_big
  unfold setup.Plan.row_loop
  refine loop.spec_decr_nat (fun a => 60 - a.val) (fun a => a.val ≤ 60 ∧ (a.val = 0 ∨ 32 ≤ x.val / 2 ^ (a.val - 1))) _ _ _ ?_
    ⟨by simp, .inl rfl⟩
  rintro a ⟨h1, h2⟩
  unfold setup.Plan.row_loop.body
  step as ⟨i, hi⟩
  rw [Nat.shiftRight_eq_div_pow] at hi
  split
  · have big : 32 ≤ x.val / 2 ^ a.val := by scalar_tac
    have lt : a.val < 60 := by
      by_contra c
      have e : a.val = 60 := by omega
      rw [e] at big
      omega
    step as ⟨a1, ha1⟩
    refine ⟨by omega, .inr ?_, by omega⟩
    rw [ha1]; simpa using big
  · simp only [spec_ok]
    exact ⟨h1, by scalar_tac, h2⟩

theorem log_of_loop {x a : ℕ} (h1 : x / 2 ^ a < 32) (h2 : a = 0 ∨ 32 ≤ x / 2 ^ (a - 1)) :
    (if x < 32 then 0 else Nat.log 2 x - 4) = a := by
  rcases Nat.eq_zero_or_pos a with rfl | pos
  · rw [if_pos (by simpa using h1)]
  · have h3 : 32 ≤ x / 2 ^ (a - 1) := by omega
    rw [Nat.le_div_iff_mul_le (by positivity)] at h3
    rw [Nat.div_lt_iff_lt_mul (by positivity)] at h1
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    have one : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    simp only [Nat.add_sub_cancel] at h3
    rw [if_neg (by omega), (Nat.log_eq_iff (m := b + 5) (.inl (by omega))).2 ⟨by rw [pow_add]; omega, by
      rw [pow_add] at h1; rw [pow_add, pow_add]; omega⟩]
    omega

@[step] theorem row_spec (p : setup.Plan) (view : U64) (h : PlanOk p) :
    setup.Plan.row p view ⦃ r => r.map (·.val) = rowOfView p view.val ⦄ := by
  have := usize_big
  have ⟨_, _, _, _⟩ := h
  unfold setup.Plan.row rowOfView
  split
  · simp only [spec_ok]
    rw [if_pos (by scalar_tac)]; rfl
  · rw [if_neg (by scalar_tac)]
    step as ⟨i, hi⟩
    have ei : i.val = p.views.val := by rw [hi]; scalar_tac
    split
    · step as ⟨i1, hi1⟩
      rw [if_pos (by scalar_tac), hi1]
      simp only [Option.map_some]
      congr 1
      exact cast_usize _ (by scalar_tac)
    · rw [if_neg (by scalar_tac)]
      step as ⟨i1, hi1⟩
      have e1 : i1.val = p.views.val := by rw [hi1]; scalar_tac
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      have e3 : i3.val = view.val - p.views.val := by rw [hi3]; scalar_tac
      step as ⟨x, hx⟩
      have ex : x.val = view.val - p.views.val + 15 := by omega
      apply spec_bind (row_loop_spec x (by scalar_tac))
      rintro a ⟨a1, a2, a3⟩
      have la := log_of_loop a2 a3
      simp only [← ex, la]
      have low : 16 ≤ 16 * a.val + x.val / 2 ^ a.val := by
        rcases Nat.eq_zero_or_pos a.val with z | z
        · rw [z]; simp; scalar_tac
        · exact le_trans (by omega) (Nat.le_add_right _ _)
      step as ⟨i4, hi4⟩
      step as ⟨i5, hi5⟩
      rw [Nat.shiftRight_eq_div_pow] at hi5
      step as ⟨i6, hi6⟩
      have e6 : i6.val = x.val / 2 ^ a.val := by rw [hi6, cast_usize _ (by omega), hi5]
      step as ⟨i7, hi7⟩
      step as ⟨s, hs⟩
      have es : s.val = 16 * a.val + x.val / 2 ^ a.val - 16 := by omega
      rw [← es]
      split
      · step*
        rw [if_pos (by scalar_tac)]
        simp only [Option.map_some]
        congr 1
        omega
      · simp only [spec_ok]
        rw [if_neg (by scalar_tac)]; rfl

theorem keyedBelow_succ (p : setup.Plan) (h : PlanOk p) (u : ℕ) :
    keyedBelow p (u + 1) = keyedBelow p u + if (rankOf p u).isSome then 1 else 0 := by
  obtain ⟨-, -, -, -, -, -, he, -⟩ := h
  have r : (rankOf p u).isSome = true ↔
      keyedBelow p u < p.count.val ∧ p.first.val + keyedBelow p u * p.every.val = u := by
    unfold rankOf; split <;> simp [*]
  rw [if_congr r rfl rfl]
  unfold keyedBelow
  generalize p.first.val = a at *
  generalize p.every.val = e at *
  generalize p.count.val = c at *
  rcases lt_trichotomy u a with l | rfl | l
  · rw [if_pos (show u + 1 ≤ a by omega), if_pos l.le, if_neg (by omega)]
  · rw [if_neg (show ¬ u + 1 ≤ u by omega), if_pos le_rfl]
    rcases Nat.eq_zero_or_pos c with rfl | pos
    · simp
    · rw [if_pos ⟨pos, by simp⟩]; simp; omega
  · rw [if_neg (show ¬ u + 1 ≤ a by omega), if_neg (show ¬ u ≤ a by omega)]
    obtain ⟨m, rfl⟩ : ∃ m, u = a + 1 + m := ⟨u - a - 1, by omega⟩
    rw [show a + 1 + m + 1 - a - 1 = m + 1 by omega, show a + 1 + m - a - 1 = m by omega, Nat.succ_div]
    generalize hq : m / e = q
    have d1 : e * q ≤ m := hq ▸ Nat.mul_div_le m e
    have d2 : m < e * (q + 1) := hq ▸ Nat.lt_mul_div_succ m he
    have key : e ∣ m + 1 ↔ (q + 1) * e = m + 1 := by
      refine ⟨fun ⟨k, hk⟩ => ?_, fun w => ⟨q + 1, by rw [← w, Nat.mul_comm]⟩⟩
      have k1 : q < k := Nat.lt_of_mul_lt_mul_left (a := e) (by omega)
      have k2 : k ≤ q + 1 := Nat.le_of_mul_le_mul_left (c := e) (by omega) he
      rw [hk, show k = q + 1 by omega, Nat.mul_comm]
    by_cases s : q + 1 < c
    · rw [min_eq_left s.le]
      by_cases w : e ∣ m + 1
      · rw [if_pos w, if_pos ⟨s, by rw [key.1 w]; omega⟩]; omega
      · rw [if_neg w, if_neg fun z => w (key.2 (by omega))]; omega
    · rw [min_eq_right (show c ≤ q + 1 by omega), min_eq_right (by omega), if_neg fun z => absurd z.1 (lt_irrefl _)]; rfl

theorem rankOf_iff (p : setup.Plan) (h : PlanOk p) (u k : ℕ) :
    rankOf p u = some k ↔ k < p.count.val ∧ u = p.first.val + k * p.every.val := by
  obtain ⟨-, -, -, -, -, -, he, -⟩ := h
  constructor
  · unfold rankOf
    split
    · rename_i c
      rintro ⟨rfl⟩
      exact ⟨c.1, c.2.symm⟩
    · nofun
  · rintro ⟨hk, rfl⟩
    have e : keyedBelow p (p.first.val + k * p.every.val) = k := by
      unfold keyedBelow
      rcases Nat.eq_zero_or_pos k with rfl | pos
      · simp
      · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        have : (j + 1) * p.every.val = p.every.val * j + p.every.val := by ring
        rw [if_neg (by omega), show p.first.val + (j + 1) * p.every.val - p.first.val - 1 =
          p.every.val - 1 + p.every.val * j by omega, Nat.add_mul_div_left _ _ he, Nat.div_eq_of_lt (by omega)]
        omega
    rw [rankOf, e, if_pos ⟨hk, rfl⟩]

theorem keyedBelow_last (p : setup.Plan) (h : PlanOk p) : keyedBelow p (rowsOf p + 1) = p.count.val := by
  obtain ⟨-, -, -, -, -, -, he, -, hc⟩ := h
  rcases Nat.eq_zero_or_pos p.count.val with z | pos
  · have := keyedBelow_le p (rowsOf p + 1); omega
  · have hc := hc.resolve_left (by omega)
    unfold keyedBelow rowsOf
    rw [if_neg (by omega), min_eq_right]
    have : p.count.val - 1 ≤ (p.views.val + p.spare.val + 1 - p.first.val - 1) / p.every.val :=
      (Nat.le_div_iff_mul_le he).2 (by omega)
    omega

theorem layout : Layout := by
  intro p h
  refine ⟨fun view u e => ?_, fun view h1 h2 => ?_, rankOf_iff p h, fun u k e => ?_, ?_, fun u hu => ?_, ?_⟩
  · unfold rowOfView at e
    unfold rowsOf
    dsimp only at e
    split_ifs at e <;> obtain rfl := Option.some.inj e <;> omega
  · rw [rowOfView, if_neg (by omega), if_pos h2]
  · obtain ⟨hk, rfl⟩ := (rankOf_iff p h u k).1 e
    obtain ⟨-, -, -, -, h1, -, -, -, hc⟩ := h
    have hc := hc.resolve_left (by omega)
    have : k * p.every.val ≤ (p.count.val - 1) * p.every.val := Nat.mul_le_mul_right _ (by omega)
    omega
  · have ⟨_, _, _, _, _, _⟩ := h
    rw [padAt, keyedBelow, if_pos (by omega)]
  · rw [padAt, padAt, padLen, keyedBelow_succ p h]
    split <;> omega
  · rw [pairsLen, maskAt, padAt, keyedBelow_last p h]
    omega

/-! ## Sets of parties -/

theorem bits_sum (f : ℕ → Prop) [DecidablePred f] : ∀ n,
    ((List.range n).map fun b => if f b then 2 ^ b else 0).sum < 2 ^ n ∧
    ∀ b, ((List.range n).map fun b => if f b then 2 ^ b else 0).sum.testBit b = decide (b < n ∧ f b)
  | 0 => by simp
  | n + 1 => by
    obtain ⟨h1, h2⟩ := bits_sum f n
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    generalize ((List.range n).map fun b => if f b then 2 ^ b else 0).sum = S at *
    have top : S + (if f n then 2 ^ n else 0) < 2 ^ (n + 1) := by rw [pow_succ]; split <;> omega
    refine ⟨top, fun b => ?_⟩
    rcases lt_trichotomy b n with l | rfl | l
    · split
      · rw [Nat.add_comm, Nat.testBit_two_pow_add_gt l, h2]; simp [l, l.le]
      · rw [Nat.add_zero, h2]; simp [l, l.le]
    · split
      · rw [Nat.add_comm, Nat.testBit_two_pow_add_eq, h2]; simp [*]
      · rw [Nat.add_zero, h2]; simp [*]
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le top (Nat.pow_le_pow_right (by norm_num) l))]
      simp; omega

/-- Byte i of a set has bit b exactly for the party 8 i + b + 1. -/
theorem setBytes_getD (l : List ℕ) {i : ℕ} (hi : i < 16) :
    (setBytes l).getD i 0 < 256 ∧ ∀ b, ((setBytes l).getD i 0).testBit b = decide (b < 8 ∧ 8 * i + b + 1 ∈ l) := by
  rw [setBytes, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]
  exact bits_sum (fun b => 8 * i + b + 1 ∈ l) 8

theorem setBytes_length (l : List ℕ) : (setBytes l).length = 16 := by simp [setBytes]

/-- Sixteen bytes are the bytes of a set if they have its bits. -/
theorem eq_setBytes {x l : List ℕ} (hx : x.length = 16) (hb : ∀ i < 16, x.getD i 0 < 256)
    (h : ∀ i < 16, ∀ b < 8, (x.getD i 0).testBit b = decide (8 * i + b + 1 ∈ l)) : x = setBytes l := by
  apply List.ext_getElem (by rw [hx, setBytes_length])
  intro i h1 h2
  have hi : i < 16 := hx ▸ h1
  rw [← List.getD_eq_getElem _ 0 h1, ← List.getD_eq_getElem _ 0 h2]
  apply Nat.eq_of_testBit_eq
  intro b
  rw [(setBytes_getD l hi).2]
  by_cases c : b < 8
  · rw [h i hi b c]; simp [c]
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (hb i hi) (Nat.pow_le_pow_right (n := 2) (i := 8) (by norm_num) (by omega)))]
    simp [c]

theorem mem_setOf (b : List U8) (a j : ℕ) : j ∈ setOf b a ↔
    1 ≤ j ∧ j ≤ 128 ∧ (b.getD (a + (j - 1) / 8) 0#u8).val.testBit ((j - 1) % 8) = true := by
  unfold setOf
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨i, hi, e⟩
    split at e
    · obtain rfl := Option.some.inj e
      exact ⟨by omega, by have := List.mem_range.1 hi; omega, by simpa using ‹_›⟩
    · cases e
  · rintro ⟨h1, h2, h3⟩
    exact ⟨j - 1, List.mem_range.2 (by omega), by rw [if_pos h3]; congr 1; omega⟩

theorem setOf_rising (b : List U8) (a : ℕ) : (setOf b a).Pairwise (· < ·) := by
  unfold setOf
  refine List.Pairwise.filterMap _ ?_ List.pairwise_lt_range
  intro i j h x hx y hy
  split at hx <;> split at hy <;> simp_all
  omega

theorem window_getD (b : List U8) (a : ℕ) {i : ℕ} (hi : i < 16) :
    (((nats b).drop a).take 16).getD i 0 = (b.getD (a + i) 0#u8).val := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hi, if_true, List.getElem?_drop, nats, List.getElem?_map]
  cases b[a + i]? <;> rfl

theorem sets_match : SetsMatch := by
  refine ⟨fun b a => ⟨setOf_rising b a, fun j hj => ?_, fun h => (eq_setBytes ?_ ?_ ?_).symm⟩, fun l b a hl hr e => ?_⟩
  · have := (mem_setOf b a j).1 hj
    exact ⟨this.1, this.2.1⟩
  · simp [nats]; omega
  · intro i hi
    rw [window_getD b a hi]; scalar_tac
  · intro i hi k hk
    have m := mem_setOf b a (8 * i + k + 1)
    rw [show (8 * i + k + 1 - 1) / 8 = i by omega, show (8 * i + k + 1 - 1) % 8 = k by omega] at m
    rw [window_getD b a hi, Bool.eq_iff_iff]
    exact ⟨fun c => decide_eq_true (m.2 ⟨by omega, by omega, c⟩), fun c => (m.1 (of_decide_eq_true c)).2.2⟩
  · refine List.Pairwise.eq_of_mem_iff (setOf_rising b a) hl fun j => ?_
    rw [mem_setOf]
    by_cases c : 1 ≤ j ∧ j ≤ 128
    · have hi : (j - 1) / 8 < 16 := by omega
      rw [← window_getD b a hi, e, (setBytes_getD l hi).2, show 8 * ((j - 1) / 8) + (j - 1) % 8 + 1 = j by omega]
      simp [c, Nat.mod_lt]
    · exact ⟨fun w => absurd ⟨w.1, w.2.1⟩ c, fun w => absurd (hr j w) c⟩

@[step] theorem place_spec (l : Slice U16) (x : U16) :
    setup.place l x ⦃ r => r.map (·.val) = l.val.idxOf? x ⦄ := by
  unfold setup.place setup.place_loop
  refine span_scan stepsSize _ (fun k => ∀ j, (h : j < l.val.length) → j < k → l.val[j] ≠ x) _ _ _ (by simp) ?_ ?_
  · rintro i it it' - hi e h
    unfold setup.place_loop.body
    simp only [e, bind_tc_ok]
    have hi' : i.val < l.val.length := by scalar_tac
    step as ⟨a, ha⟩
    split
    · simp only [spec_ok]
      refine .inr ⟨_, rfl, ?_⟩
      symm
      rw [Option.map_some, List.idxOf?_eq_some_iff]
      exact ⟨hi', by rw [← ha]; assumption, fun j hj => h j (by omega) hj⟩
    · simp only [spec_ok]
      refine .inl ⟨trivial, fun j hj hk => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with c | rfl
      · exact h j hj c
      · rw [← ha]; assumption
  · rintro it it' e h
    unfold setup.place_loop.body
    simp only [e, bind_tc_ok]
    refine ⟨_, rfl, ?_⟩
    symm
    rw [Option.map_none, List.idxOf?_eq_none_iff]
    intro hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    exact h j hj (by simp; omega) rfl

@[step] theorem others_spec (n : Usize) (l : Slice U16) (h : n.val ≤ 128) :
    setup.others n l ⦃ r => nats r.val = (List.range' 1 n.val).filter (fun j => j ∉ nats l.val) ⦄ := by
  unfold setup.others setup.others_loop
  step as ⟨i, hi⟩
  have ei : i.val = n.val := by rw [hi]; scalar_tac
  step as ⟨i1, hi1⟩
  refine span_loop steps16 _ (fun k (v : alloc.vec.Vec U16) => 1 ≤ k ∧
    nats v.val = (List.range' 1 (k - 1)).filter (fun j => j ∉ nats l.val)) _ _ _ _ (by simp [nats]) ?_ ?_
  · rintro j it it' v - hj e ⟨h1, h2⟩
    unfold setup.others_loop.body
    simp only [e, bind_tc_ok]
    have hl : v.val.length ≤ j.val := by
      have := congrArg List.length h2
      have := List.length_filter_le (fun j => decide (j ∉ nats l.val)) (List.range' 1 (j.val - 1))
      rw [nats_length] at *
      simp only [List.length_range'] at *
      omega
    apply spec_bind (place_spec l j)
    intro o ho
    have none_iff : o.isNone = true ↔ j.val ∉ nats l.val := by
      rw [← Option.isNone_map (f := (·.val)), ho, Option.isNone_iff_eq_none, List.idxOf?_eq_none_iff]
      exact not_congr (List.mem_map_of_injective fun _ _ => UScalar.eq_of_val_eq).symm
    have next : List.range' 1 (j.val + 1 - 1) = List.range' 1 (j.val - 1) ++ [j.val] := by
      rw [show j.val + 1 - 1 = j.val - 1 + 1 by omega, List.range'_concat]; congr 2; omega
    rw [next, List.filter_append, ← h2]
    split
    · rename_i c
      step as ⟨v1, hv1⟩
      refine .inl ⟨_, rfl, by omega, ?_⟩
      rw [hv1, nats_concat, List.filter_cons_of_pos (by simpa using none_iff.1 c)]; rfl
    · rename_i c
      simp only [spec_ok]
      refine .inl ⟨_, rfl, by omega, ?_⟩
      rw [List.filter_cons_of_neg (by simpa using mt none_iff.2 c)]; simp
  · rintro it it' v e ⟨-, h2⟩
    unfold setup.others_loop.body
    simp only [e, bind_tc_ok]
    rw [show max (1#u16 : U16).val i1.val - 1 = n.val by simp; omega] at h2
    exact ⟨_, rfl, h2⟩

@[step] theorem set_bytes_spec (l : Slice U16) (h : ∀ j ∈ l.val, 1 ≤ j.val ∧ j.val ≤ 128) :
    setup.set_bytes l ⦃ r => nats r.val = setBytes (nats l.val) ⦄ := by
  unfold setup.set_bytes setup.set_bytes_loop
  refine index_loop _ (fun k (x : Std.Array U8 16#usize) => ∀ i < 16, ∀ b < 8,
    ((nats x.val).getD i 0).testBit b = decide (8 * i + b + 1 ∈ (nats l.val).take k)) _ _ _ _ (by simp) ?_ ?_ ?_
  · intro i hi b hb
    rw [nats_getD _ _ (by simpa using hi)]
    simp only [Array.repeat_val, List.getElem_replicate]
    simp
  · rintro k it it' x hk e hx
    unfold setup.set_bytes_loop.body
    simp only [e, bind_tc_ok]
    have hk' : k.val < l.val.length := by scalar_tac
    step as ⟨j, hj⟩
    have rj := h j (hj ▸ List.getElem_mem hk')
    step as ⟨i2, hi2⟩
    have e2 : i2.val = j.val := by rw [hi2]; scalar_tac
    step as ⟨bit, hbit⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step as ⟨i5, hi5⟩
    step as ⟨i6, hi6⟩
    step as ⟨i7, hi7⟩
    step as ⟨y, hy⟩
    refine ⟨_, rfl, fun i hi b hb => ?_⟩
    have lx : x.val.length = 16 := by simp
    have e4 : i4.val = 2 ^ i3.val := by
      have : 2 ^ i3.val ≤ 2 ^ 7 := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [hi4, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt]
      simp only [U8.size, U8.numBits, UScalarTy.numBits]; omega
    have next : (nats l.val).take (k.val + 1) = (nats l.val).take k.val ++ [j.val] := by
      rw [List.take_succ_eq_append_getElem (by rwa [nats_length]), hj]; simp [nats]
    rw [next, nats_getD _ _ (by simpa using hi), hy]
    have old := hx i hi b hb
    rw [nats_getD _ _ (by omega)] at old
    simp only [Array.set_val_eq, List.getElem_set, List.mem_append, List.mem_singleton]
    split
    · rename_i c
      have e6 : i6 = x.val[i] := by rw [hi6]; simp only [c]
      rw [hi7, UScalar.val_or, Nat.testBit_or, e6, old, e4, Nat.testBit_two_pow]
      rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact or_congr_right ⟨fun w => by omega, fun w => by omega⟩
    · rw [old, Bool.eq_iff_iff]; simp only [decide_eq_true_eq]
      exact ⟨.inl, fun w => w.resolve_right (by omega)⟩
  · rintro it it' x e hx
    unfold setup.set_bytes_loop.body
    simp only [e, bind_tc_ok]
    refine ⟨_, rfl, eq_setBytes (by simp [nats]) (fun i hi => ?_) fun i hi b hb => ?_⟩
    · rw [nats_getD _ _ (by simpa using hi)]; scalar_tac
    · rw [hx i hi b hb, List.take_of_length_le (by simp [nats])]

/-- The parties of the first k bits. -/
def setBelow (b : List U8) (a k : ℕ) : List ℕ := (List.range k).filterMap fun i =>
  if (b.getD (a + i / 8) 0#u8).val.testBit (i % 8) then some (i + 1) else none

@[step] theorem set_of_spec (b : Slice U8) (a n : Usize) (h : a.val + 16 ≤ b.length) :
    setup.set_of b a n ⦃ r => r.map (fun v => nats v.val) =
      if ∀ x ∈ setOf b.val a.val, x ≤ n.val then some (setOf b.val a.val) else none ⦄ := by
  have hM : setup.MAX_PARTIES.val = 128 := by unfold setup.MAX_PARTIES; rfl
  unfold setup.set_of setup.set_of_loop
  refine span_loop stepsSize _ (fun k (v : alloc.vec.Vec U16) => nats v.val = setBelow b.val a.val k ∧
    ∀ x ∈ setBelow b.val a.val k, x ≤ n.val) _ _ _ _ (by simp [setBelow, nats]) ?_ ?_
  · rintro k it it' v - hk e ⟨h1, h2⟩
    unfold setup.set_of_loop.body
    simp only [e, bind_tc_ok]
    have hl : v.val.length ≤ k.val := by
      have := congrArg List.length h1
      have := List.length_filterMap_le (fun i => if (b.val.getD (a.val + i / 8) 0#u8).val.testBit (i % 8) then some (i + 1) else none)
        (List.range k.val)
      simp only [nats, setBelow, List.length_map, List.length_range] at *
      omega
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step as ⟨i5, hi5⟩
    have bit : i5 = 1#u8 ↔ (b.val.getD (a.val + k.val / 8) 0#u8).val.testBit (k.val % 8) = true := by
      have e2 : b.val.getD (a.val + k.val / 8) 0#u8 = i2 := by
        rw [hi2, List.getD_eq_getElem _ _ (by scalar_tac)]; congr 1; omega
      have e5 : i5.val = i2.val >>> (k.val % 8) &&& 1 := by rw [hi5, UScalar.val_and, hi4, hi3]; rfl
      rw [e2, Nat.testBit, Nat.and_comm, ← e5, UScalar.eq_equiv]
      have : i5.val ≤ 1 := by rw [e5]; exact Nat.and_le_right
      simp; omega
    have next : setBelow b.val a.val (k.val + 1) = setBelow b.val a.val k.val ++
        if i5 = 1#u8 then [k.val + 1] else [] := by
      unfold setBelow
      rw [List.range_succ, List.filterMap_append]
      congr 1
      by_cases c : i5 = 1#u8
      · rw [if_pos c, List.filterMap_cons_some (by rw [if_pos (bit.1 c)])]; rfl
      · rw [if_neg c, List.filterMap_cons_none (by rw [if_neg (mt bit.2 c)])]; rfl
    rw [next]
    split
    · split
      · simp only [spec_ok]
        refine .inr ⟨_, rfl, (if_neg fun hn => ?_).symm⟩
        have := hn (k.val + 1) (List.mem_filterMap.2 ⟨k.val, List.mem_range.2 (by omega), by rw [if_pos (bit.1 ‹_›)]⟩)
        scalar_tac
      · step as ⟨i6, hi6⟩
        have e6 : i6.val = k.val := by rw [hi6]; scalar_tac
        step as ⟨i7, hi7⟩
        step as ⟨v1, hv1⟩
        refine .inl ⟨_, rfl, by rw [hv1, ← h1, ← e6, ← hi7]; simp [nats], ?_⟩
        rw [List.forall_mem_append, List.forall_mem_singleton]
        exact ⟨h2, by scalar_tac⟩
    · simp only [spec_ok]
      exact .inl ⟨_, rfl, by simpa using h1, by simpa using h2⟩
  · rintro it it' v e ⟨h1, h2⟩
    unfold setup.set_of_loop.body
    simp only [e, bind_tc_ok]
    rw [show max (0#usize : Usize).val setup.MAX_PARTIES.val = 128 by rw [hM]; rfl] at h1 h2
    exact ⟨_, rfl, by rw [Option.map_some, h1]; exact (if_pos h2).symm⟩

theorem sets : Sets := ⟨place_spec, others_spec, set_bytes_spec, set_of_spec⟩

/-! ## The tree, on any hash -/

section Math
variable {α : Type} [Zero α] (nd : α → α → α) (leaves : List α)

theorem log_leaf {h k : ℕ} (hk : k < 2 ^ h) : Nat.log 2 (2 ^ h + k) = h :=
  (Nat.log_eq_iff (.inr ⟨by norm_num, by positivity⟩)).2 ⟨by omega, by rw [pow_succ]; omega⟩

theorem nodeAt_leaf {k : ℕ} (hk : k < widthOf leaves.length) :
    nodeAt nd leaves (widthOf leaves.length + k) = leaves.getD k 0 := by
  unfold widthOf at *
  rw [nodeAt, if_neg (by positivity), log_leaf hk, Nat.sub_self, Nat.add_sub_cancel_left, subtree]

/-- A node above the leaves hashes its two children. -/
theorem nodeAt_inner {j : ℕ} (h1 : 1 ≤ j) (h2 : j < widthOf leaves.length) :
    nodeAt nd leaves j = nd (nodeAt nd leaves (2 * j)) (nodeAt nd leaves (2 * j + 1)) := by
  unfold widthOf at h2
  have lo := Nat.pow_log_le_self 2 (show j ≠ 0 by omega)
  have hi := Nat.lt_pow_succ_log_self (show 1 < 2 by norm_num) j
  have lt : Nat.log 2 j < Nat.clog 2 leaves.length := (Nat.pow_lt_pow_iff_right (by norm_num)).1 (lo.trans_lt h2)
  have e0 : Nat.log 2 (2 * j) = Nat.log 2 j + 1 :=
    (Nat.log_eq_iff (.inl (by omega))).2 ⟨by rw [pow_succ]; omega, by rw [pow_succ]; omega⟩
  have e1 : Nat.log 2 (2 * j + 1) = Nat.log 2 j + 1 :=
    (Nat.log_eq_iff (.inl (by omega))).2 ⟨by rw [pow_succ]; omega, by rw [pow_succ]; omega⟩
  rw [nodeAt, nodeAt, nodeAt, if_neg (by omega), if_neg (by omega), if_neg (by omega), e0, e1,
    show Nat.clog 2 leaves.length - Nat.log 2 j = Nat.clog 2 leaves.length - (Nat.log 2 j + 1) + 1 by omega, subtree, pow_succ]
  congr 2 <;> omega

theorem xor_one (i : ℕ) : i ^^^ 1 = if i % 2 = 0 then i + 1 else i - 1 := by
  split
  · exact Nat.xor_one_of_even (Nat.even_iff.2 ‹_›)
  · exact Nat.xor_one_of_odd (Nat.odd_iff.2 (by omega))

omit [Zero α] in
theorem children_pair (f : ℕ → α) (i : ℕ) : children i (f i) (f (i ^^^ 1)) = (f (2 * (i / 2)), f (2 * (i / 2) + 1)) := by
  rw [children, xor_one]
  split
  · rw [show 2 * (i / 2) = i by omega]
  · rw [show 2 * (i / 2) + 1 = i by omega, show 2 * (i / 2) = i - 1 by omega]

theorem log_half {i : ℕ} (h : 2 ≤ i) : Nat.log 2 i = Nat.log 2 (i / 2) + 1 := Nat.log_of_one_lt_of_le (by norm_num) h

theorem siblings_step (nodes : List α) {i : ℕ} (h : 2 ≤ i) :
    siblings nodes i = nodes.getD (i ^^^ 1) 0 :: siblings nodes (i / 2) := by
  rw [siblings, siblings, log_half h, List.range_succ_eq_map, List.map_cons, List.map_map]
  simp only [pow_zero, Nat.div_one]
  congr 1
  refine List.map_congr_left fun k _ => ?_
  simp only [Function.comp, Nat.succ_eq_add_one, Nat.div_div_eq_div_mul, pow_succ, Nat.mul_comm]

theorem siblings_low (nodes : List α) {i : ℕ} (h : i ≤ 1) : siblings nodes i = [] := by
  rw [siblings, Nat.log_of_lt (by omega)]; rfl

theorem siblings_length (nodes : List α) (i : ℕ) : (siblings nodes i).length = Nat.log 2 i := by simp [siblings]

theorem nodesOf_getD {i : ℕ} (h : i < 2 * widthOf leaves.length) : (nodesOf nd leaves).getD i 0 = nodeAt nd leaves i := by
  rw [nodesOf, List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map, List.getElem_range]

theorem rise_siblings : ∀ i, 1 ≤ i → i < 2 * widthOf leaves.length →
    rise nd i (nodeAt nd leaves i) (siblings (nodesOf nd leaves) i) = nodeAt nd leaves 1 := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro h1 h2
    rcases Nat.lt_or_ge i 2 with l | l
    · rw [siblings_low _ (by omega), rise, show i = 1 by omega]
    · rw [siblings_step _ l, rise, nodesOf_getD nd leaves (by rw [xor_one]; split <;> omega), children_pair,
        ← nodeAt_inner nd leaves (by omega) (by omega)]
      exact ih _ (by omega) (by omega) (by omega)

theorem rise_collides : ∀ (p : List α) (i : ℕ) (d : α), 1 ≤ i → i < 2 * widthOf leaves.length → p.length = Nat.log 2 i →
    d ≠ nodeAt nd leaves i → rise nd i d p = nodeAt nd leaves 1 → ∃ j < p.length,
      children (i / 2 ^ j) (rise nd i d (p.take j)) (p.getD j 0) ≠
        (nodeAt nd leaves (2 * (i / 2 ^ (j + 1))), nodeAt nd leaves (2 * (i / 2 ^ (j + 1)) + 1)) ∧
      nd (children (i / 2 ^ j) (rise nd i d (p.take j)) (p.getD j 0)).1
          (children (i / 2 ^ j) (rise nd i d (p.take j)) (p.getD j 0)).2 =
        nd (nodeAt nd leaves (2 * (i / 2 ^ (j + 1)))) (nodeAt nd leaves (2 * (i / 2 ^ (j + 1)) + 1))
  | [], i, d, h1, _, hl, hd, hr => by
    have : i < 2 := by
      by_contra c
      rw [log_half (by omega)] at hl
      simp at hl
    rw [show i = 1 by omega] at hd
    exact absurd hr hd
  | s :: p, i, d, h1, h2, hl, hd, hr => by
    have l : 2 ≤ i := by
      by_contra c
      rw [Nat.log_of_lt (by omega)] at hl
      simp at hl
    rw [log_half l, List.length_cons] at hl
    rw [rise] at hr
    by_cases c : nd (children i d s).1 (children i d s).2 = nodeAt nd leaves (i / 2)
    · refine ⟨0, by simp, ?_, ?_⟩ <;> simp only [pow_zero, Nat.div_one, List.take_zero, rise, List.getD_cons_zero, zero_add, pow_one]
      · intro e
        rw [← children_pair, children, children] at e
        split at e
        · exact hd (Prod.mk.inj e).1
        · exact hd (Prod.mk.inj e).2
      · rw [c, nodeAt_inner nd leaves (by omega) (by omega)]
    · obtain ⟨j, hj, e⟩ := rise_collides p (i / 2) _ (by omega) (by omega) (by omega) c hr
      refine ⟨j + 1, by simpa using hj, ?_⟩
      simpa only [List.take_succ_cons, rise, List.getD_cons_succ, Nat.div_div_eq_div_mul, ← pow_succ'] using e

end Math

theorem paths : Paths := by
  intro nd leaves k hk
  have pos : 1 ≤ widthOf leaves.length := Nat.one_le_two_pow
  refine ⟨nodeAt_leaf nd leaves hk, ?_, fun d p hc hd => ?_⟩
  · rw [climbOf, if_pos (siblings_length ..), ← nodeAt_leaf nd leaves hk, rise_siblings nd leaves _ (by omega) (by omega)]
  · unfold climbOf at hc
    split at hc
    · exact rise_collides nd leaves p _ d (by omega) (by omega) ‹_› (by rwa [nodeAt_leaf nd leaves hk]) (Option.some.inj hc)
    · cases hc

/-! ## The tree on the code -/

@[step] theorem width_spec (n : Usize) (h : n.val ≤ 2 ^ 30) : tree.width n ⦃ w => w.val = widthOf n.val ⦄ := by
  have := usize_big
  unfold tree.width tree.width_loop
  refine loop.spec_decr_nat (fun w => 2 ^ 31 - w.val) (fun w => ∃ k, w.val = 2 ^ k ∧ k ≤ Nat.clog 2 n.val) _ _ _ ?_
    ⟨0, by simp, Nat.zero_le _⟩
  rintro w ⟨k, hw, hk⟩
  unfold tree.width_loop.body
  split
  · have lt : 2 ^ k < n.val := by scalar_tac
    step as ⟨w1, h1⟩
    have pos : 0 < 2 ^ k := by positivity
    exact ⟨⟨k + 1, by rw [h1, hw, pow_succ], (Nat.lt_clog_iff_pow_lt (by norm_num)).2 lt⟩, by omega⟩
  · simp only [spec_ok]
    have le : n.val ≤ 2 ^ k := by scalar_tac
    rw [hw, widthOf, le_antisymm hk ((Nat.clog_le_iff_le_pow (by norm_num)).2 le)]

theorem widthOf_le {n : ℕ} (h : n ≤ 2 ^ 30) : widthOf n ≤ 2 ^ 30 :=
  Nat.pow_le_pow_right (by norm_num) ((Nat.clog_le_iff_le_pow (by norm_num)).2 h)
theorem le_widthOf (n : ℕ) : n ≤ widthOf n := Nat.le_pow_clog (by norm_num) n
theorem widthOf_pos (n : ℕ) : 1 ≤ widthOf n := Nat.one_le_two_pow

theorem digs_getD (l : List (Std.Array U8 48#usize)) {i : ℕ} (h : i < l.length) : (l.map dig).getD i 0 = dig l[i] := by
  rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map]

@[step] theorem path_spec (nodes : Slice (Std.Array U8 48#usize)) (k : Usize) (h : nodes.length % 2 = 0)
    (hk : k.val < nodes.length / 2) :
    tree.path nodes k ⦃ r => r.val.map dig = siblings (nodes.val.map dig) (nodes.length / 2 + k.val) ⦄ := by
  have := usize_big
  unfold tree.path tree.path_loop
  step as ⟨i1, hi1⟩
  step as ⟨i0, hi0⟩
  have e0 : i0.val = nodes.length / 2 + k.val := by scalar_tac
  have short : (siblings (nodes.val.map dig) i0.val).length < 64 := by
    rw [siblings_length]
    exact Nat.log_lt_of_lt_pow' (by norm_num) (by have := usize_small; scalar_tac)
  rw [← e0]
  refine loop.spec_decr_nat (fun x => x.2.val) (fun x => x.2.val < nodes.length ∧
    x.1.val.map dig ++ siblings (nodes.val.map dig) x.2.val = siblings (nodes.val.map dig) i0.val) _ _ _ ?_
    ⟨by scalar_tac, by simp⟩
  rintro ⟨out, i⟩ ⟨h1, h2⟩
  dsimp only at h1 h2
  unfold tree.path_loop.body
  split
  · have two : 2 ≤ i.val := by scalar_tac
    have hl : out.val.length < 64 := by
      have := congrArg List.length h2
      rw [List.length_append, List.length_map] at this
      omega
    step as ⟨j, hj⟩
    have ej : j.val = i.val ^^^ 1 := by rw [hj]; simp
    have lj : j.val < nodes.val.length := by rw [ej, xor_one]; split <;> scalar_tac
    step as ⟨a, ha⟩
    step as ⟨out1, ho⟩
    step as ⟨i2, hi2⟩
    refine ⟨by omega, ?_, by omega⟩
    rw [← h2, siblings_step _ two, ho, hi2, ← ej, digs_getD _ lj, ha]
    simp
  · simp only [spec_ok]
    rw [← h2, siblings_low _ (by scalar_tac), List.append_nil]

theorem dig_zero : dig (Std.Array.repeat 48#usize 0#u8) = 0 := by
  funext i
  simp only [dig, Array.repeat_val, List.getElem!_eq_getElem?_getD]
  rw [List.getElem?_replicate, if_pos (by simp)]
  rfl

theorem getD_set {l : List Dig} {i : ℕ} (h : i < l.length) (a : Dig) (j : ℕ) :
    (l.set i a).getD j 0 = if i = j then a else l.getD j 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  split
  · simp
  · rfl

theorem build_spec [varve.Ext] {H : Digests} (hH : DigestsAre H) (leaves : Slice (Std.Array U8 48#usize))
    (h : leaves.length ≤ 2 ^ 30) :
    tree.build leaves ⦃ r => r.val.map dig = nodesOf H.node (leaves.val.map dig) ⦄ := by
  have := usize_big
  unfold tree.build
  generalize hL : leaves.val.map dig = L
  have lL : L.length = leaves.val.length := by rw [← hL, List.length_map]
  step as ⟨w, hw⟩
  have ew : w.val = widthOf L.length := by rw [hw, lL]; simp
  have w1 := widthOf_le (lL ▸ h : L.length ≤ 2 ^ 30)
  have w2 := le_widthOf L.length
  have w3 := widthOf_pos L.length
  step as ⟨n, hn⟩
  apply spec_bind (alloc.vec.from_elem_spec _ _ n (array_clone _))
  rintro nodes ⟨hv, -⟩
  unfold tree.build_loop0
  apply spec_bind (index_loop _ (fun k (x : alloc.vec.Vec (Std.Array U8 48#usize)) => x.val.length = 2 * w.val ∧
      ∀ i, (x.val.map dig).getD i 0 = if w.val ≤ i ∧ i < w.val + k then L.getD (i - w.val) 0 else 0)
    (fun x => x.val.length = 2 * w.val ∧ ∀ i, (x.val.map dig).getD i 0 = if w.val ≤ i then L.getD (i - w.val) 0 else 0)
    _ _ _ (by simp) ?_ ?_ ?_)
  · rintro x ⟨lx, hx⟩
    unfold tree.build_loop1
    refine index_loop _ (fun k (x : alloc.vec.Vec (Std.Array U8 48#usize)) => 1 ≤ k ∧ x.val.length = 2 * w.val ∧
      ∀ i < 2 * w.val, (x.val.map dig).getD i 0 = if w.val < i + k then nodeAt H.node L i else 0) _ _ _ _
      (by simp; omega) ?_ ?_ ?_
    · refine ⟨by simp, lx, fun i hi => ?_⟩
      rw [hx]
      by_cases c : w.val ≤ i
      · rw [if_pos c, if_pos (by simp; omega), ← nodeAt_leaf H.node L (by omega)]
        congr 1; omega
      · rw [if_neg c, if_neg (by simp; omega)]
    · rintro k it it' x hk e ⟨k1, lx, hx⟩
      unfold tree.build_loop1.body
      simp only [e, bind_tc_ok]
      step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      step as ⟨a, ha⟩
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step as ⟨a1, ha1⟩
      apply spec_bind (hH.1 a a1)
      intro a2 ha2
      step as ⟨old, back, hold, hback⟩
      have ea : dig a = nodeAt H.node L (2 * i.val) := by
        rw [ha, ← digs_getD _ (by omega), hx _ (by omega), if_pos (by omega), hi1]
      have ea1 : dig a1 = nodeAt H.node L (2 * i.val + 1) := by
        rw [ha1, ← digs_getD _ (by omega), hx _ (by omega), if_pos (by omega), hi3, hi2]
      refine ⟨_, rfl, by omega, by simp [hback, lx], fun j hj => ?_⟩
      rw [hback, alloc.vec.Vec.set_val_eq, List.map_set, getD_set (by simp; omega), ha2, ea, ea1,
        ← nodeAt_inner H.node L (by omega) (by omega), hx j hj]
      split
      · rw [if_pos (by omega), ‹i.val = j›]
      · exact if_congr (by omega) rfl rfl
    · rintro it it' x e ⟨-, lx, hx⟩
      unfold tree.build_loop1.body
      simp only [e, bind_tc_ok]
      refine ⟨_, rfl, List.ext_getElem (by simp [nodesOf, lx, ew]) fun i h1 h2 => ?_⟩
      have hi : i < 2 * w.val := by simpa [lx] using h1
      rw [← List.getD_eq_getElem _ 0 h1, ← List.getD_eq_getElem _ 0 h2, hx i hi, nodesOf_getD _ _ (by omega)]
      split
      · rfl
      · rw [show i = 0 by omega, nodeAt, if_pos rfl]
  · refine ⟨by simp [hv, hn], fun i => ?_⟩
    rw [if_neg (by simp), hv, List.map_replicate, dig_zero]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> rfl
  · rintro k it it' x hk e ⟨lx, hx⟩
    unfold tree.build_loop0.body
    simp only [e, bind_tc_ok]
    have hk' : k.val < leaves.val.length := by scalar_tac
    step as ⟨a, ha⟩
    step as ⟨i, hi⟩
    have li : i.val < x.val.length := by omega
    step as ⟨old, back, hold, hback⟩
    refine ⟨_, rfl, by simp [hback, lx], fun j => ?_⟩
    rw [hback, alloc.vec.Vec.set_val_eq, List.map_set, getD_set (by simpa using li), hx j]
    split
    · rw [if_pos (by omega), show j - w.val = k.val by omega, ← hL, digs_getD _ hk', ha]
    · exact if_congr (by omega) rfl rfl
  · rintro it it' x e ⟨lx, hx⟩
    unfold tree.build_loop0.body
    simp only [e, bind_tc_ok]
    refine ⟨_, rfl, lx, fun i => ?_⟩
    rw [hx]
    by_cases c : w.val ≤ i
    · rw [if_pos c]
      split
      · rfl
      · rw [List.getD_eq_default _ _ (by scalar_tac)]
    · rw [if_neg c, if_neg (by omega)]

theorem div_pow_le_one {i k : ℕ} (hi : 1 ≤ i) : i / 2 ^ k ≤ 1 ↔ Nat.log 2 i ≤ k := by
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (by positivity), ← Nat.lt_succ_iff,
    Nat.log_lt_iff_lt_pow (by norm_num) (by omega), pow_succ]
  omega

theorem climb_spec [varve.Ext] {H : Digests} (hH : DigestsAre H) (n k : Usize) (d : Std.Array U8 48#usize)
    (p : Slice (Std.Array U8 48#usize)) (hn : n.val ≤ 2 ^ 30) (hk : k.val ≤ 2 ^ 30) :
    tree.climb n k d p ⦃ r => r.map dig = climbOf H.node n.val k.val (dig d) (p.val.map dig) ⦄ := by
  have := usize_big
  have w1 := widthOf_le hn
  have w3 := widthOf_pos n.val
  unfold tree.climb tree.climb_loop climbOf
  step as ⟨w, hw⟩
  step as ⟨i0, hi0⟩
  rw [← hw, ← hi0]
  generalize hP : p.val.map dig = P
  have lP : P.length = p.val.length := by rw [← hP, List.length_map]
  refine span_loop stepsSize _ (fun j (x : Usize × Std.Array U8 48#usize) => x.1.val = i0.val / 2 ^ j ∧
    j ≤ Nat.log 2 i0.val ∧ rise H.node x.1.val (dig x.2) (P.drop j) = rise H.node i0.val (dig d) P) _ _ _ _ (by simp) ?_ ?_
  · rintro j it it' ⟨i, top⟩ - hj e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    unfold tree.climb_loop.body
    simp only [e, bind_tc_ok]
    change spec (if i ≤ 1#usize then _ else _) _
    have hj' : j.val < p.val.length := by scalar_tac
    have low := div_pow_le_one (k := j.val) (show 1 ≤ i0.val by omega)
    split
    · simp only [spec_ok]
      refine .inr ⟨_, rfl, (if_neg ?_).symm⟩
      have := low.1 (by scalar_tac)
      omega
    · have more : j.val < Nat.log 2 i0.val := by
        have := mt low.2 (by scalar_tac)
        omega
      step as ⟨i1, hi1⟩
      have e1 : i1.val = i.val % 2 := by rw [hi1, UScalar.val_and]; exact Nat.and_one_is_mod _
      apply spec_bind (Pₘ := fun t => dig t = H.node (children i.val (dig top) (dig p.val[j.val])).1
        (children i.val (dig top) (dig p.val[j.val])).2)
      · split
        · step as ⟨a, ha⟩
          rw [children, if_pos (by scalar_tac), ← ha]
          exact hH.1 top a
        · step as ⟨a, ha⟩
          rw [children, if_neg (by scalar_tac), ← ha]
          exact hH.1 a top
      intro t ht
      step as ⟨i2, hi2⟩
      refine .inl ⟨_, rfl, by rw [hi2, h1, Nat.div_div_eq_div_mul, pow_succ], more, ?_⟩
      dsimp only
      rw [← h3, List.drop_eq_getElem_cons (i := j.val) (by omega), rise, ht, hi2]
      simp only [← hP, List.getElem_map]
  · rintro it it' ⟨i, top⟩ e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    unfold tree.climb_loop.body
    simp only [e, bind_tc_ok]
    change spec (if i = 1#usize then _ else _) _
    have em : max (0#usize : Usize).val (Slice.len p).val = P.length := by simp [lP]
    rw [em] at h1 h2 h3
    rw [List.drop_length, rise] at h3
    have low := div_pow_le_one (k := P.length) (show 1 ≤ i0.val by omega)
    have pos : 1 ≤ i0.val / 2 ^ P.length := (Nat.le_div_iff_mul_le (by positivity)).2
      (by rw [Nat.one_mul]; exact (Nat.pow_le_pow_right (by norm_num) h2).trans (Nat.pow_log_le_self 2 (by omega)))
    split
    · simp only [spec_ok]
      have := low.1 (by scalar_tac)
      exact ⟨_, rfl, by rw [if_pos (by omega), ← h3]; rfl⟩
    · simp only [spec_ok]
      have := mt low.2 (by scalar_tac)
      exact ⟨_, rfl, (if_neg (by omega)).symm⟩

/-! ## Rows -/

theorem rowsFrom_iff (len : ℕ → ℕ) (b : List ℕ) (hb : ∀ x ∈ b, x < 256) : ∀ (k u a : ℕ) (rs : List (ℕ × List ℕ)) (e : ℕ),
    a ≤ b.length → (rowsFrom len b k u a = some (rs, e) ↔ rs.map (·.1) = List.range' u k ∧
      (∀ r ∈ rs, r.2.length = len r.1 ∧ ∀ v ∈ r.2, v < 3329) ∧ a ≤ e ∧ e ≤ b.length ∧
      (b.drop a).take (e - a) = rs.flatMap fun r => pack12 r.2)
  | 0, u, a, rs, e, ha => by
    simp only [rowsFrom, Option.some.injEq, Prod.mk.injEq, List.range'_zero, List.map_eq_nil_iff]
    constructor
    · rintro ⟨rfl, rfl⟩
      simp [ha]
    · rintro ⟨rfl, -, h1, h2, h3⟩
      have := congrArg List.length h3
      simp only [List.length_take, List.length_drop, List.flatMap_nil, List.length_nil] at this
      exact ⟨rfl, by omega⟩
  | k + 1, u, a, rs, e, ha => by
    have hw : ∀ n, ∀ x ∈ (b.drop a).take n, x < 256 := fun n x hx => hb x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
    rw [rowsFrom, List.range'_succ]
    constructor
    · intro h
      split at h
      · cases h
      · obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨⟨rs', e'⟩, hr, h⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        obtain ⟨p1, p2, p3⟩ := unpack12_some (hw _) hv
        obtain ⟨q1, q2, q3, q4, q5⟩ := (rowsFrom_iff len b hb k (u + 1) _ rs' e' (by omega)).1 hr
        refine ⟨by simp [q1], List.forall_mem_cons.2 ⟨⟨p2, p3⟩, q2⟩, by omega, q4, ?_⟩
        rw [List.flatMap_cons, ← q5, p1, show e' - a = packedLen (len u) + (e' - (a + packedLen (len u))) by omega,
          List.take_add, List.drop_drop]
    · rintro ⟨h1, h2, h3, h4, h5⟩
      obtain _ | ⟨⟨u', v⟩, rs'⟩ := rs
      · simp at h1
      simp only [List.map_cons, List.cons.injEq] at h1
      obtain ⟨rfl, q1⟩ := h1
      obtain ⟨⟨p2, p3⟩, q2⟩ := List.forall_mem_cons.1 h2
      dsimp only at p2 p3
      rw [List.flatMap_cons] at h5
      have lv : (pack12 v).length = packedLen (len u') := by rw [pack12_length, p2]
      have lw := congrArg List.length h5
      rw [List.length_take, List.length_drop, List.length_append, lv] at lw
      have cut : e - a = packedLen (len u') + (e - (a + packedLen (len u'))) := by omega
      rw [cut, List.take_add, List.drop_drop] at h5
      obtain ⟨e1, e2⟩ := List.append_inj h5 (by rw [List.length_take, List.length_drop, lv]; omega)
      rw [if_neg (by omega), e1, ← p2, unpack12_pack12 v p3, Option.bind_some, p2,
        (rowsFrom_iff len b hb k (u' + 1) _ rs' e (by omega)).2 ⟨q1, q2, by omega, h4, e2⟩]
      rfl

theorem rising_length {l : List U16} {n : ℕ} (h : l.Pairwise (·.val < ·.val)) (hr : ∀ j ∈ l, 1 ≤ j.val ∧ j.val ≤ n) :
    l.length ≤ n := by
  have nd : (nats l).Nodup := (List.pairwise_map.2 h).imp fun c => c.ne
  have sub : nats l ⊆ List.range' 1 n := fun x hx => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
    have := hr j hj
    exact List.mem_range'_1.2 (by omega)
  simpa [nats] using (List.subperm_of_subset nd sub).length_le

theorem rows_mean : RowsMean := by
  refine ⟨fun len b k u a rs e hb ha => rowsFrom_iff len b hb k u a rs e ha, ?_⟩
  rintro st hd ⟨-, hn, -, -, hp⟩ ⟨h1, h2, h3, h4, h5, h6, -⟩
  have := rising_length h1 h2
  have := rising_length h4 h5
  have := congrArg List.length h3
  have := List.length_filter_le (fun j => decide (j ∉ nats hd.dealers.val)) (List.range' 1 st.n.val)
  rw [nats_length] at *
  simp only [List.length_range'] at *
  exact ⟨hp, h6, by scalar_tac, by scalar_tac, by scalar_tac⟩

theorem ownLen_le {st : setup.Setup} {hd : table.Head} (h : Sized st hd) (u : ℕ) : ownLen st hd u ≤ 2 ^ 15 := by
  obtain ⟨-, -, h1, -⟩ := h
  have := padLen_cases st.plan u
  have : padLen st.plan u * (hd.dealers.length - st.t.val) ≤ 226 * 128 := Nat.mul_le_mul (by omega) (by omega)
  unfold ownLen; omega

theorem leafLen_le {st : setup.Setup} {hd : table.Head} (h : Sized st hd) (u : ℕ) : leafLen st hd u ≤ 2 ^ 22 := by
  have := ownLen_le h u
  obtain ⟨-, -, -, h1, h2⟩ := h
  have := padLen_cases st.plan u
  have : (padLen st.plan u + 21) * hd.missing.length * hd.helpers.length ≤ 247 * 128 * 128 :=
    Nat.mul_le_mul (Nat.mul_le_mul (by omega) h1) h2
  unfold leafLen; omega

@[step] theorem own_len_spec (st : setup.Setup) (hd : table.Head) (u : Usize) (h : Sized st hd) :
    table.Head.own_len hd st u ⦃ r => r.val = ownLen st hd u.val ⦄ := by
  have hW := width_val
  have := usize_big
  have := ownLen_le h u.val
  obtain ⟨hp, ht, -⟩ := h
  unfold table.Head.own_len
  unfold ownLen at *
  step*

@[step] theorem leaf_len_spec (st : setup.Setup) (hd : table.Head) (u : Usize) (h : Sized st hd) :
    table.Head.leaf_len hd st u ⦃ r => r.val = leafLen st hd u.val ⦄ := by
  have hW := width_val
  have := usize_big
  have := leafLen_le h u.val
  have := padLen_cases st.plan u.val
  have ⟨hp, _, _, hm, _⟩ := h
  have : (padLen st.plan u.val + 21) * hd.missing.length ≤ 247 * 128 := Nat.mul_le_mul (by omega) hm
  unfold table.Head.leaf_len
  unfold leafLen at *
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  apply spec_bind (Usize.add_spec (x := i1) (y := setup.WIDTH) (by omega))
  intro i2 hi2
  have e2 : i2.val = padLen st.plan u.val + 21 := by omega
  apply spec_bind (Usize.mul_spec (x := i2) (by rw [e2, vec_len_val]; scalar_tac))
  intro i4 hi4
  rw [e2, vec_len_val] at hi4
  apply spec_bind (Usize.mul_spec (x := i4) (by rw [hi4, vec_len_val]; scalar_tac))
  intro i6 hi6
  rw [hi4, vec_len_val] at hi6
  exact spec_mono (Usize.add_spec (x := i) (y := i6) (by rw [hi, hi6]; scalar_tac)) fun r e => by rw [e, hi, hi6]

theorem row_new_spec [varve.Ext] (st : setup.Setup) (hd : table.Head) (u : Usize) (v : alloc.vec.Vec U16) (d) (h : Sized st hd)
    (e : table.head_id hd = .ok d) : table.Row.new st hd u v ⦃ r => r =
      if 1 ≤ u.val ∧ u.val ≤ rowsOf st.plan ∧ v.length = leafLen st hd u.val then some { u := u, values := v, head := d }
      else none ⦄ := by
  have hp := h.1
  unfold table.Row.new
  apply spec_bind (Pₘ := fun b : Bool => b = true ↔ 1 ≤ u.val ∧ u.val ≤ rowsOf st.plan ∧ v.length = leafLen st hd u.val)
  · split
    · step as ⟨i, hi⟩
      split
      · step as ⟨i2, hi2⟩
        rw [decide_eq_true_iff, UScalar.eq_equiv, hi2]
        exact ⟨fun c => ⟨by scalar_tac, by scalar_tac, by simpa using c⟩, fun c => by simpa using c.2.2⟩
      · simp only [spec_ok, Bool.false_eq_true, false_iff]
        intro c; scalar_tac
    · simp only [spec_ok, Bool.false_eq_true, false_iff]
      intro c; scalar_tac
  intro b hb
  split
  · simp only [e, bind_tc_ok, spec_ok]
    rw [if_pos (hb.1 ‹_›)]
  · simp only [spec_ok]
    rw [if_neg (mt hb.2 ‹_›)]

theorem deref_val {T : Type} (v : alloc.vec.Vec T) : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]

theorem to_bytes_spec (rw : table.Row) (h : Packable rw) :
    table.Row.to_bytes rw ⦃ r => nats r.val = pack12 (nats rw.values.val) ⦄ := by
  have hl : packedLen (alloc.vec.Vec.deref rw.values).length ≤ Usize.max := by
    simpa only [Slice.length, deref_val] using h.2
  unfold table.Row.to_bytes open.packed
  apply spec_bind (packed_len_spec _ (by simpa using hl))
  intro n _
  refine spec_mono (pack_spec _ _ (fun x hx => (h.1 x (deref_val _ ▸ hx)).trans (by norm_num))
    (by simpa [alloc.vec.Vec.with_capacity] using hl)) fun r e => ?_
  simpa [alloc.vec.Vec.with_capacity, nats, deref_val] using e

theorem digest_spec [varve.Ext] {H : Digests} (hH : DigestsAre H) (rw : table.Row) (run : Std.Array U8 48#usize)
    (h : Packable rw) : table.Row.digest rw run ⦃ d => dig d = leafOf H (dig run) rw ⦄ := by
  unfold table.Row.digest leafOf
  step as ⟨i, hi⟩
  apply spec_bind (to_bytes_spec rw h)
  intro v hv
  refine spec_mono (hH.2.1 run i _) fun d e => ?_
  rw [e, deref_val, hv, hi, UScalar.cast_val_eq]
  rfl

theorem table_root_spec [varve.Ext] {H : Digests} (hH : DigestsAre H) (hd : table.Head) (top : Std.Array U8 48#usize)
    (v : alloc.vec.Vec U8) (hv : table.Head.to_bytes hd = .ok v) :
    table.table_root hd top ⦃ d => dig d = H.root (nats v.val) (dig top) ⦄ := by
  unfold table.table_root
  rw [hv]
  simp only [bind_tc_ok]
  exact spec_mono (hH.2.2.1 _ top) fun d e => by rw [e, deref_val]

theorem head_id_spec [varve.Ext] {H : Digests} (hH : DigestsAre H) (hd : table.Head) (v : alloc.vec.Vec U8)
    (hv : table.Head.to_bytes hd = .ok v) : table.head_id hd ⦃ d => dig d = H.root (nats v.val) 0 ⦄ :=
  dig_zero ▸ table_root_spec hH hd _ v hv

theorem rows_of_spec [varve.Ext] (st : setup.Setup) (hd : table.Head) (b : Slice U8) (a : Usize) (d) (h : Sized st hd)
    (ed : table.head_id hd = .ok d) (hb : 2 * b.length ≤ Usize.max) (ha : a.val ≤ b.length) :
    table.rows_of st hd b a ⦃ r => (∀ x ∈ r, ∀ rw ∈ x.1.val, RowOk st hd rw ∧ rw.head = d) ∧
      r.map (fun x => (x.1.val.map fun rw => (rw.u.val, nats rw.values.val), x.2.val)) =
        rowsFrom (leafLen st hd) (nats b.val) (rowsOf st.plan) 1 a.val ⦄ := by
  have := usize_big
  have hp := h.1
  have hr : rowsOf st.plan ≤ 2 ^ 21 := by have ⟨_, _, _, _⟩ := hp; unfold rowsOf; omega
  have small : ∀ x ∈ nats b.val, x < 256 := fun x hx => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    scalar_tac
  unfold table.rows_of table.rows_of_loop
  rw [ed, bind_tc_ok]
  step as ⟨n, hn⟩
  step as ⟨n1, hn1⟩
  refine span_loop stepsSize _ (fun u (x : alloc.vec.Vec table.Row × Usize) => 1 ≤ u ∧ x.1.val.length = u - 1 ∧
    x.2.val ≤ b.length ∧ (∀ rw ∈ x.1.val, RowOk st hd rw ∧ rw.head = d) ∧
    rowsFrom (leafLen st hd) (nats b.val) (rowsOf st.plan) 1 a.val =
      (rowsFrom (leafLen st hd) (nats b.val) (rowsOf st.plan + 1 - u) u x.2.val).map fun r =>
        ((x.1.val.map fun rw => (rw.u.val, nats rw.values.val)) ++ r.1, r.2)) _ _ _ _ ?_ ?_ ?_
  · exact ⟨by simp, by simp, ha, by simp, by simp⟩
  · rintro u it it' ⟨rows, c⟩ - hu e ⟨h1, h2, h3, h4, h5⟩
    dsimp only at h2 h3 h4 h5
    unfold table.rows_of_loop.body
    simp only [e, bind_tc_ok]
    rw [show rowsOf st.plan + 1 - u.val = rowsOf st.plan - u.val + 1 by omega, rowsFrom, nats_length] at h5
    have big := leafLen_le h u.val
    change spec (Bind.bind (table.Head.leaf_len hd st u) _) _
    step as ⟨len, hlen⟩
    have pk : packedLen len.val ≤ 2 ^ 23 := by unfold packedLen; omega
    step as ⟨i3, hi3⟩
    step as ⟨next, hnext⟩
    rw [← hlen, ← hi3, ← hnext] at h5
    split
    · simp only [spec_ok]
      refine .inr ⟨_, rfl, by simp, ?_⟩
      rw [h5, if_pos (by scalar_tac)]; rfl
    · rw [if_neg (by scalar_tac)] at h5
      step as ⟨s, hs, ls⟩
      have es : nats s.val = ((nats b.val).drop c.val).take i3.val := by
        rw [hs, List.slice, show next.val - c.val = i3.val by omega]; simp [nats]
      step as ⟨o, ho⟩
      rw [es] at ho
      rw [← ho] at h5
      cases o with
      | none =>
        simp only [branch_none, bind_tc_ok, from_residual_eq, spec_ok]
        exact .inr ⟨_, rfl, by simp, by rw [h5]; rfl⟩
      | some v =>
        simp only [branch_some, bind_tc_ok]
        obtain ⟨-, p2, p3⟩ := unpack12_some (fun x hx => small x (List.mem_of_mem_drop (List.mem_of_mem_take hx))) ho.symm
        step as ⟨rows1, hrows⟩
        refine .inl ⟨_, rfl, by omega, by simp [hrows]; omega, by scalar_tac, ?_, ?_⟩ <;> dsimp only
        · rw [hrows, List.forall_mem_append, List.forall_mem_singleton]
          refine ⟨h4, ⟨h1, by dsimp only; omega, fun x hx => p3 _ (List.mem_map_of_mem hx), ?_⟩, rfl⟩
          rw [nats_length, hlen] at p2
          exact p2
        · rw [h5, hrows, show rowsOf st.plan + 1 - (u.val + 1) = rowsOf st.plan - u.val by omega]
          simp only [Option.map_some, Option.bind_some, Option.map_map, List.map_append, List.map_singleton]
          congr 1
          funext r
          simp
  · rintro it it' ⟨rows, c⟩ e ⟨h1, h2, h3, h4, h5⟩
    dsimp only at h4 h5
    unfold table.rows_of_loop.body
    simp only [e, bind_tc_ok]
    rw [show rowsOf st.plan + 1 - max (1#usize : Usize).val n1.val = 0 by simp; omega, rowsFrom] at h5
    exact ⟨_, rfl, fun x hx => by cases hx; exact h4, by rw [h5]; simp⟩

/-! ## A whole table -/

theorem table_new_spec [varve.Ext] {H : Digests} (hH : DigestsAre H) (hd : table.Head) (c : alloc.vec.Vec U8)
    (rows : alloc.vec.Vec table.Row) (hl : rows.length ≤ 2 ^ 30) (hp : ∀ rw ∈ rows.val, Packable rw) :
    table.Table.new hd c rows ⦃ t => t.head = hd ∧ t.capsules = c ∧ t.rows = rows ∧
      t.tree.val.map dig = nodesOf H.node (rows.val.map (leafOf H (dig hd.run))) ⦄ := by
  have := usize_big
  unfold table.Table.new table.Table.new_loop
  apply spec_bind (index_loop _ (fun k (x : alloc.vec.Vec (Std.Array U8 48#usize)) =>
      x.val.map dig = (rows.val.take k).map (leafOf H (dig hd.run)))
    (fun x : table.Head × alloc.vec.Vec (Std.Array U8 48#usize) =>
      x.1 = hd ∧ x.2.val.map dig = rows.val.map (leafOf H (dig hd.run))) _ _ _ (by simp)
    (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_)
  · rintro ⟨hd', leaves⟩ ⟨rfl, e⟩
    dsimp only at e
    have ll : leaves.val.length = rows.val.length := by simpa using congrArg List.length e
    change spec (Bind.bind (tree.build (alloc.vec.Vec.deref leaves)) _) _
    apply spec_bind (build_spec hH _ (by simp only [Slice.length, deref_val]; scalar_tac))
    intro v hv
    rw [deref_val, e] at hv
    simp only [spec_ok]
    exact ⟨trivial, trivial, trivial, hv⟩
  · rintro k it it' x hk e hx
    unfold table.Table.new_loop.body
    simp only [e, bind_tc_ok]
    have hk' : k.val < rows.val.length := by scalar_tac
    have lx : x.val.length = k.val := by
      have := congrArg List.length hx
      simp only [List.length_map, List.length_take] at this
      omega
    step as ⟨r, hr⟩
    apply spec_bind (digest_spec hH r hd.run (hp r (hr ▸ List.getElem_mem hk')))
    intro a ha
    step as ⟨x1, hx1⟩
    refine ⟨_, rfl, ?_⟩
    rw [hx1, List.map_append, hx, List.take_succ_eq_append_getElem hk', List.map_append, ← hr]
    simp [ha]
  · rintro it it' x e hx
    unfold table.Table.new_loop.body
    simp only [e, bind_tc_ok]
    exact ⟨_, rfl, rfl, by rw [hx, List.take_of_length_le (by simp)]⟩

theorem root_spec [varve.Ext] {H : Digests} (hH : DigestsAre H) (t : table.Table) (v : alloc.vec.Vec U8)
    (h : 2 ≤ t.tree.length) (hv : table.Head.to_bytes t.head = .ok v) :
    table.Table.root t ⦃ d => dig d = H.root (nats v.val) ((t.tree.val.map dig).getD 1 0) ⦄ := by
  unfold table.Table.root
  step as ⟨a, ha⟩
  rw [digs_getD _ (by scalar_tac)]
  exact ha ▸ table_root_spec hH t.head a v hv

theorem table_path_spec (t : table.Table) (u : Usize) (h : t.tree.length % 2 = 0) (hr : t.rows.length ≤ t.tree.length / 2) :
    table.Table.path t u ⦃ r => r.val.map dig = if 1 ≤ u.val ∧ u.val ≤ t.rows.length then
      siblings (t.tree.val.map dig) (t.tree.length / 2 + (u.val - 1)) else [] ⦄ := by
  unfold table.Table.path
  split
  · simp only [spec_ok]
    rw [if_neg (by scalar_tac)]; rfl
  · dsimp only
    split
    · simp only [spec_ok]
      rw [if_neg (by scalar_tac)]; rfl
    · rw [if_pos (by scalar_tac)]
      step as ⟨i, hi⟩
      have e : (alloc.vec.Vec.deref t.tree).length = t.tree.length := by simp only [Slice.length, deref_val]
      refine spec_mono (path_spec _ i (by omega) (by scalar_tac)) fun r hr => ?_
      rw [hr, e, deref_val, hi]

end Refine.Seed.Proof.Trees

namespace Refine.Seed.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP varve Refine.Seed Trees

/-! ## The claims -/

theorem plans : Plans := ⟨fun v => by unfold setup.Plan.plain; simp, valid_spec, fun pl h =>
  ⟨rows_spec pl h, fun view => row_spec pl view h, fun k hk => keyed_spec pl k h hk, fun u => Trees.keyed_below_spec pl u h,
    fun u => Trees.rank_spec pl u h, fun u => Trees.pad_len_spec pl u h, fun u => pad_at_spec pl u h,
    fun u => mask_at_spec pl u h, pairs_len_spec pl h⟩⟩

theorem layout : Layout := Trees.layout

theorem sets : Sets := Trees.sets

theorem sets_match : SetsMatch := Trees.sets_match

theorem paths : Paths := Trees.paths

theorem trees [varve.Ext] : Trees :=
  ⟨width_spec, path_spec, fun _ hH => ⟨build_spec hH, climb_spec hH⟩⟩

theorem rows_mean : RowsMean := Trees.rows_mean

theorem rows [varve.Ext] : Rows :=
  ⟨Trees.own_len_spec, leaf_len_spec, row_new_spec, to_bytes_spec, rows_of_spec, fun _ hH =>
    ⟨digest_spec hH, hH.2.2.2, fun hd v e => ⟨head_id_spec hH hd v e, fun top => table_root_spec hH hd top v e⟩⟩⟩

theorem tables [varve.Ext] : Tables := fun _ hH => ⟨table_new_spec hH, root_spec hH, table_path_spec⟩

end Refine.Seed.Proof
