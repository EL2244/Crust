import Refine.Aggregate.Proof.Field.Points
import Refine.Flat.Proof.Same.Digits
import Refine.Flat.Proof.Same.Run
/-! # The classes of level 1 as numbers -/
namespace Refine.Flat.Code
open Aeneas Aeneas.Std Result ControlFlow Rust Refine.Flat aggregate_flat_verify
open Refine.Aggregate.Math.Field (nonceWidthN)
open Aggregate.Iop (powG)

/-- The shapes of the levels as lists of numbers. -/
abbrev numbers (v : List (Array Usize 4#usize)) : List (List ℕ) := v.map fun a => a.val.map (·.val)
/-- The shapes are small, and their folds fit n variables. -/
def Small : ℕ → List (List ℕ) → Prop
  | n, [] => n ≤ 20
  | n, a :: r => 1 ≤ a.getD 0 0 ∧ a.getD 0 0 ≤ 8 ∧ a.getD 0 0 ≤ n ∧ n ≤ 30 ∧ a.getD 1 0 ≤ 30 ∧ a.getD 2 0 < 2 ^ 16 ∧
    a.getD 3 0 ≤ 100 ∧ Small (n - a.getD 0 0) r
instance : ∀ n sh, Decidable (Small n sh)
  | n, [] => inferInstanceAs (Decidable (n ≤ 20))
  | n, a :: r => have := instDecidableSmall (n - a.getD 0 0) r; by unfold Small; infer_instance
/-- The bits of the nonces of the levels, and the code's bound on their words. -/
def levelBits : ℕ → List (List ℕ) → ℕ
  | n, [] => n * 20
  | n, a :: r => a.getD 0 0 * 21 + (a.getD 0 0 - 1) * 19 + nonceWidthN (a.getD 2 0) + levelBits (n - a.getD 0 0) r
@[inherit_doc levelBits]
def levelMost : ℕ → List (List ℕ) → ℕ
  | n, [] => 2 * 2 ^ n
  | n, a :: r => a.getD 3 0 * (2 * 2 ^ a.getD 0 0 + 4 * (n - a.getD 0 0 + a.getD 1 0)) + levelMost (n - a.getD 0 0) r

theorem pin_width_spec (g : U32) : aggregate_verify.outer.shared.width g ⦃ r => r.val = nonceWidthN g.val ⦄ := by
  unfold aggregate_verify.outer.shared.width
  step with Refine.Aggregate.Field.nonce_width_spec as ⟨i, hi⟩
  rw [Refine.Aggregate.Field.castU32_val, hi]
theorem widthN_le (g : ℕ) : nonceWidthN g ≤ 69 := by unfold nonceWidthN; split <;> omega
theorem entry_val (a : Array Usize 4#usize) (j : ℕ) (h : j < a.val.length) : (a.val.map (·.val)).getD j 0 = a.val[j].val := by
  rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map]
theorem drop_numbers (v : List (Array Usize 4#usize)) {i : ℕ} (h : i < v.length) :
    (numbers v).drop i = v[i].val.map (·.val) :: (numbers v).drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa using h)]; simp
theorem shl_two (k : Usize) (h : k.val ≤ 20) : (2#usize <<< k : Result Usize) ⦃ r => r.val = 2 * 2 ^ k.val ⦄ := by
  have hb : 2 ^ k.val ≤ 2 ^ 20 := Nat.pow_le_pow_right (by norm_num) h
  have hs : 2 ^ 32 ≤ Usize.size := by have := Usize.bounds_eq; scalar_tac
  step as ⟨r, hr⟩
  · have := System.Platform.numBits_eq; omega
  · rw [hr, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)

theorem shl_twelve : (1#usize <<< 12#i32 : Result Usize) ⦃ r => r.val = 2 ^ 12 ⦄ := by
  have hs : 2 ^ 32 ≤ Usize.size := by have := Usize.bounds_eq; scalar_tac
  have := System.Platform.numBits_eq
  step as ⟨r, hr⟩
  · simp; omega
  · rw [hr]; exact Nat.mod_eq_of_lt (by norm_num at hs ⊢; omega)

theorem opening_bits_spec (sh : Slice (Array Usize 4#usize)) (n : Usize) (h : Small n.val (numbers sh.val)) (hl : sh.length ≤ 8) :
    aggregate_verify.outer.shared.opening_nonce_bits sh n ⦃ r => r.val = 22 + levelBits n.val (numbers sh.val) ∧ r.val ≤ 10000 ⦄ := by
  have hu := usize_big
  unfold aggregate_verify.outer.shared.opening_nonce_bits aggregate_verify.outer.shared.opening_nonce_bits_loop
  step with Refine.Aggregate.Field.pow_grind_spec as ⟨g, hg⟩
  step with pin_width_spec as ⟨b, hb⟩
  have hb : b.val = 22 := by rw [hb, hg]; decide
  refine WP.spec_bind (index_loop _ (fun i (x : Usize × Usize) => x.2.val + levelBits x.1.val ((numbers sh.val).drop i) =
      22 + levelBits n.val (numbers sh.val) ∧ Small x.1.val ((numbers sh.val).drop i) ∧ x.2.val ≤ 22 + 400 * i)
    (fun (x : Usize × Usize) => x.2.val + x.1.val * 20 = 22 + levelBits n.val (numbers sh.val) ∧ x.1.val ≤ 20 ∧ x.2.val ≤ 4000)
    _ _ _ (by simp) ⟨by simp [hb], by simpa using h, by simp [hb]⟩ ?_ ?_) ?_
  · rintro i it it' ⟨m, bits⟩ hi e ⟨h1, h2, h3⟩
    have hi' : i.val < sh.val.length := by simpa using hi
    rw [drop_numbers _ hi'] at h1 h2
    unfold aggregate_verify.outer.shared.opening_nonce_bits_loop.body
    simp only [e, bind_tc_ok]
    obtain ⟨k1, k2, k3, k4, -, k6, -, k8⟩ := h2
    have hl4 := sh.val[i.val].property
    simp only [levelBits] at h1
    rw [entry_val _ 0 (by simp)] at k1 k2 k3 k8 h1
    rw [entry_val _ 2 (by simp)] at k6 h1
    step as ⟨a, ha⟩
    step as ⟨k, hk⟩
    step as ⟨q, hq⟩
    step with Refine.Aggregate.Field.pow_grind_spec as ⟨g4, hg4⟩
    step with pin_width_spec as ⟨w4, hw4⟩
    have hw4 : w4.val = 21 := by rw [hw4, hg4]; decide
    subst ha
    have ek : k.val = (sh.val[i.val]).val[0].val := by rw [hk]
    have eq : q.val = (sh.val[i.val]).val[2].val := by rw [hq]
    rw [← ek] at k1 k2 k3 k8 h1
    rw [← eq] at k6 h1
    step as ⟨i3, h3'⟩
    step as ⟨i4, h4'⟩
    step with Refine.Aggregate.Field.pow_grind_spec as ⟨g1, hg1⟩
    step with pin_width_spec as ⟨w1, hw1⟩
    have hw1 : w1.val = 19 := by rw [hw1, hg1]; decide
    step as ⟨i7, h7'⟩
    step as ⟨i8, h8'⟩
    simp only [lift, bind_tc_ok]
    step with pin_width_spec as ⟨wq, hwq⟩
    have ec : (UScalar.cast .U32 q).val = q.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
    rw [ec] at hwq
    have := widthN_le q.val
    rw [hw4] at h3'
    rw [hw1, h4'] at h7'
    dsimp only at h1 h3 k3 k8
    step as ⟨i11, h11'⟩
    step as ⟨b1, hb1⟩
    step as ⟨n1, hn1⟩
    refine ⟨(n1, b1), rfl, ?_, ?_, ?_⟩ <;> dsimp only
    · rw [hn1]; omega
    · rw [hn1]; exact k8
    · omega
  · rintro it it' ⟨m, bits⟩ e ⟨h1, h2, h3⟩
    unfold aggregate_verify.outer.shared.opening_nonce_bits_loop.body
    simp only [e, bind_tc_ok]
    have e0 : (numbers sh.val).drop (Slice.len sh).val = [] := by simp
    rw [e0] at h1 h2
    have : (Slice.len sh).val ≤ 8 := by simpa using hl
    exact (WP.spec_ok _).2 ⟨_, rfl, h1, h2, by dsimp only at h3 ⊢; omega⟩
  · rintro ⟨m, bits⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    step with Refine.Aggregate.Field.pow_grind_spec as ⟨g2, hg2⟩
    step with pin_width_spec as ⟨w2, hw2⟩
    have hw2 : w2.val = 20 := by rw [hw2, hg2]; decide
    step as ⟨i4, h4⟩
    step as ⟨r, hr⟩
    rw [hw2] at h4
    omega

instance noLevel : Inhabited pins.Level := ⟨⟨0#usize, 0#usize, 0#usize⟩⟩
theorem shapes_spec (p : pins.Pin) (h1 : p.opening.row_slot_bits.val ≤ p.n.val) (h2 : p.opening.levels.len.val ≤ 3) :
    pins.level1.Pin.shapes p ⦃ v => numbers v.val = [p.n.val - p.opening.row_slot_bits.val, p.opening.log_inv_rate.val,
      p.opening.grinding.items.val[0]!.val, p.opening.queries.val] :: (List.range p.opening.levels.len.val).map fun l =>
        [p.opening.levels.items.val[l]!.fold.val, p.opening.levels.items.val[l]!.log_inv_rate.val,
          p.opening.grinding.items.val[l + 1]!.val, p.opening.levels.items.val[l]!.queries.val] ⦄ := by
  have hu := usize_big
  unfold pins.level1.Pin.shapes pins.level1.Pin.shapes_loop
  step as ⟨i, hi⟩
  step as ⟨g, hg⟩
  simp only [lift, bind_tc_ok]
  step as ⟨all, ha⟩
  refine index_loop _ (fun k (v : alloc.vec.Vec (Array Usize 4#usize)) => v.val.length = k + 1 ∧ numbers v.val =
    [p.n.val - p.opening.row_slot_bits.val, p.opening.log_inv_rate.val,
      p.opening.grinding.items.val[0]!.val, p.opening.queries.val] :: (List.range k).map fun l =>
        [p.opening.levels.items.val[l]!.fold.val, p.opening.levels.items.val[l]!.log_inv_rate.val,
          p.opening.grinding.items.val[l + 1]!.val, p.opening.levels.items.val[l]!.queries.val]) _ _ _ _ (by simp) ?_ ?_ ?_
  · rw [ha]
    simp [hi, hg]
  · rintro l it it' v hl e ⟨hv, h⟩
    unfold pins.level1.Pin.shapes_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨x, hx⟩
    step as ⟨j, hj⟩
    step as ⟨q, hq⟩
    simp only [lift, bind_tc_ok]
    step as ⟨v', hv'⟩
    refine ⟨v', rfl, by simp [hv', hv], ?_⟩
    have e1 : p.opening.levels.items.val[l.val]! = x := by rw [hx, getElem!_pos]
    have e2 : p.opening.grinding.items.val[l.val + 1]! = q := by rw [hq, ← hj, getElem!_pos]
    rw [hv', List.range_succ, List.map_append, ← List.cons_append, ← h]
    simp only [List.map_cons, List.map_nil, e1, e2]
    simp
  · rintro it it' v e ⟨-, h⟩
    unfold pins.level1.Pin.shapes_loop.body
    simp only [e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, h⟩

variable {p : pins.Pin} {sh : List (List ℕ)}
theorem most_spec (hf : p.form = .Whole) (hn : p.n.val ≤ 10) (hs : pins.level1.Pin.shapes p ⦃ v => numbers v.val = sh ⦄)
    (h : Small (p.n.val + 13) sh) (hl : sh.length ≤ 8) :
    pins.level1.Pin.most_opening_words p ⦃ w => w.val = 2 ^ 12 + levelMost (p.n.val + 13) sh ⦄ := by
  have hu := usize_big
  unfold pins.level1.Pin.most_opening_words pins.level1.Pin.most_opening_words_loop pins.Form.log_words
  simp only [hf, bind_tc_ok]
  step as ⟨n, hn'⟩
  step with shl_twelve as ⟨w, hw⟩
  step with hs as ⟨v, hv⟩
  subst hv
  refine WP.spec_bind (index_loop _ (fun i (x : Usize × Usize) => x.2.val + levelMost x.1.val ((numbers v.val).drop i) =
      2 ^ 12 + levelMost (p.n.val + 13) (numbers v.val) ∧ Small x.1.val ((numbers v.val).drop i) ∧ x.2.val ≤ 2 ^ 12 + 80000 * i)
    (fun (x : Usize × Usize) => x.2.val + 2 * 2 ^ x.1.val = 2 ^ 12 + levelMost (p.n.val + 13) (numbers v.val) ∧ x.1.val ≤ 20 ∧
      x.2.val ≤ 2 ^ 20)
    _ _ _ (by simp) ⟨by simp [hw, hn'], by simpa [hn'] using h, by simp [hw]⟩ ?_ ?_) ?_
  · rintro i it it' ⟨m, words⟩ hi e ⟨h1, h2, h3⟩
    have hi' : i.val < v.val.length := by simpa using hi
    have hl' : v.val.length ≤ 8 := by simpa using hl
    rw [drop_numbers _ hi'] at h1 h2
    unfold pins.level1.Pin.most_opening_words_loop.body
    simp only [e, bind_tc_ok]
    obtain ⟨k1, k2, k3, k4, k5, -, k7, k8⟩ := h2
    simp only [levelMost] at h1
    rw [entry_val _ 0 (by simp)] at k1 k2 k3 k8 h1
    rw [entry_val _ 1 (by simp)] at k5 h1
    rw [entry_val _ 3 (by simp)] at k7 h1
    step as ⟨a, ha⟩
    step as ⟨k, hk⟩
    step as ⟨r, hr⟩
    step as ⟨q, hq⟩
    subst ha
    have ek : k.val = (v.val[i.val]).val[0].val := by rw [hk]
    have er : r.val = (v.val[i.val]).val[1].val := by rw [hr]
    have eq : q.val = (v.val[i.val]).val[3].val := by rw [hq]
    rw [← ek] at k1 k2 k3 k8 h1
    rw [← er] at k5 h1
    rw [← eq] at k7 h1
    dsimp only at h1 h3 k3 k4 k8
    step as ⟨m', hm'⟩
    step with shl_two as ⟨i0, h0⟩
    have : 2 ^ k.val ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) k2
    step as ⟨i1, h1'⟩
    step as ⟨i2, h2'⟩
    step as ⟨i3, h3'⟩
    have hb : q.val * i3.val ≤ 100 * 800 := Nat.mul_le_mul k7 (by omega)
    step as ⟨i4, h4'⟩
    step as ⟨w', hw'⟩
    refine ⟨(m', w'), rfl, ?_, ?_, ?_⟩ <;> dsimp only
    · rw [hw', h4', h3', h2', h1', h0, hm', add_assoc]; exact h1
    · rw [hm']; exact k8
    · omega
  · rintro it it' ⟨m, words⟩ e ⟨h1, h2, h3⟩
    unfold pins.level1.Pin.most_opening_words_loop.body
    simp only [e, bind_tc_ok]
    have e0 : (numbers v.val).drop (alloc.vec.Vec.len v).val = [] := by simp
    rw [e0] at h1 h2
    have : (alloc.vec.Vec.len v).val ≤ 8 := by simpa using hl
    exact (WP.spec_ok _).2 ⟨_, rfl, h1, h2, by dsimp only at h3 ⊢; omega⟩
  · rintro ⟨m, words⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    step with shl_two as ⟨i, hi⟩
    have : 2 ^ m.val ≤ 2 ^ 20 := Nat.pow_le_pow_right (by norm_num) h2
    step as ⟨r, hr⟩
    omega

/-- The bits of all nonces, as the code counts them. -/
def codeBits (dig : Bool) (n r : ℕ) (sh : List (List ℕ)) : ℕ :=
  let w := n + 10 - r
  let rounds := w % 2 * (r + 1) + (w + 4) / 2 * (r + w % 2 + (w + 4) / 2) + (w + 8 + 2 * (r + w + 4) + 2) +
    (w + 5 + if dig then w + 6 else 0) + (n + 8 + 5 + 1 + 19 + 20 + 1)
  2 * 13 + 23 + 23 + 24 + 26 + (n + 8) * 11 + rounds * 21 + (22 + levelBits (n + 13) sh)
theorem bits_spec {dig : Bool} (hf : p.form = .Whole) (hn : p.n.val ≤ 10) (hr : p.row_bits.val ≤ 10) (hd : p.digested = ok dig)
    (h8 : p.grind_first.val = 8) (h18 : p.grind_roots.val = 18) (hs : pins.level1.Pin.shapes p ⦃ v => numbers v.val = sh ⦄)
    (h : Small (p.n.val + 13) sh) (hl : sh.length ≤ 8) :
    pins.level1.Pin.nonce_bits p ⦃ b => b.val = codeBits dig p.n.val p.row_bits.val sh ⦄ := by
  have hu := usize_big
  unfold pins.level1.Pin.nonce_bits pins.Form.log_words
  simp only [hf, hd, bind_tc_ok]
  step as ⟨i, hi⟩
  step as ⟨w, hw⟩
  step as ⟨odd, ho⟩
  step as ⟨i1, h1⟩
  step as ⟨ly, hly⟩
  step as ⟨i2, h2⟩
  have b3 : odd.val * i2.val ≤ 1 * 11 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  step as ⟨i5, h5⟩
  have b6 : ly.val * i5.val ≤ 12 * 23 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨i6, h6⟩
  step as ⟨r1, hr1⟩
  step as ⟨i7, h7⟩
  step as ⟨i8, h8'⟩
  step as ⟨i9, h9⟩
  step as ⟨i10, h10⟩
  step as ⟨i11, h11⟩
  step as ⟨i12, h12⟩
  step as ⟨r2, hr2⟩
  step as ⟨i13, h13⟩
  have e14 : (if dig = true then w + 6#usize else ok 0#usize : Result Usize) ⦃ x => x.val = if dig then w.val + 6 else 0 ⦄ := by
    cases dig
    · simp
    · simp only [if_true]; step as ⟨x, hx⟩; exact hx
  step with e14 as ⟨i14, h14⟩
  have b14 : i14.val ≤ 26 := by rw [h14]; split <;> omega
  step as ⟨i15, h15⟩
  step as ⟨r3, hr3⟩
  step as ⟨i16, h16⟩
  step as ⟨i17, h17⟩
  step as ⟨i18, h18'⟩
  step as ⟨i19, h19⟩
  step as ⟨i20, h20⟩
  step as ⟨i21, h21⟩
  step as ⟨r4, hr4⟩
  step with pin_width_spec as ⟨i22, h22⟩
  have h22 : i22.val = 13 := by rw [h22, h8]; decide
  step as ⟨i23, h23⟩
  step with pin_width_spec as ⟨i24, h24⟩
  have h24 : i24.val = 23 := by rw [h24, h18]; decide
  step as ⟨i25, h25⟩
  step with pin_width_spec as ⟨i26, h26⟩
  have h26 : i26.val = 23 := by rw [h26, pins.level1.GRIND_MU]; decide
  step as ⟨i27, h27⟩
  step with pin_width_spec as ⟨i28, h28⟩
  have h28 : i28.val = 24 := by rw [h28, pins.level1.GRIND_ZEROCHECK]; decide
  step as ⟨i29, h29⟩
  step with pin_width_spec as ⟨i30, h30⟩
  have h30 : i30.val = 26 := by rw [h30, pins.level1.GRIND_SKIP]; decide
  step as ⟨i31, h31⟩
  step as ⟨i32, h32⟩
  step with pin_width_spec as ⟨i33, h33⟩
  have h33 : i33.val = 11 := by rw [h33, pins.level1.GRIND_ROUNDS]; decide
  have b34 : i32.val * i33.val ≤ 18 * 11 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨i34, h34⟩
  step as ⟨i35, h35⟩
  step with pin_width_spec as ⟨i36, h36⟩
  have h36 : i36.val = 21 := by rw [h36, pins.level1.GRIND_EACH]; decide
  have b37 : r4.val * i36.val ≤ 1000 * 21 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨i37, h37⟩
  step as ⟨i38, h38⟩
  step with hs as ⟨v, hv⟩
  step as ⟨i40, h40⟩
  have hS : Small i40.val (numbers (alloc.vec.Vec.deref v).val) := by rw [deref_val, hv, h40]; exact h
  have hL : (alloc.vec.Vec.deref v).length ≤ 8 := by rw [← hv] at hl; simpa using hl
  step with opening_bits_spec _ _ hS hL as ⟨i41, h41, b41⟩
  step as ⟨b, hb⟩
  rw [deref_val, hv, h40] at h41
  have ew : w.val = p.n.val + 10 - p.row_bits.val := by omega
  simp only [codeBits, ← ew]
  rw [hb, h41, h38, h37, h36, hr4, hr3, hr2, hr1, h3, h6, h5, h4, hly, h1, h2, ho, h35, h34, h33, h32]
  omega

/-! ## The table -/

/-- The byte, the row bits and the shapes of a class. -/
def byteN (d : pins.Rounding) (n : ℕ) (sm : Bool) : ℕ :=
  192 + (match d with | .Rounded => 0 | .Unrounded => 16 | .Absent => 32) + n + sm.toNat
@[inherit_doc byteN]
def rowBits (d : pins.Rounding) (n : ℕ) (sm : Bool) : ℕ :=
  n / 2 + 2 - match d with | .Absent => if sm ∧ n = 10 then 1 else 0 | _ => 0
@[inherit_doc byteN]
def shapesN (n : ℕ) (sm : Bool) : List (List ℕ) :=
  if n = 6 then (if sm then [[6, 10, 470, 24], [4, 12, 86, 20]] else [[6, 7, 20, 35], [4, 11, 85, 22]])
  else if n = 8 then
    (if sm then [[6, 8, 470, 30], [4, 12, 86, 20], [4, 15, 214, 16]] else [[6, 7, 148, 35], [4, 10, 145, 25], [3, 12, 272, 21]])
  else if sm then [[6, 8, 279, 30], [4, 12, 86, 20], [5, 16, 150, 15]] else [[6, 7, 88, 34], [5, 11, 85, 22], [4, 15, 150, 16]]
/-- The class p has these numbers. -/
structure IsRow (p : pins.Pin) (d : pins.Rounding) (n : ℕ) (sm : Bool) : Prop where
  byte : p.byte.val = byteN d n sm
  form : p.form = .Whole
  digest : p.digest = d
  bits : p.n.val = n
  r : p.row_bits.val = rowBits d n sm
  first : p.grind_first.val = 8
  roots : p.grind_roots.val = 18
  low : p.opening.row_slot_bits.val = n - 6
  shapes : pins.level1.Pin.shapes p ⦃ v => numbers v.val = shapesN n sm ⦄

set_option maxHeartbeats 1600000 in
theorem class_spec (d : pins.Rounding) (n : Usize) (sm : Bool) (hn : n = 6#usize ∨ n = 8#usize ∨ n = 10#usize) :
    pins.level1.class d n sm ⦃ p => IsRow p d n.val sm ⦄ := by
  have v6 : (6#usize : Usize).val = 6 := by simp
  have v8 : (8#usize : Usize).val = 8 := by simp
  have v10 : (10#usize : Usize).val = 10 := by simp
  have n6 : (6#usize : Usize) ≠ 10#usize := fun h => by have := congrArg (·.val) h; simp at this
  have n8 : (8#usize : Usize) ≠ 10#usize := fun h => by have := congrArg (·.val) h; simp at this
  have d0 : (IScalar.hcast .U8 (0#isize : Isize)).val = 0 := by
    rcases System.Platform.numBits_eq with h | h <;> simp [IScalar.hcast_val_eq]
  have d1 : (IScalar.hcast .U8 (1#isize : Isize)).val = 1 := by
    rcases System.Platform.numBits_eq with h | h <;> simp [IScalar.hcast_val_eq]
  have d2 : (IScalar.hcast .U8 (2#isize : Isize)).val = 2 := by
    rcases System.Platform.numBits_eq with h | h <;> simp [IScalar.hcast_val_eq]
  have c6 : (UScalar.cast .U8 (6#usize : Usize)).val = 6 := by simp [UScalar.cast_val_eq]
  have c8 : (UScalar.cast .U8 (8#usize : Usize)).val = 8 := by simp [UScalar.cast_val_eq]
  have c10 : (UScalar.cast .U8 (10#usize : Usize)).val = 10 := by simp [UScalar.cast_val_eq]
  have b0 : ∀ ty, (UScalar.cast_fromBool ty false).val = 0 := by simp
  have b1 : ∀ ty, (UScalar.cast_fromBool ty true).val = 1 := by simp
  have := b0 .U8; have := b1 .U8; have := b0 .Usize; have := b1 .Usize
  unfold pins.level1.class pins.one pins.two pins.NO_LEVEL pins.level
  rcases hn with rfl | rfl | rfl <;> cases d <;> cases sm <;>
    simp (disch := decide) only [v6, v8, v10, n6, n8, index_eq, bind_tc_ok, lift, Bool.false_eq_true, if_false, if_true,
      read_discriminant, pins.Rounding.read_discriminant]
  all_goals
    simp only [Std.uncurry, bind_tc_ok, Bool.false_eq_true, if_false, if_true]
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨i4, h4⟩
    step as ⟨i6, h6⟩
    step as ⟨i7, h7⟩
    step as ⟨i8, h8⟩
    step as ⟨i10, h10⟩
    step as ⟨i11, h11⟩
    refine ⟨by simp only [byteN, Bool.toNat_false, Bool.toNat_true]; omega, rfl, rfl, by simp, by simp [rowBits]; omega, by simp,
      by simp, by simp only [h11], WP.spec_mono (shapes_spec _ (by simp only [h11]; simp) (by simp)) fun v hv => ?_⟩
    rw [hv]
    simp [shapesN, h11, List.range_succ]

/-- The rows of the table. -/
def pinRow (i : ℕ) : pins.Rounding × ℕ × Bool :=
  ([(.Rounded, 6), (.Rounded, 8), (.Rounded, 10), (.Unrounded, 10), (.Absent, 6), (.Absent, 8), (.Absent, 10)].getD (i % 7)
    (.Absent, 0)).map id (·, decide (7 ≤ i))
theorem classes_spec (sm : Bool) : pins.level1.classes sm ⦃ a => ∀ i (h : i < 7),
    IsRow (a.val[i]'(by simpa using h)) (pinRow i).1 (pinRow i).2.1 sm ⦄ := by
  unfold pins.level1.classes
  step with class_spec as ⟨p0, h0⟩
  step with class_spec as ⟨p1, h1⟩
  step with class_spec as ⟨p2, h2⟩
  step with class_spec as ⟨p3, h3⟩
  step with class_spec as ⟨p4, h4⟩
  step with class_spec as ⟨p5, h5⟩
  step with class_spec as ⟨p6, h6⟩
  intro i h
  interval_cases i <;> simpa [pinRow] using ‹_›
theorem PINS_spec : pins.level1.PINS ⦃ a => ∀ i (h : i < 14),
    IsRow (a.val[i]'(by simpa using h)) (pinRow i).1 (pinRow i).2.1 (pinRow i).2.2 ⦄ := by
  unfold pins.level1.PINS
  step with classes_spec as ⟨a, ha⟩
  step with classes_spec as ⟨b, hb⟩
  step*
  intro i h
  subst_vars
  interval_cases i <;> first
    | exact ha _ (by norm_num)
    | exact hb _ (by norm_num)

end Refine.Flat.Code
