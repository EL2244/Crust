import Refine.MoulinUnaided.Proof.Engine.Sample
import Refine.MoulinUnaided.Proof.Answers
import Refine.MoulinUnaided.Proof.WireCode
/-! # src/engine/project.rs: the codes of a matrix -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.MoulinUnaided.Engine
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust moulin_unaided moulin_mpc Finset Common
open _root_.Moulin.Engine Refine.MoulinUnaided.Ring
open Refine.MoulinUnaided.Wire (Calls Stream purpose ascii Landed LandedIs Fits fieldOf formOf EngineStep Holding Ends check)
open _root_.Moulin (Fp)
open engine.project

/-! ## Bytes of words -/
/-- Byte b of x. -/
def byteOf (x b : ℕ) : ℕ := x / 256 ^ b % 256
theorem byteOf_succ (x b : ℕ) : byteOf x (b + 1) = byteOf (x / 256) b := by
  rw [byteOf, byteOf, Nat.div_div_eq_div_mul, pow_succ']
theorem byteOf_lt (x b : ℕ) : byteOf x b < 256 := Nat.mod_lt _ (by decide)
theorem byteOf_sum (n : ℕ) : ∀ x f g : ℕ, (∀ b < n, 3 * byteOf x b + byteOf f b + byteOf g b < 256) →
    ∀ b < n, byteOf (x * 3 + f + g) b = 3 * byteOf x b + byteOf f b + byteOf g b := by
  induction n with
  | zero => exact fun _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro x f g h b hb
    have h0 := h 0 (by omega)
    simp only [byteOf, pow_zero, Nat.div_one] at h0
    cases b with
    | zero => simp only [byteOf, pow_zero, Nat.div_one]; omega
    | succ b =>
      simp only [byteOf_succ]
      rw [show (x * 3 + f + g) / 256 = x / 256 * 3 + f / 256 + g / 256 by omega]
      exact ih _ _ _ (fun c hc => by simpa only [byteOf_succ] using h (c + 1) (by omega)) b (by omega)
theorem byteOf_two (x b : ℕ) : byteOf x b = x / 2 ^ (8 * b) % 2 ^ 8 := by rw [byteOf, pow_mul]; rfl
theorem byteOf_wrap (x : ℕ) {b : ℕ} (hb : b < 8) : byteOf (x % 2 ^ 64) b = byteOf x b := by
  rw [byteOf_two, byteOf_two, show 64 = 8 * b + (64 - 8 * b) by omega, pow_add, Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega))]
theorem byteOf_and (x y b : ℕ) : byteOf (x &&& y) b = byteOf x b &&& byteOf y b := by
  rw [byteOf_two, byteOf_two, byteOf_two, Nat.and_div_two_pow, Nat.and_mod_two_pow]
theorem byteOf_bit (x b : ℕ) {e : ℕ} (he : e < 8) : byteOf x b / 2 ^ e % 2 = x / 2 ^ (8 * b + e) % 2 := by
  rw [byteOf_two, show 8 = e + (8 - e) by omega, pow_add 2 e, Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega)), Nat.div_div_eq_div_mul, ← pow_add, show e + (8 - e) = 8 by omega]
theorem byteOf_lead (n : ℕ) : ∀ (t : moulin_core.Xof), ∀ b < n, byteOf (t.lead n) b = (t b).val := by
  induction n with
  | zero => exact fun _ _ h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro t b hb
    have e : t.lead (n + 1) = (t 0).val + 256 * (t.past 1).lead n := by
      simp only [moulin_core.Xof.lead, moulin_core.Xof.past, sum_range_succ', mul_sum, pow_succ, pow_zero, mul_one, Nat.add_comm 1]
      rw [add_comm]; congr 1; exact sum_congr rfl fun i _ => by ring
    have := (t 0).2
    cases b with
    | zero => simp only [byteOf, pow_zero, Nat.div_one, e]; omega
    | succ b =>
      rw [byteOf_succ, e, show ((t 0).val + 256 * (t.past 1).lead n) / 256 = (t.past 1).lead n by omega, ih _ b (by omega)]
      simp only [moulin_core.Xof.past, Nat.add_comm 1]
/-- The digit of column c of a row, and the code of four rows. -/
def digitOf (w c : ℕ) : ℕ := w / 2 ^ (2 * c) % 2 + w / 2 ^ (2 * c) % 2 * (w / 2 ^ (2 * c + 1) % 2)
def dig (f : Stream) (c : ℕ) : ℕ := bit f (2 * c) + bit f (2 * c) * bit f (2 * c + 1)
def horner (d : ℕ → ℕ) : ℕ → ℕ | 0 => 0 | k + 1 => 3 * horner d k + d (3 - k)
theorem bit_lt (f : Stream) (i : ℕ) : bit f i < 2 := Nat.mod_lt _ (by decide)
theorem dig_le (f : Stream) (c : ℕ) : dig f c ≤ 2 := by
  have := bit_lt f (2 * c); have := bit_lt f (2 * c + 1); unfold dig; nlinarith
theorem digitOf_le (w c : ℕ) : digitOf w c ≤ 2 := by
  unfold digitOf
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ (2 * c)) with z | z <;> rw [z] <;> omega
theorem horner_lt {d : ℕ → ℕ} (h : ∀ l, d l ≤ 2) (k : ℕ) : horner d k < 3 ^ k := by
  induction k with
  | zero => exact Nat.one_pos
  | succ k ih => have := h (3 - k); rw [horner, pow_succ]; omega
theorem horner_digit {d : ℕ → ℕ} (h : ∀ l, d l ≤ 2) {k : ℕ} (hk : k < 4) : horner d 4 / 3 ^ k % 3 = d k := by
  have := h 0; have := h 1; have := h 2; have := h 3
  simp only [horner]
  obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  all_goals norm_num; omega
theorem digitOf_lead (t : moulin_core.Xof) {c : ℕ} (hc : c < 32) : digitOf (t.lead 8) c = dig t c := by
  have key (j) (hj : j < 64) : t.lead 8 / 2 ^ j % 2 = bit t j := by
    rw [bit, ← byteOf_lead 8 t _ (by omega), byteOf_bit _ _ (by omega), Nat.div_add_mod]
  rw [digitOf, dig, key _ (by omega), key _ (by omega)]
theorem dig_past (f : Stream) {p : ℕ} (hp : 4 ∣ p) (c : ℕ) : dig (moulin_core.Xof.past f (p / 4)) c = dig f (p + c) := by
  obtain ⟨q, rfl⟩ := hp
  have key (j) : bit (moulin_core.Xof.past f (4 * q / 4)) j = bit f (8 * q + j) := by
    rw [bit, bit, moulin_core.Xof.past, show (8 * q + j) / 8 = 4 * q / 4 + j / 8 by omega, show (8 * q + j) % 8 = j % 8 by omega]
  rw [dig, dig, key, key, show 2 * (4 * q + c) = 8 * q + 2 * c by omega, Nat.add_assoc]

variable [X : Ext]
theorem array_at {α : Type} [Inhabited α] {N : Usize} (a : Array α N) {i : Usize} (h : i.val < N.val) :
    a.index_usize i = ok a.val[i.val]! := by
  obtain ⟨y, e1, e2⟩ := spec_imp_exists (Array.index_usize_spec a i (by simpa using h))
  rw [e1, e2, getElem!_pos a.val _ (by simpa using h)]
theorem set_get {α : Type} [Inhabited α] (l : List α) (i j : ℕ) (x : α) :
    (l.set i x)[j]! = if i = j ∧ i < l.length then x else l[j]! := by
  by_cases h : i = j ∧ i < l.length
  · obtain ⟨rfl, h⟩ := h
    rw [if_pos ⟨rfl, h⟩, getElem!_pos _ _ (by simpa using h), List.getElem_set_self]
  · rw [if_neg h]
    by_cases e : i = j
    · subst e; rw [List.set_eq_of_length_le (by omega)]
    · simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne e]
theorem codes_of_spec (w : Array U64 4#usize) : codes_of w ⦃ r => ∀ s < 4, ∀ b < 8,
    byteOf r.val[s]!.val b = horner (fun l => digitOf w.val[l]!.val (4 * b + s)) 4 ⦄ := by
  have zero (b) : byteOf 0 b = 0 := by simp [byteOf]
  unfold codes_of codes_of_loop0
  refine index_loop _ (fun t (r : Array U64 4#usize) => ∀ s < 4, ∀ b < 8,
    byteOf r.val[s]!.val b = horner (fun l => digitOf w.val[l]!.val (4 * b + s)) (if s < t then 4 else 0)) _ _ _ _ (by decide)
    (fun s hs b _ => ?_) ?_ ?_
  · obtain rfl | rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
    all_goals exact zero b
  · intro s it it' r hs e h
    have hs : s.val < 4 := hs
    simp only [codes_of_loop0.body, e, bind_tc_ok]
    unfold codes_of_loop0_loop0
    refine spec_bind (index_loop _ (fun k (r : Array U64 4#usize) => ∀ s' < 4, ∀ b < 8, byteOf r.val[s']!.val b =
        horner (fun l => digitOf w.val[l]!.val (4 * b + s')) (if s' < s.val then 4 else if s' = s.val then k else 0))
      (fun r => ∀ s' < 4, ∀ b < 8, byteOf r.val[s']!.val b =
        horner (fun l => digitOf w.val[l]!.val (4 * b + s')) (if s' < s.val + 1 then 4 else 0)) _ _ _ (by decide)
      (fun s' h1 b h2 => by rw [h s' h1 b h2]; simp) ?_ ?_) fun r' h' => spec.ret ⟨r', rfl, h'⟩
    · intro k jt jt' r hk e' h
      have hk : k.val < 4 := hk
      simp only [codes_of_loop0_loop0.body, e', bind_tc_ok, Std.uncurry_apply_pair]
      step as ⟨i, hi⟩
      rw [array_at w (by show _ < 4; omega), bind_tc_ok]
      step as ⟨i2, h2⟩
      step as ⟨word, hw⟩
      simp only [Std.lift, bind_tc_ok, array_at r (i := s) hs]
      step as ⟨i6, h6⟩
      refine spec_bind (Array.update_spec r s _ (by simpa using hs)) fun a ha => spec.ret ⟨a, rfl, fun s' h1 b hb => ?_⟩
      rw [show a.val = r.val.set s.val _ by rw [ha, Array.set_val_eq], set_get]
      by_cases q : s.val = s'
      · subst q
        have low (c) (hc : c < 8) : byteOf (word &&& 72340172838076673#u64).val c = w.val[i.val]!.val / 2 ^ (2 * (4 * c + s.val)) % 2 := by
          rw [UScalar.val_and, byteOf_and, show byteOf (72340172838076673#u64).val c = 1 by interval_cases c <;> decide, Nat.and_one_is_mod,
            ← Nat.div_one (byteOf _ _), ← pow_zero 2, byteOf_bit _ _ (by omega), hw, h2, Nat.shiftRight_eq_div_pow,
            Nat.div_div_eq_div_mul, ← pow_add]
          congr 3; omega
        have both (c) (hc : c < 8) : byteOf (word &&& 72340172838076673#u64).val c +
            byteOf ((word &&& 72340172838076673#u64) &&& i6).val c = digitOf w.val[i.val]!.val (4 * c + s.val) := by
          have next : byteOf i6.val c % 2 = w.val[i.val]!.val / 2 ^ (2 * (4 * c + s.val) + 1) % 2 := by
            rw [← Nat.div_one (byteOf _ _), ← pow_zero 2, byteOf_bit _ _ (by omega), h6, hw, h2, Nat.shiftRight_eq_div_pow,
              Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_add, ← pow_add]
            congr 3; omega
          rw [UScalar.val_and _ i6, byteOf_and, low c hc, digitOf, ← next]
          rcases Nat.mod_two_eq_zero_or_one (w.val[i.val]!.val / 2 ^ (2 * (4 * c + s.val))) with z | z <;> rw [z]
          · simp
          · rw [Nat.and_comm, Nat.and_one_is_mod, one_mul]
        have old (c) (hc : c < 8) := h s.val hs c hc
        simp only [lt_irrefl, if_false, if_true] at old ⊢
        rw [if_pos ⟨trivial, by simpa using hs⟩, core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_add_val_eq,
          core.num.U64.wrapping_mul_val_eq, show UScalar.size .U64 = 2 ^ 64 by simp only [UScalar.size, UScalarTy.numBits],
          Nat.mod_add_mod, Nat.add_assoc, Nat.mod_add_mod, ← Nat.add_assoc, byteOf_wrap _ hb, show (3#u64).val = 3 from rfl,
          byteOf_sum 8 _ _ _ (fun c hc => ?_) b hb, Nat.add_assoc, both b hb, old b hb, horner, hi]
        have := horner_lt (d := fun l => digitOf w.val[l]!.val (4 * c + s.val)) (fun _ => digitOf_le _ _) k.val
        have : 3 ^ k.val ≤ 3 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
        have := digitOf_le w.val[i.val]!.val (4 * c + s.val)
        rw [Nat.add_assoc, both c hc, old c hc]; omega
      · rw [if_neg fun z => q z.1, h s' h1 b hb, if_neg (Ne.symm q), if_neg (Ne.symm q)]
    · intro jt jt' r e' h
      simp only [codes_of_loop0_loop0.body, e', bind_tc_ok]
      refine spec.ret ⟨r, rfl, fun s' h1 b h2 => ?_⟩
      rw [h s' h1 b h2]
      congr 1
      split_ifs <;> first | rfl | omega
  · intro it it' r e h
    simp only [codes_of_loop0.body, e, bind_tc_ok]
    exact spec.ret ⟨r, rfl, fun s hs b hb => by rw [h s hs b hb, if_pos (show s < (4#usize).val from hs)]⟩

/-! ## Matrices -/
abbrev Codes := alloc.vec.Vec (Array (Array U8 16#usize) 64#usize)
/-- The code of group g in column c of block b. -/
def codeAt (v : Codes) (b g c : ℕ) : ℕ := (((v.val[b]!).val[g]!).val[c]!).val
/-- There are n blocks, and the cells of D hold their values T. -/
def Filled (v : Codes) (n : ℕ) (T : ℕ → ℕ → ℕ → ℕ) (D : ℕ → ℕ → ℕ → Prop) : Prop :=
  v.val.length = n ∧ ∀ b < n, ∀ g < 64, ∀ c < 16, D b g c → codeAt v b g c = T b g c
theorem Filled.weaken {v n T D D'} (h : Filled v n T D) (e : ∀ b < n, ∀ g < 64, ∀ c < 16, D' b g c → D b g c) : Filled v n T D' :=
  ⟨h.1, fun b hb g hg c hc d => h.2 b hb g hg c hc (e b hb g hg c hc d)⟩
/-- One cell gets its value. -/
theorem Filled.put {v : Codes} {n T D} (h : Filled v n T D) {b g c : Usize} (hb : b.val < n) (hg : g.val < 64) (hc : c.val < 16)
    {β : Type} {Q : β → Prop} {x : Result U8} {F : (_ → Codes) → (_ → _) → _ → Result β} (hx : x ⦃ y => y.val = T b g c ⦄)
    (hF : ∀ back back1 a2, Filled (back (back1 a2)) n T (fun b' g' c' => D b' g' c' ∨ b' = b ∧ g' = g ∧ c' = c) →
      F back back1 a2 ⦃ y => Q y ⦄) :
    (do let (a, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice _) v b
        let (a1, back1) ← Array.index_mut_usize a g
        let y ← x
        let a2 ← Array.update a1 c y
        F back back1 a2) ⦃ y => Q y ⦄ := by
  rw [alloc.vec.Vec.index_mut_slice_index]
  refine spec_bind (alloc.vec.Vec.index_mut_usize_spec v b (show b.val < v.val.length from h.1 ▸ hb)) ?_
  rintro ⟨a, back⟩ ⟨ha, hback⟩
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (Array.index_mut_usize_spec a g (by simpa using hg)) ?_
  rintro ⟨a1, back1⟩ ⟨ha1, hback1⟩
  simp only [Std.uncurry_apply_pair]
  refine spec_bind hx fun y hy => spec_bind (Array.update_spec a1 c y (by simpa using hc)) fun a2 h2 => hF _ _ _ ?_
  have e : (back (back1 a2)).val = v.val.set b.val (a.set g (a1.set c y)) := by
    rw [show back = _ from hback, show back1 = _ from hback1, h2, alloc.vec.Vec.set_val_eq]
  have ea : a = v.val[b.val]! := by rw [getElem!_pos v.val _ (h.1 ▸ hb)]; exact ha
  have ea1 : a1 = a.val[g.val]! := by rw [getElem!_pos a.val _ (by simpa using hg)]; exact ha1
  refine ⟨by rw [e, List.length_set, h.1], fun b' hb' g' hg' c' hc' d => ?_⟩
  have old := h.2 b' hb' g' hg' c' hc'
  rw [codeAt, e, set_get]
  by_cases q : b.val = b'
  · rw [if_pos ⟨q, h.1 ▸ hb⟩, Array.set_val_eq, set_get]
    by_cases q1 : g.val = g'
    · rw [if_pos ⟨q1, by simpa using hg⟩, Array.set_val_eq, set_get]
      by_cases q2 : c.val = c'
      · rw [if_pos ⟨q2, by simpa using hc⟩, hy, q, q1, q2]
      · rw [if_neg fun z => q2 z.1, ea1, ea, q, q1]; exact old (d.resolve_right fun z => q2 z.2.2.symm)
    · rw [if_neg fun z => q1 z.1, ea, q]; exact old (d.resolve_right fun z => q1 z.2.1.symm)
  · rw [if_neg fun z => q z.1]; exact old (d.resolve_right fun z => q z.1.symm)
theorem block16 : BLOCK.val = 16 := by unfold BLOCK; rfl
theorem groups_eq : GROUPS ⦃ r => r.val = 64 ⦄ := by
  unfold GROUPS engine.params.ROWS
  step*
theorem byte_cast {x y : U64} {k b : ℕ} (h : y.val = x.val >>> k) (hk : k = 8 * b) : (UScalar.cast .U8 y).val = byteOf x.val b := by
  rw [UScalar.cast_val_eq, h, hk, Nat.shiftRight_eq_div_pow, byteOf_two]; rfl
theorem pair_spec {v : Codes} {n T D} (h : Filled v n T D) {g p : Usize} (hg : g.val < 64) (hp : 2 * p.val + 1 < n)
    {w : Array U64 4#usize} (hw : ∀ e < 2, ∀ c < 16, byteOf w.val[c % 4]!.val (4 * e + c / 4) = T (2 * p.val + e) g c) :
    Matrix.next_span_loop0_loop0_loop0 ⟨0#usize, BLOCK⟩ v g p w ⦃ v' =>
      Filled v' n T fun b g' c => D b g' c ∨ b / 2 = p.val ∧ g' = g.val ⦄ := by
  have len := h.1
  unfold Matrix.next_span_loop0_loop0_loop0
  refine index_loop _ (fun t v' => Filled v' n T fun b g' c => D b g' c ∨ b / 2 = p.val ∧ g' = g.val ∧ c < t) _ _ _ _ (by simp)
    (h.weaken fun _ _ _ _ _ _ d => d.elim id fun z => absurd z.2.2 (Nat.not_lt_zero _)) ?_ ?_
  · intro c it it' v1 hc e h1
    rw [block16] at hc
    simp only [Matrix.next_span_loop0_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨i, hi⟩
    rw [array_at w (by show _ < 4; omega), bind_tc_ok]
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    step as ⟨i5, h5⟩
    rw [← alloc.vec.Vec.index_mut_slice_index]
    refine h1.put (by omega) hg hc (spec.ret ?_) fun back back1 a2 f1 => ?_
    · rw [byte_cast h4 (h3.trans (congrArg _ h2)), hi, h5]; simpa using hw 0 (by omega) c hc
    step as ⟨i7, h7⟩
    rw [array_at w (by show _ < 4; omega), bind_tc_ok]
    step as ⟨i9, h9⟩
    step as ⟨i10, h10⟩
    step as ⟨i11, h11⟩
    step as ⟨i12, h12⟩
    step as ⟨i13, h13⟩
    step as ⟨i14, h14⟩
    rw [← alloc.vec.Vec.index_mut_slice_index]
    refine f1.put (by omega) hg hc (spec.ret ?_) fun back' back1' a6 f2 => spec.ret ⟨_, rfl, f2.weaken fun b _ g' _ c' _ d => ?_⟩
    · rw [byte_cast h12 (b := 4 * 1 + c.val / 4) (by omega), h7, h14, h13]; exact hw 1 (by omega) c hc
    · rcases d with d | ⟨d1, d2, d3⟩
      · exact .inl (.inl (.inl d))
      · by_cases q : c' = c.val
        · by_cases q' : b = i5.val
          · exact .inl (.inr ⟨q', d2, q⟩)
          · exact .inr ⟨by omega, d2, q⟩
        · exact .inl (.inl (.inr ⟨d1, d2, by omega⟩))
  · intro it it' v1 e h1
    simp only [Matrix.next_span_loop0_loop0_loop0.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, h1.weaken fun _ _ _ _ c hc d => d.imp id fun z => ⟨z.1, z.2, block16 ▸ hc⟩⟩
/-- Entry c of a row. -/
def entryAt (f : Stream) (c : ℕ) : ℤ := bit f (2 * c) * (1 - 2 * bit f (2 * c + 1))
/-- The columns that are read at once, and the stride of the entries, for list i. -/
def spanOf : ℕ → ℕ | 2 => 2048 | _ => 16384
theorem span_cases (i : ℕ) : spanOf i = 2048 ∨ spanOf i = 16384 := by unfold spanOf; split <;> simp
/-- The code of the four rows of group g in column c. -/
def codeOf (f : ℕ → Stream) (g c : ℕ) : ℕ := horner (fun l => dig (f (4 * g + l)) c) 4
instance : Inhabited moulin_core.hash.Four := ⟨⟨fun _ _ => 0⟩⟩
/-- The streams of group g have read P g columns. -/
def Lanes (l : List moulin_core.hash.Four) (f : ℕ → Stream) (P : ℕ → ℕ) : Prop :=
  l.length = 64 ∧ ∀ g < 64, ∀ k < 4, l[g]!.lanes k = moulin_core.Xof.past (f (4 * g + k)) (P g / 4)
/-- The matrix of list i has the rows f, has read pos columns, and holds the codes of the last span if pos is not 0. -/
def MatrixAt (m : engine.project.Matrix) (f : ℕ → Stream) (i pos : ℕ) : Prop :=
  4 ∣ pos ∧ Lanes m.streams.val f (fun _ => pos) ∧
    Filled m.codes (spanOf i / 16) (fun b g c => codeOf f g (pos - spanOf i + 16 * b + c)) fun _ _ _ => spanOf i ≤ pos
theorem four_spec (s : moulin_core.hash.Four) : moulin_core.hash.Four.Insts.Moulin_mpcHashWords.four s ⦃ r =>
    (∀ k < 4, r.1.val[k]!.val = (s.lanes k).lead 8) ∧ ∀ k, r.2.lanes k = (s.lanes k).past 8 ⦄ := by
  unfold moulin_core.hash.Four.Insts.Moulin_mpcHashWords.four moulin_core.hash.Four.words
  simp only [Std.lift, bind_tc_ok, Array.to_slice_mut, Std.uncurry_apply_pair]
  refine spec.ret ⟨fun k hk => ?_, fun k => by simp⟩
  have small (t : moulin_core.Xof) : t.lead 8 < 2 ^ 64 := by
    have := (t 0).2; have := (t 1).2; have := (t 2).2; have := (t 3).2; have := (t 4).2; have := (t 5).2; have := (t 6).2
    have := (t 7).2
    simp only [moulin_core.Xof.lead, sum_range_succ, sum_range_zero]; omega
  have z (t : moulin_core.Xof) : t.past 0 = t := funext fun _ => by simp [moulin_core.Xof.past]
  rw [Array.from_slice_val _ _ (by simp)]
  have key : (BitVec.ofNat 64 (moulin_core.wordOfFour s.lanes k)).toNat = (s.lanes k).lead 8 := by
    rw [BitVec.toNat_ofNat, moulin_core.wordOfFour, Nat.mod_eq_of_lt hk, Nat.div_eq_of_lt hk, Nat.mul_zero, z, Nat.mod_eq_of_lt (small _)]
  obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  all_goals exact key
variable {H : Calls} {f : ℕ → Stream} {i pos : ℕ}
theorem matrix_next {m} (h : MatrixAt m f i pos) : Matrix.next_span m ⦃ m => MatrixAt m f i (pos + spanOf i) ⦄ := by
  obtain ⟨four, lanes, fill⟩ := h
  have sp := span_cases i
  let T (b g c : ℕ) := codeOf f g (pos + 16 * b + c)
  unfold Matrix.next_span Matrix.next_span_loop0
  refine spec_bind groups_eq fun n hn => ?_
  refine index_loop _ (fun t (m : engine.project.Matrix) => Lanes m.streams.val f (fun g => if g < t then pos + spanOf i else pos) ∧
    Filled m.codes (spanOf i / 16) T fun _ g _ => g < t) _ _ _ _ (by simp) ⟨lanes, fill.1, fun _ _ _ _ _ _ => nofun⟩ ?_ ?_
  · rintro g it it' m hg e ⟨l0, f0⟩
    rw [hn] at hg
    simp only [Matrix.next_span_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨pairs, hp⟩
    have hp : pairs.val = spanOf i / 32 := by rw [hp]; simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length, f0.1]; omega
    unfold Matrix.next_span_loop0_loop0
    let I (p : ℕ) (z : alloc.vec.Vec moulin_core.hash.Four × Codes) :=
      Lanes z.1.val f (fun g' => if g' < g.val then pos + spanOf i else if g' = g.val then pos + 32 * p else pos) ∧
        Filled z.2 (spanOf i / 16) T fun b g' _ => g' < g.val ∨ b / 2 < p ∧ g' = g.val
    refine spec_bind (index_loop _ I (I (spanOf i / 32)) _ _ _ (by simp) ⟨⟨l0.1, fun g' h1 k h2 => by rw [l0.2 g' h1 k h2]; simp⟩,
      f0.weaken fun _ _ _ _ _ _ d => d.elim id fun z => absurd z.1 (Nat.not_lt_zero _)⟩ ?_ ?_) ?_
    · rintro p jt jt' ⟨s, v⟩ lt e' ⟨l1, f1⟩
      dsimp only at l1 f1
      simp only [Matrix.next_span_loop0_loop0.body, e', bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.index_mut_slice_index]
      refine spec_bind (alloc.vec.Vec.index_mut_usize_spec s g (show g.val < s.val.length from l1.1 ▸ hg)) ?_
      rintro ⟨x, back⟩ ⟨hx, hback⟩
      have hx : x = s.val[g.val]! := by rw [getElem!_pos s.val _ (l1.1 ▸ hg)]; exact hx
      have now (k) (hk : k < 4) : x.lanes k = moulin_core.Xof.past (f (4 * g.val + k)) ((pos + 32 * p.val) / 4) := by
        rw [hx, l1.2 g hg k hk]; simp
      simp only [Std.uncurry_apply_pair]
      refine spec_bind (four_spec x) ?_
      rintro ⟨a, x1⟩ ⟨ha, h1⟩
      simp only [Std.uncurry_apply_pair]
      refine spec_bind (codes_of_spec a) fun w hw => ?_
      refine spec_bind (pair_spec f1 hg (by omega) fun e he c hc => ?_) fun v1 f2 => spec.ret ⟨(back x1, v1), rfl, ⟨?_, ?_⟩,
        f2.weaken fun b _ g' _ _ _ d => ?_⟩
      · rw [hw _ (by omega) _ (by omega)]
        simp only [T, codeOf, horner]
        rw [ha 0 (by omega), ha 1 (by omega), ha 2 (by omega), ha 3 (by omega), now 0 (by omega), now 1 (by omega), now 2 (by omega),
          now 3 (by omega)]
        simp only [digitOf_lead _ (show 4 * (4 * e + c / 4) + c % 4 < 32 by omega), dig_past _ (show 4 ∣ pos + 32 * p.val by omega),
          show pos + 32 * p.val + (4 * (4 * e + c / 4) + c % 4) = pos + 16 * (2 * p.val + e) + c by omega]
      · rw [show back = _ from hback, alloc.vec.Vec.set_val_eq, List.length_set, l1.1]
      · intro g' h2 k h3
        rw [show back = _ from hback, alloc.vec.Vec.set_val_eq, set_get]
        by_cases q : g.val = g'
        · subst q
          rw [if_pos ⟨rfl, l1.1 ▸ hg⟩, show x1.lanes k = _ from h1 k, now k h3]
          simp only [lt_irrefl, if_false, if_true]
          exact funext fun j => by simp only [moulin_core.Xof.past]; congr 1; omega
        · rw [if_neg fun z => q z.1, l1.2 g' h2 k h3]; simp only [if_neg (Ne.symm q)]
      · rcases d with d | d
        · exact .inl (.inl d)
        · by_cases q : b / 2 = p.val
          · exact .inr ⟨q, d.2⟩
          · exact .inl (.inr ⟨by omega, d.2⟩)
    · rintro jt jt' ⟨s, v⟩ e' b
      simp only [Matrix.next_span_loop0_loop0.body, e', bind_tc_ok]
      exact spec.ret ⟨_, rfl, hp ▸ b⟩
    · rintro ⟨s, v⟩ ⟨l1, f1⟩
      refine spec.ret ⟨_, rfl, ⟨l1.1, fun g' h1 k h2 => ?_⟩, f1.weaken fun b hb g' _ _ _ d => by omega⟩
      rw [l1.2 g' h1 k h2]
      congr 2
      dsimp only
      split_ifs <;> omega
  · rintro it it' m e ⟨l0, f0⟩
    simp only [Matrix.next_span_loop0.body, e, bind_tc_ok]
    rw [hn] at l0 f0
    exact spec.ret ⟨_, rfl, by omega, ⟨l0.1, fun g h1 k h2 => by rw [l0.2 g h1 k h2]; simp only [if_pos h1]⟩,
      by simpa only [Nat.add_sub_cancel] using f0.weaken fun _ _ _ h _ _ _ => h⟩
theorem toss_stream (hH : Serves H) (t : toss.Coin) {k r : Usize} (hk : k.val < 2 ^ 16) (hr : r.val < 2 ^ 16) :
    t.stream k r = ok (moulin_core.hash.opened 136#usize ((coinOf t).stream H k r)) := by
  have one : (1#usize <<< 16#i32) ⦃ (x : Usize) => x.val = 2 ^ 16 ⦄ := by
    have : 32 ≤ System.Platform.numBits := by cases System.Platform.numBits_eq <;> omega
    refine spec_mono (Usize.ShiftLeft_IScalar_spec _ _ (by decide) (by show (16 : ℤ) < _; omega)) fun x hx => ?_
    rw [hx.1]; exact Nat.mod_eq_of_lt (by show 65536 < _; scalar_tac)
  obtain ⟨x, e, hx⟩ := spec_imp_exists one
  have lab : bytes labels.TOSS.val = purpose "toss" := by unfold labels.TOSS; rw [toStr_bytes _ (by decide)]; decide
  have num {y : Usize} (hy : y.val < 2 ^ 16) : bytes (core.num.U16.to_le_bytes (UScalar.cast .U16 y)).val = Wire.le 2 y.val := by
    rw [u16_to_le, Wire.le_eq, show (UScalar.cast .U16 y).val = y.val by scalar_tac]
  unfold toss.Coin.stream
  simp only [e, massert, show k < x from hk.trans_eq hx.symm, show r < x from hr.trans_eq hx.symm, if_true, bind_tc_ok, Std.lift]
  rw [Wire.answers.g_eq, lab, (show H = Wire.calls from hH)]
  simp only [parts, Array.val_to_slice, List.map_cons, List.map_nil, Array.make_val, num hk, num hr, u16_to_le, Wire.Coin.stream, coinOf,
    Wire.le_eq]
theorem matrix_new (hH : Serves H) (t) (k : Usize) (hk : k.val < 3) :
    Matrix.new t k ⦃ m => MatrixAt m ((coinOf t).stream H (k + 1)) k 0 ⦄ := by
  unfold Matrix.new Matrix.new_loop
  refine spec_bind groups_eq fun _ _ => spec_bind groups_eq fun n hn => ?_
  refine spec_bind (push_loop (fun (s : moulin_core.hash.Four) (g : ℕ) => ∀ j < 4, s.lanes j = (coinOf t).stream H (k + 1) (4 * g + j))
    (fun v : alloc.vec.Vec _ => v.val) (fun g : Fin 64 => g.val) _ hn rfl (fun g it it' v hg e hv => ?_) fun it it' v e => ?_)
    fun v hv => ?_
  · simp only [Matrix.new_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨k1, h1⟩
    step as ⟨r, hr⟩
    rw [toss_stream hH t (by omega) (by omega), bind_tc_ok]
    step as ⟨r1, hr1⟩
    rw [toss_stream hH t (by omega) (by omega), bind_tc_ok]
    step as ⟨r2, hr2⟩
    rw [toss_stream hH t (by omega) (by omega), bind_tc_ok]
    step as ⟨r3, hr3⟩
    rw [toss_stream hH t (by omega) (by omega), bind_tc_ok, moulin_core.hash.Four.new]
    simp only [Std.lift, bind_tc_ok]
    rw [moulin_core.hash.Four.join, if_pos (by simp [moulin_core.hash.opened]), bind_tc_ok]
    refine spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)) fun v' h' => spec.ret ⟨v', _, rfl, h', fun j hj => ?_⟩
    obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    all_goals simp [moulin_core.hash.opened, h1, hr, hr1, hr2, hr3]
  · simp only [Matrix.new_loop.body, e, bind_tc_ok]; rfl
  have spans : SPANS ⦃ a => a.val[k.val]!.val = spanOf k ⦄ := by
    unfold SPANS ring.ESCROW ring.N
    step as ⟨x, hx⟩
    obtain e | e | e : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 := by omega
    all_goals rw [e]
    exacts [rfl, rfl, hx]
  refine spec_bind spans fun a ha => ?_
  rw [array_at a (show k.val < 3 from hk), bind_tc_ok]
  have := block16
  step as ⟨i4, h4⟩
  refine spec_bind (alloc.vec.from_elem_spec _ _ i4 ?_) fun c hc => spec.ret ⟨by simp, ⟨hv.1, fun g h1 j h2 => ?_⟩,
    by rw [hc.1, List.length_replicate, h4, ha, block16], fun _ _ _ _ _ _ d => by have := span_cases k; omega⟩
  · have inner (y : Array U8 16#usize) : (core.clone.CloneArray 16#usize core.clone.CloneU8).clone y = ok y := by
      obtain ⟨z, e1, e2⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU8 y fun _ _ => rfl)
      exact e1.trans (e2 ▸ rfl)
    obtain ⟨z, e1, e2⟩ := spec_imp_exists (core.array.CloneArray.clone_spec (core.clone.CloneArray 16#usize core.clone.CloneU8)
      (Array.repeat 64#usize (Array.repeat 16#usize 0#u8)) fun y _ => inner y)
    exact e1.trans (e2 ▸ rfl)
  · rw [hv.2 ⟨g, h1⟩ h1 j h2]; exact funext fun _ => by simp [moulin_core.Xof.past]
theorem code_facts (f : ℕ → Stream) (g c : ℕ) :
    codeOf f g c < 81 ∧ ∀ k < 4, ![0, 1, -1] (Fin.ofNat 3 (codeOf f g c / 3 ^ k)) = entryAt (f (4 * g + k)) c := by
  refine ⟨horner_lt (fun _ => dig_le _ _) 4, fun k hk => ?_⟩
  rw [show Fin.ofNat 3 (codeOf f g c / 3 ^ k) = Fin.ofNat 3 (dig (f (4 * g + k)) c) from Fin.ext (by
    rw [Fin.val_ofNat, Fin.val_ofNat, codeOf, horner_digit (fun _ => dig_le _ _) hk, Nat.mod_eq_of_lt (Nat.lt_succ_of_le (dig_le _ _))]),
    dig, entryAt]
  have a := bit_lt (f (4 * g + k)) (2 * c); have b := bit_lt (f (4 * g + k)) (2 * c + 1)
  generalize bit (f (4 * g + k)) (2 * c) = x at a ⊢
  generalize bit (f (4 * g + k)) (2 * c + 1) = y at b ⊢
  interval_cases x <;> interval_cases y <;> rfl
/-- What the codes of the last span say. -/
theorem MatrixAt.codes {m} (h : MatrixAt m f i (pos + spanOf i)) : m.codes.val.length = spanOf i / 16 ∧
    ∀ b < spanOf i / 16, ∀ g < 64, ∀ c < 16, let code := (((m.codes.val[b]!).val[g]!).val[c]!).val
      code < 81 ∧ ∀ k < 4, ![0, 1, -1] (Fin.ofNat 3 (code / 3 ^ k)) = entryAt (f (4 * g + k)) (pos + 16 * b + c) := by
  refine ⟨h.2.2.1, fun b hb g hg c hc => ?_⟩
  have := h.2.2.2 b hb g hg c hc (Nat.le_add_left _ _)
  simp only [codeAt, Nat.add_sub_cancel] at this
  dsimp only
  rw [this]; exact code_facts _ _ _
end Refine.MoulinUnaided.Engine
