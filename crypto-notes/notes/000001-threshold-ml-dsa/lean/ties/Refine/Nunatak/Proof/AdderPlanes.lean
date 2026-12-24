import Refine.Nunatak.Statement.Adder
import Refine.Nunatak.Proof.Wipe
import Refine.Nunatak.Proof.Fill
import Refine.Mldsa.Proof.Keccak
import Nunatak.Proof.Adder.Rounds
/-! # Planes of bits: reads, writes, slices and bytes -/
noncomputable section
namespace Refine.Nunatak
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust Rust.Scalar _root_.Nunatak _root_.Nunatak.Adder nunatak
open nunatak.adder (Side Planes Draw Shares Evaluator)

theorem bit_test (x k : ℕ) : bit x k = if x.testBit k then 1 else 0 := by
  rw [bit_eq_mod, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ k) with h | h <;> simp [h]
theorem bit_zero (k : ℕ) : bit 0 k = 0 := by simp [bit]
theorem bit_xor (x y : U64) (k : ℕ) : bit (x ^^^ y).val k = bit x.val k + bit y.val k := by
  simp only [bit_test, UScalar.val_xor, Nat.testBit_xor]
  cases x.val.testBit k <;> cases y.val.testBit k <;> rfl
theorem bit_and (x y : U64) (k : ℕ) : bit (x &&& y).val k = bit x.val k * bit y.val k := by
  simp only [bit_test, UScalar.val_and, Nat.testBit_and]
  cases x.val.testBit k <;> cases y.val.testBit k <;> rfl
theorem bit_not (x : U64) {k : ℕ} (h : k < 64) : bit (~~~x).val k = 1 + bit x.val k := by
  have : (~~~x).val.testBit k = !x.val.testBit k := by
    show (~~~x.bv).toNat.testBit k = !x.bv.toNat.testBit k
    rw [BitVec.testBit_toNat, BitVec.testBit_toNat, BitVec.getLsbD_not]
    simp [h]
  simp only [bit_test, this]
  cases x.val.testBit k <;> rfl
theorem bit_mask {m : U64} {c : Prop} [Decidable c] (h : Mask m c) {k : ℕ} (hk : k < 64) : bit m.val k = if c then 1 else 0 := by
  rw [h.val, bit_test]
  split
  · rw [Nat.testBit_two_pow_sub_one]; simp [hk]
  · simp
theorem bit_mod (x : ℕ) {n p : ℕ} (h : p < n) : bit (x % 2 ^ n) p = bit x p := by
  simp [bit_test, Nat.testBit_mod_two_pow, h]
/-- Planes read the low n bits alone. -/
theorem sliced_mod {P : Planes} {n words : ℕ} {v : ℕ → ℕ} (h : Sliced P n words fun c => v c % 2 ^ n) : Sliced P n words v :=
  ⟨h.1, fun p hp c hc => (h.2 p hp c hc).trans (bit_mod _ hp)⟩

theorem precision_shape (side : Side) : adder.Side.precision side ⦃ r => r.val = (shape side).b ⦄ := by
  cases side <;> simp [adder.Side.precision, shape]
theorem top_shape (side : Side) : adder.Side.top side ⦃ r => r.val = (shape side).n - (shape side).b ⦄ := by
  cases side <;> simp [adder.Side.top, shape]
theorem shape_bounds (side : Side) : 14 ≤ (shape side).b ∧ (shape side).b + 3 ≤ (shape side).n ∧ (shape side).n ≤ 20 ∧
    (shape side).w = 3 := by
  cases side <;> simp [shape]
theorem width_shape (side : Side) : adder.Side.width side ⦃ r => r.val = (shape side).n ⦄ := by
  have := shape_bounds side
  unfold adder.Side.width
  step with precision_shape as ⟨a, ea⟩
  step with top_shape as ⟨b, eb⟩
  step as ⟨c, ec⟩
  omega
theorem steps_shape (side : Side) : adder.Side.steps side ⦃ r => r.val = (shape side).b - 3 ⦄ := by
  have := shape_bounds side
  unfold adder.Side.steps
  step with precision_shape as ⟨a, ea⟩
  step as ⟨c, ec⟩
  omega
theorem openings_shape (side : Side) : adder.Side.openings side ⦃ r => r.val = (shape side).n - 3 ⦄ := by
  have := shape_bounds side
  unfold adder.Side.openings
  step with steps_shape as ⟨a, ea⟩
  step with top_shape as ⟨b, eb⟩
  step as ⟨c, ec⟩
  omega

/-- Word w of plane p. -/
def wd (P : Planes) (p w : ℕ) : U64 := P.data.val[p * P.words.val + w]!
theorem bitAt_wd (P : Planes) (p c : ℕ) : bitAt P p c = bit (wd P p (c / 64)).val (c % 64) := rfl
theorem place_lt {p w n words : ℕ} (hp : p < n) (hw : w < words) : p * words + w < n * words :=
  calc p * words + w < p * words + words := by omega
    _ = (p + 1) * words := by ring
    _ ≤ n * words := Nat.mul_le_mul_right _ hp
theorem place_inj {p w p' w' words : ℕ} (hw : w < words) (hw' : w' < words) :
    p' * words + w' = p * words + w ↔ p' = p ∧ w' = w := by
  refine ⟨fun h => ?_, fun h => by rw [h.1, h.2]⟩
  have h1 := congrArg (· / words) h
  have h2 := congrArg (· % words) h
  simp only [Nat.mul_comm _ words, Nat.mul_add_div (by omega : 0 < words), Nat.mul_add_mod, Nat.div_eq_of_lt hw,
    Nat.div_eq_of_lt hw', Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt hw'] at h1 h2
  omega
theorem beyond {l : List U64} {j : ℕ} (h : l.length ≤ j) : (l[j]!).val = 0 := by
  rw [getElem!_neg l j (by omega)]; rfl
theorem wd_beyond {P : Planes} {n words p : ℕ} (h : Shaped P n words) (hp : n ≤ p) (w : ℕ) : (wd P p w).val = 0 :=
  beyond (by rw [h.2, h.1]; nlinarith)
theorem Blank.wd {P : Planes} {k p w : ℕ} (h : Blank P k) (hp : p < k) (hw : w < P.words.val) : (wd P p w).val = 0 :=
  h _ (place_lt hp hw)
theorem blank_of_wd {P : Planes} {k : ℕ} (h : ∀ p < k, ∀ w < P.words.val, (wd P p w).val = 0) : Blank P k := fun j hj => by
  have h0 : 0 < P.words.val := Nat.pos_of_ne_zero fun e => by simp [e] at hj
  have := h (j / P.words.val) (by rwa [Nat.div_lt_iff_lt_mul h0]) _ (Nat.mod_lt j h0)
  rwa [wd, Nat.div_add_mod'] at this
theorem len_le {T : Type} (v : alloc.vec.Vec T) : v.val.length ≤ Usize.max := v.property
theorem cap {n words : ℕ} (hn : n ≤ 64) (h : words < 2 ^ 20) : n * words ≤ Usize.max := by
  have := usize_big
  have := Nat.mul_le_mul hn h.le
  omega

theorem planes_zero_spec (count words : Usize) (h : count.val * words.val ≤ Usize.max) :
    adder.Planes.zero count words ⦃ P => Shaped P count.val words.val ∧ ∀ j : ℕ, (P.data.val[j]!).val = 0 ⦄ := by
  unfold adder.Planes.zero
  step as ⟨i, ei⟩
  step with zeros core.clone.CloneU64 (fun _ => rfl) as ⟨v, ev⟩
  refine ⟨⟨rfl, by rw [ev, List.length_replicate, ei]⟩, fun j => ?_⟩
  by_cases c : j < i.val
  · rw [ev, getElem!_pos _ _ (by simpa using c), List.getElem_replicate]; rfl
  · exact beyond (by rw [ev]; simpa using c)
theorem planes_get_spec {P : Planes} {n words : ℕ} (h : Shaped P n words) (p w : Usize) (hp : p.val < n) (hw : w.val < words) :
    adder.Planes.get P p w ⦃ x => x = wd P p.val w.val ⦄ := by
  have h1 := place_lt hp hw
  have h2 := len_le P.data
  obtain ⟨rfl, hl⟩ := h
  unfold adder.Planes.get
  step as ⟨i, ei⟩
  step as ⟨j, ej⟩
  step with vec_read as ⟨x, ex⟩
  rw [ex, ej, ei, wd]
theorem planes_set_spec {P : Planes} {n words : ℕ} (h : Shaped P n words) (p w : Usize) (v : U64) (hp : p.val < n) (hw : w.val < words) :
    adder.Planes.set P p w v ⦃ P' => Shaped P' n words ∧
      ∀ p' w', w' < words → wd P' p' w' = if p' = p.val ∧ w' = w.val then v else wd P p' w' ⦄ := by
  have h1 := place_lt hp hw
  have h2 := len_le P.data
  obtain ⟨rfl, hl⟩ := h
  unfold adder.Planes.set
  step as ⟨i, ei⟩
  step as ⟨j, ej⟩
  step with vec_write as ⟨x, back, _, hb⟩
  refine ⟨⟨rfl, by simp [hb, hl]⟩, fun p' w' hw' => ?_⟩
  simp only [wd, hb]
  rw [set_at _ _ _ _ (by omega), ej, ei]
  exact if_congr (place_inj hw hw') rfl rfl
theorem clone_planes (P : Planes) : adder.Planes.Insts.CoreCloneClone.clone P ⦃ Q => Q = P ⦄ := by
  unfold adder.Planes.Insts.CoreCloneClone.clone
  have : alloc.vec.CloneVec.clone core.clone.CloneU64 P.data = ok P.data := by
    obtain ⟨s', e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneU64.clone) (s := P.data.slice) fun _ _ => rfl)
    simp [alloc.vec.CloneVec.clone, e, ← h]
  simp [lift, this]

theorem size64' : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]
theorem size32' : U32.size = 2 ^ 32 := by simp [U32.size, U32.numBits]
theorem or_place {x b s : ℕ} (t : ℕ) (hb : b < 2) (h0 : bit x s = 0) :
    bit (x ||| b * 2 ^ s) t = if t = s then (b : Bit) else bit x t := by
  obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
  · split
    · simp [*]
    · simp
  · rw [bit_test, Nat.testBit_or, one_mul, Nat.testBit_two_pow]
    by_cases c : t = s
    · simp [c]
    · rw [if_neg c, bit_test, decide_eq_false (Ne.symm c), Bool.or_false]
theorem low_bit (x p : ℕ) : ((x >>> p &&& 1 : ℕ) : Bit) = bit x p := by
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, bit_eq_mod]

theorem planes_slice_spec (v : Slice U32) (width : Usize) (words : ℕ) (hv : v.val.length = 64 * words) (hw : words < 2 ^ 20)
    (hb : width.val ≤ 32) : Planes.slice v width ⦃ P => Sliced P width.val words fun c => (v.val[c]!).val ⦄ := by
  unfold adder.Planes.slice adder.Planes.slice_loop0
  step as ⟨n, en⟩
  have en' : n.val = words := by rw [en]; simp [hv]
  step with planes_zero_spec width n (by rw [en']; exact cap (by omega) hw) as ⟨Z, hZ, zZ⟩
  refine index_loop _ (fun k (P : Planes) => Shaped P width.val words ∧ ∀ p < width.val, ∀ c < 64 * words,
    bitAt P p c = if c < k then bit (v.val[c]!).val p else 0) _ _ _ _ (by simp)
    ⟨en' ▸ hZ, fun p _ c _ => by rw [bitAt, zZ, bit_zero]; rfl⟩ ?_ ?_
  · intro c it it' P hc e hP
    have hc' : c.val < 64 * words := by simpa [hv] using hc
    simp only [adder.Planes.slice_loop0.body, e, bind_tc_ok]
    unfold adder.Planes.slice_loop0_loop0
    refine spec_bind (index_loop _ (fun j (P : Planes) => Shaped P width.val words ∧ ∀ p < width.val, ∀ c' < 64 * words,
      bitAt P p c' = if c' < c.val ∨ c' = c.val ∧ p < j then bit (v.val[c']!).val p else 0)
      (fun P => Shaped P width.val words ∧ ∀ p < width.val, ∀ c' < 64 * words,
        bitAt P p c' = if c' < c.val + 1 then bit (v.val[c']!).val p else 0) _ _ _ (by simp)
      ⟨hP.1, fun p hp c' h => by simpa using hP.2 p hp c' h⟩ ?_ ?_) fun P' h => (spec_ok _).2 ⟨_, rfl, h⟩
    · intro p it it' Q hp e ⟨⟨q1, q2⟩, hQ⟩
      have h1 : p.val * words + c.val / 64 < width.val * words := place_lt hp (by omega)
      have h2 := len_le Q.data
      simp only [adder.Planes.slice_loop0_loop0.body, e, bind_tc_ok]
      step with slice_read as ⟨x, ex⟩
      step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      step as ⟨b, eb⟩
      have eb' : b.val = (v.val[c.val]!).val >>> p.val &&& 1 := by rw [eb, ← ex, ← e1]; simp [e2]
      have bb : b.val < 2 := by rw [eb', Nat.and_one_is_mod]; omega
      step as ⟨i3, e3⟩
      step as ⟨i4, e4⟩
      have e4' : i4.val = b.val * 2 ^ (c.val % 64) := by
        rw [e4, e3, Nat.shiftLeft_eq, size64']
        refine Nat.mod_eq_of_lt ?_
        have : 2 ^ (c.val % 64) ≤ 2 ^ 63 := Nat.pow_le_pow_right (by norm_num) (by omega)
        obtain h | h : b.val = 0 ∨ b.val = 1 := by omega
        all_goals rw [h]; omega
      step as ⟨i5, e5⟩
      step as ⟨i6, e6⟩
      step as ⟨i7, e7⟩
      have e7' : i7.val = p.val * words + c.val / 64 := by rw [e7, e5, e6, en']
      step with vec_write as ⟨old, back, eo, hback⟩
      step as ⟨i9, e9⟩
      refine ⟨_, rfl, ⟨q1, by simp [hback, q2]⟩, fun p' hp' c' hc'' => ?_⟩
      have hold := hQ p' hp' c' hc''
      simp only [bitAt, hback, q1] at hold ⊢
      rw [set_at _ _ _ _ (by omega), e7']
      by_cases same : p' * words + c' / 64 = p.val * words + c.val / 64
      · obtain ⟨rfl, e⟩ := (place_inj (by omega) (by omega)).1 same
        have h0 := hQ _ hp' c.val hc'
        simp only [bitAt, q1, lt_irrefl, and_false, or_false, if_false] at h0
        rw [if_pos same, e9, UScalar.val_or, e4', eo, e7', or_place _ bb h0, eb', low_bit]
        by_cases s : c' = c.val
        · simp [s]
        · rw [if_neg (by omega), ← e, hold]; exact if_congr (by omega) rfl rfl
      · rw [if_neg same, hold]
        refine if_congr ⟨fun h => by omega, fun h => ?_⟩ rfl rfl
        by_contra h'
        exact same (by rw [show p' = p.val by omega, show c' = c.val by omega])
    · intro it it' Q e hQ
      simp only [adder.Planes.slice_loop0_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hQ.1, fun p hp c' h => (hQ.2 p hp c' h).trans (if_congr (by omega) rfl rfl)⟩
  · intro it it' P e hP
    simp only [adder.Planes.slice_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hP.1, fun p hp c h => (hP.2 p hp c h).trans (if_pos (by simpa [hv] using h))⟩

theorem sum_lt (b : ℕ → Bit) (k : ℕ) : ∑ p ∈ Finset.range k, (b p).val * 2 ^ p < 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have : (b k).val < 2 := ZMod.val_lt _
    have := Nat.mul_le_mul_right (2 ^ k) (Nat.le_of_lt_succ this)
    rw [Finset.sum_range_succ, pow_succ]; omega
theorem unslice_spec (P : Planes) (count words : ℕ) (h : Shaped P count words) (h0 : 0 < words) (hw : words < 2 ^ 20)
    (hb : count ≤ 32) : Planes.unslice P ⦃ v => v.val.length = 64 * words ∧
      ∀ c < 64 * words, (v.val[c]!).val = ∑ p ∈ Finset.range count, (bitAt P p c).val * 2 ^ p ⦄ := by
  obtain ⟨q1, q2⟩ := h
  have hc := cap le_rfl hw
  have h2 := len_le P.data
  unfold adder.Planes.unslice adder.Planes.count adder.Planes.unslice_loop0
  step as ⟨n, en⟩
  have en' : n.val = count := by rw [en]; simp [q1, q2, h0]
  step as ⟨m, em⟩
  step with zeros core.clone.CloneU32 (fun _ => rfl) as ⟨o, eo⟩
  have lo : o.val.length = 64 * words := by rw [eo, List.length_replicate, em, q1]
  refine spec_mono (vec_fill _ id id (fun c (u : U32) => u.val = ∑ p ∈ Finset.range count, (bitAt P p c).val * 2 ^ p) _ _ o
    (by simp) (by simp) ?_ ?_) ?_
  · intro c it it' x _ hc' e lx ex
    have hc'' : c.val < 64 * words := by simpa [lo] using hc'
    simp only [adder.Planes.unslice_loop0.body, e, bind_tc_ok, id]
    unfold adder.Planes.unslice_loop0_loop0
    refine spec_bind (index_loop _ (fun j (z : alloc.vec.Vec U32) => ∃ u : U32, z.val = x.val.set c.val u ∧
      u.val = ∑ p ∈ Finset.range j, (bitAt P p c.val).val * 2 ^ p)
      (fun z => ∃ u : U32, z.val = x.val.set c.val u ∧ u.val = ∑ p ∈ Finset.range count, (bitAt P p c.val).val * 2 ^ p)
      _ _ _ (by simp) ⟨x.val[c.val]!, ?_, ?_⟩ ?_ ?_) fun z ⟨u, h1, h2⟩ => (spec_ok _).2 ⟨u, z, h2, h1, rfl⟩
    · rw [getElem!_pos x.val c.val (by omega), List.set_getElem_self]
    · rw [ex, eo, getElem!_pos _ _ (by simp; omega), List.getElem_replicate]; rfl
    · intro p it it' z hp e ⟨u, ez, eu⟩
      have h1 : p.val * words + c.val / 64 < count * words := place_lt (en' ▸ hp) (by omega)
      have lz : c.val < z.val.length := by rw [ez]; simp; omega
      simp only [adder.Planes.unslice_loop0_loop0.body, e, bind_tc_ok]
      step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      step as ⟨i3, e3⟩
      step with vec_read as ⟨i4, e4⟩
      step as ⟨i5, e5⟩
      step as ⟨i6, e6⟩
      step as ⟨i7, e7⟩
      step as ⟨i8, e8⟩
      have e8' : i8.val = (bitAt P p.val c.val).val := by
        rw [e8, UScalar.cast_val_eq, e7, UScalar.val_and, e6, e5, e4, e3, e2, e1, bitAt, bit_val, ← Nat.shiftRight_eq_div_pow]
        show (_ &&& 1) % _ = _
        rw [Nat.and_one_is_mod]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 32; omega)
      step as ⟨i9, e9⟩
      have bb : (bitAt P p.val c.val).val < 2 := ZMod.val_lt _
      have e9' : i9.val = (bitAt P p.val c.val).val * 2 ^ p.val := by
        rw [e9, e8', Nat.shiftLeft_eq, size32']
        refine Nat.mod_eq_of_lt ?_
        have : 2 ^ p.val ≤ 2 ^ 31 := Nat.pow_le_pow_right (by norm_num) (by omega)
        nlinarith
      step with vec_write z c lz as ⟨old, back, eo', hback⟩
      step as ⟨i11, e11⟩
      have eo'' : old = u := by rw [eo', ez, set_at _ _ _ _ (by omega), if_pos rfl]
      refine ⟨_, rfl, i11, by rw [hback, ez, List.set_set], ?_⟩
      rw [e11, or_high (k := p.val) (by rw [eo'', eu]; exact sum_lt _ _) e9', eo'', eu, Finset.sum_range_succ]
    · intro it it' z e hz
      simp only [adder.Planes.unslice_loop0_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, en' ▸ hz⟩
  · intro it it' y e
    simp [adder.Planes.unslice_loop0.body, e]
  · rintro _ ⟨y, rfl, ly, hy, _⟩
    exact ⟨ly.trans lo, fun c hc => hy c (by simp) (by simpa [lo] using hc)⟩

/-- Words as bytes. -/
def wb (l : List U64) : Bytes := l.flatMap fun x => le 8 x.val
theorem wb_length (l : List U64) : (wb l).length = 8 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [wb, List.flatMap_cons, List.length_append, le_length, List.length_cons] at ih ⊢; omega
theorem planeBytes_length {P : Planes} {n words first count : ℕ} (h : Shaped P n words) (hn : first + count ≤ n) :
    (planeBytes P first count).length = 8 * count * words := by
  have : (first + count) * words ≤ n * words := Nat.mul_le_mul_right _ hn
  show (wb _).length = _
  rw [wb_length, List.length_take, List.length_drop, h.1, h.2, min_eq_left (by rw [add_mul] at this; omega), mul_assoc]
theorem part_succ (l : List U64) {a k : ℕ} (ha : a ≤ k) (hk : k < l.length) :
    wb ((l.drop a).take (k + 1 - a)) = wb ((l.drop a).take (k - a)) ++ le 8 (l[k]!).val := by
  rw [show k + 1 - a = k - a + 1 by omega, List.take_add_one, List.getElem?_drop, show a + (k - a) = k by omega,
    List.getElem?_eq_getElem hk, getElem!_pos l k hk]
  simp [wb]
theorem part_set (l : List U64) {a k : ℕ} (y : U64) (ha : a ≤ k) (hk : k < l.length) :
    wb (((l.set k y).drop a).take (k + 1 - a)) = wb ((l.drop a).take (k - a)) ++ le 8 y.val := by
  rw [part_succ _ ha (by simpa using hk), set_at _ _ _ _ hk, if_pos rfl]
  congr 2
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.length_take, List.length_drop, List.length_set] at h1
  simp only [List.getElem_take, List.getElem_drop]
  exact List.getElem_set_ne (by omega) _
theorem le_number' (x : Bytes) : le x.length (number x) = x := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    rw [List.length_cons, le_succ, number_cons, show (a.val + 256 * number x) / 256 = number x by omega, ih]
    congr 1
    exact Fin.ext (by simp only [Fin.val_ofNat]; omega)
theorem from_le8 (b : Std.Array U8 8#usize) :
    lift (core.num.U64.from_le_bytes b) ⦃ y => le 8 y.val = bytes b.val ⦄ := by
  have := le_number' (bytes b.val)
  rw [bytes_length, show b.val.length = 8 from b.property] at this
  exact (spec_ok _).2 (by rw [u64_from_le, this])
theorem read_add' (f : ℕ → Fin 256) (i a b : ℕ) : Mldsa.read f i (a + b) = Mldsa.read f i a ++ Mldsa.read f (i + a) b := by
  simp only [Mldsa.read, List.ofFn_add, Fin.val_castLE, Fin.val_natAdd, add_assoc]
theorem take_add8 (x : Bytes) (a m : ℕ) : (x.drop a).take (m + 8) = (x.drop a).take m ++ (x.drop (a + m)).take 8 := by
  rw [List.take_add, List.drop_drop]

theorem planes_put_spec (P : Planes) (n words : ℕ) (first count : Usize) (out : alloc.vec.Vec U8) (h : Shaped P n words)
    (hn : first.val + count.val ≤ n) (h64 : n ≤ 64) (ho : out.val.length + 8 * count.val * words ≤ Usize.max) :
    Planes.put P first count out ⦃ r => bytes r.val = bytes out.val ++ planeBytes P first.val count.val ⦄ := by
  obtain ⟨rfl, hl⟩ := h
  have h1 : (first.val + count.val) * P.words.val ≤ n * P.words.val := Nat.mul_le_mul_right _ hn
  have h2 := len_le P.data
  have h3 := usize_big
  rw [add_mul] at h1; rw [mul_assoc] at ho
  unfold adder.Planes.put adder.Planes.put_loop
  step as ⟨a, ea⟩
  step as ⟨i, ei⟩
  step as ⟨b, eb⟩
  · rw [ei, add_mul]; omega
  rw [ei, add_mul] at eb
  refine index_loop _ (fun k (o : alloc.vec.Vec U8) => a.val ≤ k ∧ o.val.length = out.val.length + 8 * (k - a.val) ∧
    bytes o.val = bytes out.val ++ wb ((P.data.val.drop a.val).take (k - a.val))) _ _ _ _ (by omega) (by simp [wb]) ?_ ?_
  · intro k it it' o hk e ⟨h4, h5, h6⟩
    simp only [adder.Planes.put_loop.body, e, bind_tc_ok]
    step with vec_read as ⟨x, ex⟩
    step as ⟨y, ey⟩
    step as ⟨s, es⟩
    have es' : bytes s.val = le 8 x.val := by rw [es, to_slice_val, ey]; exact toLE_bytes 8 x.bv
    have ls : s.val.length = 8 := by simpa using congrArg List.length es'
    step as ⟨o', eo⟩
    refine ⟨_, rfl, by omega, by rw [eo, List.length_append]; omega, ?_⟩
    rw [eo, bytes_append, h6, es', part_succ _ h4 (by omega), ex, List.append_assoc]
  · intro it it' o e ⟨_, _, h6⟩
    simp only [adder.Planes.put_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [h6, eb, ea, Nat.add_sub_cancel_left]; rfl

theorem planes_take_spec (P : Planes) (n words : ℕ) (first count : Usize) (x : Slice U8) (a : Usize) (h : Shaped P n words)
    (hn : first.val + count.val ≤ n) (h64 : n ≤ 64) (ho : a.val + 8 * count.val * words ≤ Usize.max) :
    Planes.take P first count x a ⦃ e P' =>
      if a.val + 8 * count.val * words ≤ x.val.length then e.map (·.val) = some (a.val + 8 * count.val * words) ∧
        Shaped P' n words ∧ planeBytes P' first.val count.val = ((bytes x.val).drop a.val).take (8 * count.val * words) ∧
        ∀ j, j < first.val * words ∨ (first.val + count.val) * words ≤ j → P'.data.val[j]! = P.data.val[j]!
      else e = none ∧ P' = P ⦄ := by
  obtain ⟨rfl, hl⟩ := h
  have h1 : (first.val + count.val) * P.words.val ≤ n * P.words.val := Nat.mul_le_mul_right _ hn
  have h2 := len_le P.data
  have h3 := usize_big
  unfold adder.Planes.take adder.Planes.take_loop
  step as ⟨i, ei⟩
  step as ⟨i1, e1⟩
  · rw [ei]; omega
  step as ⟨z, ez⟩
  · rw [e1, ei]; omega
  rw [e1, ei] at ez
  split
  · rename_i c
    have hz : ¬ a.val + 8 * count.val * P.words.val ≤ x.val.length := by scalar_tac
    exact (spec_ok _).2 ((if_neg hz).mpr ⟨rfl, rfl⟩)
  rename_i c
  have hz : a.val + 8 * count.val * P.words.val ≤ x.val.length := by scalar_tac
  rw [add_mul] at h1
  step as ⟨s, es⟩
  step as ⟨i4, e4⟩
  step as ⟨t, et⟩
  · rw [e4, add_mul]; omega
  rw [e4, add_mul] at et
  rw [mul_assoc] at hz ho
  refine spec_bind (index_loop _ (fun k (z : alloc.vec.Vec U64 × Usize) => s.val ≤ k ∧ z.1.val.length = P.data.val.length ∧
    z.2.val = a.val + 8 * (k - s.val) ∧
    wb ((z.1.val.drop s.val).take (k - s.val)) = ((bytes x.val).drop a.val).take (8 * (k - s.val)) ∧
    ∀ j, j < s.val ∨ k ≤ j → z.1.val[j]! = P.data.val[j]!)
    (fun v => v.val.length = P.data.val.length ∧
      wb ((v.val.drop s.val).take (t.val - s.val)) = ((bytes x.val).drop a.val).take (8 * (t.val - s.val)) ∧
      ∀ j, j < s.val ∨ t.val ≤ j → v.val[j]! = P.data.val[j]!) _ _ _ (by omega) (by simp [wb]) ?_ ?_) ?_
  · rintro k it it' ⟨v, place⟩ hk e ⟨h4, h5, h6, h7, h8⟩
    dsimp only at h5 h6 h7 h8
    simp only [adder.Planes.take_loop.body, e, bind_tc_ok]
    step as ⟨u, back, eu, eb⟩
    step as ⟨p1, ep⟩
    step as ⟨w, ew, lw⟩
    step as ⟨u', eu'⟩
    step with from_le8 as ⟨y, ey⟩
    have ey' : le 8 y.val = ((bytes x.val).drop place.val).take 8 := by
      rw [ey, eb, Array.from_slice_val _ _ (by rw [eu']; simp at lw ⊢; omega), eu', ew, ← bytes_drop, ← bytes_take,
        List.slice, ep, Nat.add_sub_cancel_left]
    step with vec_write as ⟨old, back', _, hb⟩
    step as ⟨p2, ep2⟩
    refine ⟨_, rfl, by omega, by simp [hb, h5], by show p2.val = _; omega, ?_, fun j hj => ?_⟩
    · show wb (((back' y).val.drop _).take _) = _
      rw [hb, part_set _ _ h4 (by omega), h7, ey', h6, ← take_add8]; congr 1; omega
    · show (back' y).val[j]! = _
      rw [hb, set_at _ _ _ _ (by omega), if_neg (by omega)]; exact h8 j (by omega)
  · rintro it it' ⟨v, place⟩ e ⟨_, h5, _, h7, h8⟩
    simp only [adder.Planes.take_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h5, h7, h8⟩
  · rintro v ⟨h5, h7, h8⟩
    refine (spec_ok _).2 ((if_pos (by rw [mul_assoc]; exact hz)).mpr ?_)
    rw [et, es, Nat.add_sub_cancel_left] at h7
    exact ⟨by simp [ez], ⟨rfl, h5.trans hl⟩, by rw [mul_assoc, ← h7]; rfl, fun j hj => h8 j (by rw [add_mul] at hj; omega)⟩

theorem planes_draw_spec (P : Planes) (n words : ℕ) (first count : Usize) (s : mldsa.keccak.Stream) {f i} (h : Shaped P n words)
    (hn : first.val + count.val ≤ n) (h64 : n ≤ 64) (hs : Mldsa.Gives s f i) :
    Planes.draw P s first count ⦃ P' s' => Shaped P' n words ∧ Mldsa.Gives s' f (i + 8 * count.val * words) ∧
      planeBytes P' first.val count.val = Mldsa.read f i (8 * count.val * words) ∧
      ∀ j, j < first.val * words → P'.data.val[j]! = P.data.val[j]! ⦄ := by
  obtain ⟨rfl, hl⟩ := h
  have h1 : (first.val + count.val) * P.words.val ≤ n * P.words.val := Nat.mul_le_mul_right _ hn
  have h2 := len_le P.data
  have h3 := usize_big
  rw [add_mul] at h1
  unfold adder.Planes.draw adder.Planes.draw_loop
  step as ⟨a, ea⟩
  step as ⟨i4, e4⟩
  step as ⟨t, et⟩
  · rw [e4, add_mul]; omega
  rw [e4, add_mul] at et
  refine spec_bind (index_loop _ (fun k (z : alloc.vec.Vec U64 × mldsa.keccak.Stream × Std.Array U8 8#usize) =>
    a.val ≤ k ∧ z.1.val.length = P.data.val.length ∧ Mldsa.Gives z.2.1 f (i + 8 * (k - a.val)) ∧
    wb ((z.1.val.drop a.val).take (k - a.val)) = Mldsa.read f i (8 * (k - a.val)) ∧
    ∀ j, j < a.val → z.1.val[j]! = P.data.val[j]!)
    (fun z => z.1.val.length = P.data.val.length ∧ Mldsa.Gives z.2.1 f (i + 8 * (t.val - a.val)) ∧
      wb ((z.1.val.drop a.val).take (t.val - a.val)) = Mldsa.read f i (8 * (t.val - a.val)) ∧
      ∀ j, j < a.val → z.1.val[j]! = P.data.val[j]!) _ _ _ (by omega) (by simpa [wb, Mldsa.read] using hs) ?_ ?_) ?_
  · rintro k it it' ⟨v, st, b⟩ hk e ⟨h4, h5, h6, h7, h8⟩
    dsimp only at h5 h6 h7 h8
    simp only [adder.Planes.draw_loop.body, e, bind_tc_ok]
    step as ⟨u, back, eu, eb⟩
    have lu : u.val.length = 8 := by rw [eu]; simp
    step with Mldsa.squeeze_spec st u h6 as ⟨st', w, lw, ew, gw⟩
    step with from_le8 as ⟨y, ey⟩
    have ey' : le 8 y.val = Mldsa.read f (i + 8 * (k.val - a.val)) 8 := by
      rw [ey, eb, Array.from_slice_val _ _ (by rw [lw, lu]; rfl), ew, lu]
    step with vec_write as ⟨old, back', _, hb⟩
    refine ⟨_, rfl, by omega, by simp [hb, h5], ?_, ?_, fun j hj => ?_⟩
    · show Mldsa.Gives st' _ _
      rwa [lu, show i + 8 * (k.val - a.val) + 8 = i + 8 * (k.val + 1 - a.val) by omega] at gw
    · show wb (((back' y).val.drop _).take _) = _
      rw [hb, part_set _ _ h4 (by omega), h7, ey', ← read_add']; congr 1; omega
    · show (back' y).val[j]! = _
      rw [hb, set_at _ _ _ _ (by omega), if_neg (by omega)]; exact h8 j hj
  · rintro it it' ⟨v, st, b⟩ e ⟨_, h5, h6, h7, h8⟩
    simp only [adder.Planes.draw_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h5, h6, h7, h8⟩
  · rintro ⟨v, st, b⟩ ⟨h5, h6, h7, h8⟩
    rw [et, ea, Nat.add_sub_cancel_left, ← mul_assoc] at h6 h7
    refine spec_bind (array_zeroize_spec _ b) fun _ _ => ?_
    exact (spec_ok _).2 ⟨⟨rfl, h5.trans hl⟩, h6, h7, fun j hj => h8 j (by omega)⟩

theorem blank_after {P Z : Planes} {n words k : ℕ} (h : Shaped P n words) (hz : ∀ j : ℕ, (Z.data.val[j]!).val = 0)
    (e : ∀ j, j < k * words → P.data.val[j]! = Z.data.val[j]!) : Blank P k := fun j hj => by
  rw [e j (h.1 ▸ hj), hz]

theorem draw_first_spec (side : Side) (words : Usize) (s : mldsa.keccak.Stream) (f : ℕ → Fin 256) (i : ℕ)
    (hw : words.val < 2 ^ 20) (hs : Mldsa.Gives s f i) : Draw.first side words s ⦃ d s' =>
    let k := 8 * (dealtCount side + ((shape side).b - 3)) * words.val
    DrawOk side words.val d ∧ Blank d.mask 3 ∧ Blank d.masked 3 ∧ Mldsa.Gives s' f (i + k) ∧
      planeBytes d.carry 1 ((shape side).n - 1) ++ planeBytes d.product 0 4 ++ planeBytes d.mask 3 ((shape side).b - 3) ++
        planeBytes d.masked 3 ((shape side).b - 3) = Mldsa.read f i k ⦄ := by
  have hb := shape_bounds side
  unfold adder.Draw.first
  step with precision_shape as ⟨b, eb⟩
  step with width_shape as ⟨n, en⟩
  step with planes_zero_spec n words (cap (by omega) hw) as ⟨p, s0, z0⟩
  step with planes_zero_spec 4#usize words (cap (by simp) hw) as ⟨p1, s1, z1⟩
  step with planes_zero_spec b words (cap (by omega) hw) as ⟨p2, s2, z2⟩
  step with planes_zero_spec b words (cap (by omega) hw) as ⟨p3, s3, z3⟩
  step as ⟨k, ek⟩
  step with planes_draw_spec p _ _ 1#usize k s s0 (by simp; omega) (by omega) hs as ⟨p4, t1, u1, g1, r1, k1⟩
  step with planes_draw_spec p1 _ _ 0#usize 4#usize t1 s1 (by simp) (by simp) g1 as ⟨p5, t2, u2, g2, r2, k2⟩
  step as ⟨j, ej⟩
  step with planes_draw_spec p2 _ _ 3#usize j t2 s2 (by simp; omega) (by omega) g2 as ⟨p6, t3, u3, g3, r3, k3⟩
  step as ⟨j', ej'⟩
  step with planes_draw_spec p3 _ _ 3#usize j' t3 s3 (by simp; omega) (by omega) g3 as ⟨p7, t4, u4, g4, r4, k4⟩
  have e1 : k.val = (shape side).n - 1 := by omega
  have e2 : j.val = (shape side).b - 3 := by omega
  have e3 : j'.val = (shape side).b - 3 := by omega
  have total : 8 * (dealtCount side + ((shape side).b - 3)) * words.val =
      8 * k.val * words.val + 8 * 4 * words.val + 8 * j.val * words.val + 8 * j'.val * words.val := by
    rw [dealtCount, e1, e2, e3]; ring
  refine ⟨⟨en ▸ u1, u2, eb ▸ u3, eb ▸ u4, blank_after u1 z0 k1⟩, blank_after u3 z2 k3, blank_after u4 z3 k4, ?_, ?_⟩
  · rw [total]; simpa only [add_assoc] using g4
  · rw [total, read_add', read_add', read_add']
    exact congrArg₂ _ (congrArg₂ _ (congrArg₂ _ (e1 ▸ r1) r2) (by simpa only [add_assoc, e2] using r3))
      (by simpa only [add_assoc, e2, e3] using r4)

theorem draw_second_spec (side : Side) (words : Usize) (s : mldsa.keccak.Stream) (f : ℕ → Fin 256) (i : ℕ)
    (hw : words.val < 2 ^ 20) (hs : Mldsa.Gives s f i) : Draw.second side words s ⦃ m s' =>
    let k := 8 * ((shape side).b - 3) * words.val
    Shaped m (shape side).b words.val ∧ Blank m 3 ∧ Mldsa.Gives s' f (i + k) ∧
      planeBytes m 3 ((shape side).b - 3) = Mldsa.read f i k ⦄ := by
  have hb := shape_bounds side
  unfold adder.Draw.second
  step with precision_shape as ⟨b, eb⟩
  step with planes_zero_spec b words (cap (by omega) hw) as ⟨p, s0, z0⟩
  step with steps_shape as ⟨j, ej⟩
  refine spec_mono (planes_draw_spec p _ _ 3#usize j s s0 (by simp; omega) (by omega) hs) ?_
  rintro ⟨m, t⟩ ⟨u, g, r, k⟩
  exact ⟨eb ▸ u, blank_after u z0 k, ej ▸ g, ej ▸ r⟩

theorem dealt_encode_spec (side : Side) (words : ℕ) (d : adder.Dealt) (out : alloc.vec.Vec U8) (h : DealtOk side words d)
    (ho : out.val.length + 8 * dealtCount side * words ≤ Usize.max) :
    adder.Dealt.encode d side out ⦃ r => bytes r.val = bytes out.val ++ dealtBytes side d ⦄ := by
  have hb := shape_bounds side
  obtain ⟨s1, s2, s3, -, -⟩ := h
  have total : 8 * dealtCount side * words =
      8 * ((shape side).n - 1) * words + 8 * 4 * words + 8 * ((shape side).b - 3) * words := by rw [dealtCount]; ring
  unfold adder.Dealt.encode
  step with width_shape as ⟨n, en⟩
  step as ⟨k, ek⟩
  have e1 : k.val = (shape side).n - 1 := by omega
  step with planes_put_spec _ _ _ 1#usize k out s1 (by simp; omega) (by omega) (by rw [e1]; omega) as ⟨o1, h1⟩
  have l1 := congrArg List.length h1
  rw [List.length_append, planeBytes_length s1 (by omega), bytes_length, bytes_length, e1] at l1
  step with planes_put_spec _ _ _ 0#usize 4#usize o1 s2 (by simp) (by simp) (by show _ + 8 * 4 * words ≤ _; omega) as ⟨o2, h2⟩
  have l2 := congrArg List.length h2
  rw [List.length_append, planeBytes_length s2 (by simp), bytes_length, bytes_length] at l2
  step with steps_shape as ⟨j, ej⟩
  refine spec_mono (planes_put_spec _ _ _ 3#usize j o2 s3 (by simp; omega) (by omega) (by rw [ej]; simp at l2; omega)) fun r hr => ?_
  rw [hr, h2, h1, e1, ej, dealtBytes]
  simp only [List.append_assoc]; rfl

theorem dealt_decode_spec (side : Side) (words : Usize) (x : Slice U8) (a : Usize) (hw : words.val < 2 ^ 20)
    (ha : a.val + 8 * dealtCount side * words.val ≤ Usize.max) : adder.Dealt.decode side words x a ⦃ r =>
      let k := 8 * dealtCount side * words.val
      match r with
      | some (d, e) => e.val = a.val + k ∧ a.val + k ≤ x.val.length ∧ DealtOk side words.val d ∧
        dealtBytes side d = ((bytes x.val).drop a.val).take k
      | none => x.val.length < a.val + k ⦄ := by
  have hb := shape_bounds side
  have total : 8 * dealtCount side * words.val = 8 * ((shape side).n - 1) * words.val + 8 * 4 * words.val +
      8 * ((shape side).b - 3) * words.val := by rw [dealtCount]; ring
  unfold adder.Dealt.decode
  step with width_shape as ⟨n, en⟩
  step with planes_zero_spec n words (cap (by omega) hw) as ⟨p, s0, z0⟩
  step with planes_zero_spec 4#usize words (cap (by simp) hw) as ⟨p1, s1, z1⟩
  step with precision_shape as ⟨b, eb⟩
  step with planes_zero_spec b words (cap (by omega) hw) as ⟨p2, s2, z2⟩
  step with width_shape as ⟨n', en'⟩
  step as ⟨k, ek⟩
  have e1 : k.val = (shape side).n - 1 := by omega
  refine spec_bind (planes_take_spec p _ _ 1#usize k x a s0 (by simp; omega) (by omega) (by rw [e1]; omega)) fun ⟨o, p3⟩ h => ?_
  replace h : if _ then _ else _ := h
  rw [e1] at h
  split at h
  swap
  · obtain ⟨rfl, -⟩ := h
    exact try_none rfl ((spec_ok _).2 (by dsimp only; omega))
  obtain ⟨h1, u1, r1, k1⟩ := h
  obtain ⟨a1, rfl, ea1⟩ := Option.map_eq_some_iff.1 h1
  refine try_some ?_
  dsimp only
  refine spec_bind (planes_take_spec p1 _ _ 0#usize 4#usize x a1 s1 (by simp) (by simp) (by simp; omega)) fun ⟨o, p4⟩ h => ?_
  replace h : if a1.val + 8 * 4 * words.val ≤ _ then _ else _ := h
  split at h
  swap
  · obtain ⟨rfl, -⟩ := h
    exact try_none rfl ((spec_ok _).2 (by dsimp only; omega))
  obtain ⟨h2, u2, r2, -⟩ := h
  obtain ⟨a2, rfl, ea2⟩ := Option.map_eq_some_iff.1 h2
  replace ea2 : a2.val = a1.val + 8 * 4 * words.val := ea2
  refine try_some ?_
  dsimp only
  step with steps_shape as ⟨j, ej⟩
  refine spec_bind (planes_take_spec p2 _ _ 3#usize j x a2 s2 (by simp; omega) (by omega) (by rw [ej]; omega)) fun ⟨o, p5⟩ h => ?_
  replace h : if _ then _ else _ := h
  rw [ej] at h
  split at h
  swap
  · obtain ⟨rfl, -⟩ := h
    exact try_none rfl ((spec_ok _).2 (by dsimp only; omega))
  obtain ⟨h3, u3, r3, k3⟩ := h
  obtain ⟨a3, rfl, ea3⟩ := Option.map_eq_some_iff.1 h3
  refine try_some ((spec_ok _).2 ?_)
  dsimp only
  refine ⟨by omega, by omega, ⟨en ▸ u1, u2, eb ▸ u3, blank_after u1 z0 fun j hj => k1 j (.inl hj),
    blank_after u3 z2 fun j hj => k3 j (.inl hj)⟩, ?_⟩
  rw [total, List.take_add, List.take_add, List.drop_drop, List.drop_drop, dealtBytes, ← ea1, ← add_assoc, ← ea1, ← ea2]
  exact congrArg₂ _ (congrArg₂ _ r1 r2) r3

end Refine.Nunatak
