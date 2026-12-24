import Refine.Yedoma.Statement.Give
import Refine.Yedoma.Proof.Basics
import Refine.Yedoma.Proof.Deal.Planes
import Refine.SeedEngine.Proof.Wire
/-! # Planes of bits, and the sums of their lanes -/
namespace Refine.Yedoma.Proof.Give
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma Refine.Yedoma.Sign
open Refine.SeedEngine (Words64 bit)
open Refine.SeedEngine.Proof (bit_eq ext_bits)

/-- The list holds m planes of w words with the bits f. -/
def Holds (m w : ℕ) (l : List U64) (f : ℕ → ℕ → Bool) : Prop :=
  l.length = m * w ∧ ∀ c < m, ∀ i < 64 * w, bit l (64 * (c * w) + i) = f c i
variable {m w : ℕ} {l : List U64} {f g : ℕ → ℕ → Bool}

theorem plane_le {c m w : ℕ} (h : c < m) : c * w + w ≤ m * w := by
  have := Nat.mul_le_mul_right w (Nat.succ_le_of_lt h); rwa [Nat.succ_mul] at this
theorem Holds.congr (h : Holds m w l f) (e : ∀ c < m, ∀ i < 64 * w, f c i = g c i) : Holds m w l g :=
  ⟨h.1, fun c hc i hi => (h.2 c hc i hi).trans (e c hc i hi)⟩
theorem plane_eq (h : l.length = m * w) (hm : 0 < m) (c i : ℕ) : plane m l c i = bit l (64 * (c * w) + i) := by
  rw [plane, h, Nat.mul_div_cancel_left _ hm]
theorem bit_append (a b : List U64) (i : ℕ) : bit (a ++ b) i = if i < 64 * a.length then bit a i else bit b (i - 64 * a.length) := by
  rw [bit_eq, bit_eq, bit_eq]
  split
  · rw [List.getElem!_append_left _ _ _ (by omega)]
  · rw [List.getElem!_append_right _ _ _ (by omega), show (i - 64 * a.length) / 64 = i / 64 - a.length by omega,
      show (i - 64 * a.length) % 64 = i % 64 by omega]
theorem holds_planes (m n : ℕ) (f : ℕ → ℕ → Bool) : Holds m (upTo n 64) (planes m n f) f := by
  induction m with
  | zero => simp [Holds, planes]
  | succ m ih =>
    have e : planes (m + 1) n f = planes m n f ++ packed (upTo n 64) (f m) := by simp [planes, List.range_succ]
    refine ⟨by rw [e, List.length_append, ih.1, Deal.packed_length, Nat.succ_mul], fun c hc i hi => ?_⟩
    rw [e, bit_append, ih.1]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hc with h | rfl
    · have := plane_le (w := upTo n 64) h
      rw [if_pos (by omega), ih.2 c h i hi]
    · rw [if_neg (by omega), Nat.add_sub_cancel_left, Deal.bit_packed]; simp [hi]
theorem Holds.unique {l' : List U64} (h : Holds m w l f) (h' : Holds m w l' f) : l = l' := by
  refine ext_bits (h.1.trans h'.1.symm) fun j hj => ?_
  rw [h.1] at hj
  have hw : 0 < w := Nat.pos_of_ne_zero fun z => by simp [z] at hj
  have hc : j / (64 * w) < m := (Nat.div_lt_iff_lt_mul (by omega)).2 (by nlinarith)
  have e : j = 64 * (j / (64 * w) * w) + j % (64 * w) := by
    have := Nat.div_add_mod j (64 * w); nlinarith
  rw [e, h.2 _ hc _ (Nat.mod_lt _ (by omega)), h'.2 _ hc _ (Nat.mod_lt _ (by omega))]
theorem Holds.eq {n : ℕ} (h : Holds m (upTo n 64) l f) : l = planes m n f := h.unique (holds_planes m n f)
theorem bit_zeros (k i : ℕ) : bit (List.replicate k 0#u64) i = false := by
  rw [bit_eq]
  by_cases h : i / 64 < k <;> simp [h]
theorem bit_set (l : List U64) {p : ℕ} (hp : p < l.length) (x : U64) (j : ℕ) :
    bit (l.set p x) j = if j / 64 = p then x.val.testBit (j % 64) else bit l j := by
  rw [bit_eq, bit_eq]
  split
  · next h => subst h; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_self hp]
  · next h => simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h)]
theorem bit_setSlice {l r : List U64} {a : ℕ} (h : a + r.length ≤ l.length) (i : ℕ) :
    bit (l.setSlice! a r) i = if 64 * a ≤ i ∧ i < 64 * (a + r.length) then bit r (i - 64 * a) else bit l i := by
  rw [bit_eq, bit_eq, bit_eq]
  split
  · rw [List.getElem!_setSlice!_middle _ _ _ _ (by omega), show (i - 64 * a) % 64 = i % 64 by omega,
      show (i - 64 * a) / 64 = i / 64 - a by omega]
  · rw [List.getElem!_setSlice!_same _ _ _ _ (by omega)]
theorem bit_slice {l : List U64} {a b i : ℕ} (hb : b ≤ l.length) (hi : i < 64 * (b - a)) : bit (l.slice a b) i = bit l (64 * a + i) := by
  rw [bit_eq, bit_eq, List.getElem!_slice _ _ _ _ (by omega), Nat.mul_add_div (by norm_num), Nat.mul_add_mod]
theorem bit_drop (l : List U64) (k j : ℕ) : bit (l.drop k) j = bit l (64 * k + j) := by
  rw [bit_eq, bit_eq, Nat.mul_add_div (by norm_num), Nat.mul_add_mod]
  simp [List.getElem!_eq_getElem?_getD]
theorem summed_append (m : ℕ) (l : List U64) (c : ℕ) (a b : List ℕ) : summed m l c (a ++ b) = (summed m l c a ^^ summed m l c b) := by
  induction a with
  | nil => simp [summed]
  | cons x a ih => simp only [summed, List.cons_append, List.foldr_cons] at ih ⊢; rw [ih, Bool.xor_assoc]
/-- One bit, moved from place s to place t. -/
theorem moved_bit {x a b z : U64} {s t : ℕ} (ha : a.val = x.val >>> s) (hb : b.val = (a &&& 1#u64).val) (hz : z.val = b.val <<< t % U64.size)
    (ht : t < 64) {k : ℕ} (hk : k < 64) : z.val.testBit k = (decide (k = t) && x.val.testBit s) := by
  have e : b.val = (x.val.testBit s).toNat := by
    rw [hb, UScalar.val_and, ha]; simp [Nat.and_one_is_mod, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
    rcases Nat.mod_two_eq_zero_or_one (x.val / 2 ^ s) with h | h <;> simp [h]
  rw [hz, show U64.size = 2 ^ 64 by simp [U64.size, U64.numBits], Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, e]
  cases x.val.testBit s
  · simp
  · by_cases c : k = t
    · simp [c, ht]
    · by_cases d : t ≤ k
      · obtain ⟨j, rfl⟩ : ∃ j, k = t + j + 1 := ⟨k - t - 1, by omega⟩
        simp [Nat.add_assoc, Nat.testBit_succ]
      · simp [c, d]

theorem add_lane_spec (m : Usize) (target source : Slice U64) (to' from' : Usize) {a b : ℕ} (hm : 0 < m.val)
    (ht : Holds m.val a target.val f) (hs : source.val.length = m.val * b) (h1 : to'.val < 64 * a) (h2 : from'.val < 64 * b) :
    give.add_lane m target to' source from' ⦃ r =>
      Holds m.val a r.val fun c i => (f c i ^^ (decide (i = to'.val) && plane m.val source.val c from'.val)) ⦄ := by
  unfold give.add_lane give.add_lane_loop
  have := target.property
  have := source.property
  step as ⟨a', ha⟩
  step as ⟨b', hb⟩
  have ea : a'.val = a := by rw [ha]; simp [ht.1, hm]
  have eb : b'.val = b := by rw [hb]; simp [hs, hm]
  refine index_loop _ (fun k (x : Slice U64) => Holds m.val a x.val fun c i =>
    if c < k then (f c i ^^ (decide (i = to'.val) && plane m.val source.val c from'.val)) else f c i) _ _ _ _ (by simp)
    (ht.congr (by simp)) ?_ ?_
  · rintro c it it' x hc e ⟨hl, hx⟩
    have p1 := plane_le (w := a) hc
    have p2 := plane_le (w := b) hc
    have := ht.1
    simp only [give.add_lane_loop.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step as ⟨i5, hi5⟩
    step as ⟨i6, hi6⟩
    step as ⟨i7, hi7⟩
    step as ⟨i8, hi8⟩
    step as ⟨i9, hi9⟩
    step as ⟨i10, hi10⟩
    step as ⟨i11, hi11⟩
    step as ⟨i12, hi12⟩
    step as ⟨i13, hi13⟩
    step as ⟨s, hs'⟩
    rw [ea] at hi9; rw [eb] at hi
    have src : i3.val.testBit i4.val = plane m.val source.val c.val from'.val := by
      rw [plane_eq hs hm, bit_eq, hi3, hi4, Nat.mul_add_div (by norm_num), Nat.mul_add_mod, getElem!_pos _ _ (by omega)]
      congr 3; omega
    refine ⟨_, rfl, by simp [hs', hl], fun d hd k hk => ?_⟩
    have old := hx d hd k hk
    rw [hs', Slice.set_val_eq, bit_set _ (by omega), Nat.mul_add_div (by norm_num), Nat.mul_add_mod]
    dsimp only at old ⊢
    rcases lt_trichotomy d c.val with h | rfl | h
    · have := plane_le (w := a) h
      rw [if_neg (by omega), old, if_pos h, if_pos (by omega)]
    · rw [if_neg (by omega)] at old
      rw [if_pos (Nat.lt_succ_self _), ← old]
      split
      · next h =>
        rw [hi13, UScalar.val_xor, Nat.testBit_xor, moved_bit hi5 hi6 hi8 (by omega) (Nat.mod_lt _ (by norm_num)), src, bit_eq,
          Nat.mul_add_div (by norm_num), Nat.mul_add_mod, h, getElem!_pos _ _ (by omega), ← hi12]
        congr 3; simp only [eq_iff_iff]; omega
      · have : k ≠ to'.val := by rintro rfl; omega
        simp [this]
    · have := plane_le (w := a) h
      rw [if_neg (by omega), old, if_neg (by omega), if_neg (by omega)]
  · rintro it it' x e h
    simp only [give.add_lane_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h.congr fun c hc i _ => if_pos hc⟩

theorem add_set_spec (m : Usize) (target source : Slice U64) (to' count n j : Usize) (set : U64) {a b : ℕ} (hm : 0 < m.val)
    (ht : Holds m.val a target.val f) (hs : source.val.length = m.val * b) (h1 : to'.val < 64 * a) (hc : count.val ≤ 64)
    (hn : n.val ≤ 26) (hj : j.val < n.val) (h2 : n.val * count.val ≤ 64 * b) :
    give.add_set m target to' source (set, count) n j ⦃ r => Holds m.val a r.val fun c i => (f c i ^^ (decide (i = to'.val) &&
      summed m.val source.val c (entries n.val j.val ((List.range count.val).filter set.val.testBit)))) ⦄ := by
  unfold give.add_set give.add_set_loop
  refine index_loop _ (fun k (x : Slice U64) => Holds m.val a x.val fun c i => (f c i ^^ (decide (i = to'.val) &&
    summed m.val source.val c (entries n.val j.val ((List.range k).filter set.val.testBit))))) _ _ _ _ (by simp)
    (ht.congr (by simp [entries, summed])) ?_ ?_
  · rintro l it it' x hl e hx
    have := plane_le (w := n.val) hl
    have big := usize_big
    simp only [give.add_set_loop.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    have on : i1 = 1#u64 ↔ set.val.testBit l.val = true := by
      rw [show i1 = 1#u64 ↔ i1.val = 1 from ⟨fun h => h ▸ rfl, fun h => UScalar.eq_of_val_eq h⟩, hi1, UScalar.val_and, hi]
      simp [Nat.and_one_is_mod, Nat.testBit, Nat.one_and_eq_mod_two]
    split
    · next h =>
      have : n.val * l.val ≤ 26 * 64 := Nat.mul_le_mul hn (by omega)
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      have : i3.val < 64 * b := by rw [hi3, hi2]; nlinarith
      step with add_lane_spec (ht := hx) (hs := hs) as ⟨y, hy⟩
      refine ⟨_, rfl, hy.congr fun c _ k _ => ?_⟩
      rw [List.range_succ, List.filter_append, entries, entries, List.map_append, summed_append, hi3, hi2]
      simp only [List.filter_cons, on.1 h, if_true, List.filter_nil, List.map_cons, List.map_nil]
      cases decide (k = to'.val) <;> simp [summed]
    · next h =>
      have off : set.val.testBit l.val = false := by simpa using mt on.2 h
      refine (spec_ok _).2 ⟨_, rfl, hx.congr fun c _ k _ => ?_⟩
      simp [List.range_succ, List.filter_append, off]
  · rintro it it' x e h
    simp only [give.add_set_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

end Refine.Yedoma.Proof.Give
