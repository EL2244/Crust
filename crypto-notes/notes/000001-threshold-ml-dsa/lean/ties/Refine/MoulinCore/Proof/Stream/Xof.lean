import Refine.MoulinCore.Statement.Readings.Streams
import Rust.Std.DefaultsSpec
import Rust.Std.SpecFuns
import MoulinMajority.Proof.ByteEncode
open MoulinMajority
namespace Refine.Moulin
open Rust moulin_core
open Aeneas Aeneas.Std Finset
open Common (Bytes)
open Moulin.Engine (nth)

def _root_.moulin_core.Xof.join (g : MoulinMajority.Stream) (more : Xof) : Xof := fun i => if h : i < 2 ^ 25 then g ⟨i, h⟩ else more i
def _root_.moulin_core.Xof.Reads (t : Xof) (g : MoulinMajority.Stream) (start : ℕ) : Prop := ∀ i, start + i < 2 ^ 25 → t i = nth g (start + i)

@[simp] theorem past_zero (s : Xof) : s.past 0 = s := by funext i; simp [Xof.past]
@[simp] theorem past_past (s : Xof) (a b : ℕ) : (s.past a).past b = s.past (a + b) := by
  funext i; simp [Xof.past, Nat.add_assoc]
theorem ahead_end (held : List U8) (sponge : Xof) : ahead held held.length sponge = sponge := by
  funext i; simp [ahead]
theorem ahead_past (held : List U8) (a n : ℕ) (sponge : Xof) : (ahead held a sponge).past n = ahead held (a + n) sponge := by
  funext i; simp [ahead, Xof.past, Nat.add_assoc]
theorem reads_join (g : MoulinMajority.Stream) (more : Xof) : (Xof.join g more).Reads g 0 := fun i h => by
  rw [Nat.zero_add] at h ⊢; rw [Xof.join, nth, dif_pos h, dif_pos h]
theorem reads_nth (g : MoulinMajority.Stream) : Xof.Reads (nth g) g 0 := fun i _ => by rw [Nat.zero_add]
theorem _root_.moulin_core.Xof.Reads.past {t : Xof} {g start} (h : t.Reads g start) (n : ℕ) : (t.past n).Reads g (start + n) := fun i hi => by
  rw [Xof.past, h _ (by omega), Nat.add_assoc]
theorem _root_.moulin_core.Xof.Reads.first {t : Xof} {g start} (h : t.Reads g start) {n : ℕ} (hn : start + n ≤ 2 ^ 25) :
    t.first n = g.read start n := List.map_congr_left fun i hi => h i (by have := List.mem_range.1 hi; omega)

@[simp] theorem first_length (t : Xof) (n : ℕ) : (Xof.first t n).length = n := by simp [Xof.first]
@[simp] theorem first_zero (t : Xof) : Xof.first t 0 = [] := rfl
theorem first_add (t : Xof) (a b : ℕ) : Xof.first t (a + b) = Xof.first t a ++ Xof.first (t.past a) b := by
  simp only [Xof.first, Xof.past, List.range_add, List.map_append, List.map_map]; rfl
theorem first_succ (t : Xof) (n : ℕ) : Xof.first t (n + 1) = t 0 :: Xof.first (t.past 1) n := by
  rw [Nat.add_comm, first_add]; rfl
theorem first_congr {t u : Xof} {n : ℕ} (h : ∀ i < n, t i = u i) : Xof.first t n = Xof.first u n :=
  List.map_congr_left fun i hi => h i (List.mem_range.1 hi)
theorem length_of_first {l : List U8} {t : Xof} {n : ℕ} (h : Rust.bytes l = Xof.first t n) : l.length = n := by
  rw [← Rust.bytes_length, h, first_length]
theorem fix_first (t : Xof) (n : ℕ) : fix n (Xof.first t n) = fun i : Fin n => t i := by
  funext i; simp [fix, Xof.first, List.getD_eq_getElem?_getD]
theorem fixed_of_first {l : List U8} {t : Xof} {n : ℕ} (h : Rust.bytes l = Xof.first t n) : fixed n l = fun i : Fin n => t i := by
  rw [fixed, h, fix_first]
theorem first_slice (t : Xof) {a b n : ℕ} (h : a + b ≤ n) :
    (Xof.first t n).slice a (a + b) = Xof.first (t.past a) b := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [List.slice, Nat.add_assoc, first_add, List.drop_left' (first_length ..), first_add, Nat.add_sub_cancel_left,
    List.take_left' (first_length ..)]
theorem vb_slice (l : List U8) (a b : ℕ) : Rust.bytes (l.slice a b) = (Rust.bytes l).slice a b := by
  simp only [List.slice, Rust.bytes_take, Rust.bytes_drop]
theorem first_ahead (held : List U8) (sponge : Xof) {a n : ℕ} (h : a + n ≤ held.length) :
    Rust.bytes (held.slice a (a + n)) = Xof.first (ahead held a sponge) n := by
  apply List.ext_getElem (by simp [List.slice]; omega)
  intro i h1 h2
  have : i < n := by simpa using h2
  simp [Rust.bytes, List.slice, Xof.first, ahead, show a + i < held.length by omega]
theorem ahead_block (sponge : Xof) {held : List U8} {n : ℕ} (h : Rust.bytes held = Xof.first sponge n) :
    ahead held 0 (sponge.past n) = sponge := by
  have hl : held.length = n := by simpa using congrArg List.length h
  funext i
  simp only [ahead, Nat.zero_add]
  split
  · have := congrArg (·[i]?) h
    simpa [Rust.bytes, Xof.first, List.getElem?_eq_getElem, *, show i < n by omega] using this
  · rw [Xof.past]; congr 1; omega

theorem lead_succ (t : Xof) (n : ℕ) : Xof.lead t (n + 1) = (t 0).val + 256 * Xof.lead (t.past 1) n := by
  rw [Xof.lead, sum_range_succ', Xof.lead, mul_sum, Nat.add_comm]
  congr 1
  · simp
  · exact sum_congr rfl fun i _ => by rw [Xof.past, Nat.add_comm 1 i]; ring
theorem lead_lt : ∀ (n : ℕ) (t : Xof), Xof.lead t n < 256 ^ n
  | 0, _ => by simp [Xof.lead]
  | n + 1, t => by have := lead_lt n (t.past 1); have := (t 0).isLt; rw [lead_succ, pow_succ]; omega
theorem lead_add (t : Xof) (a b : ℕ) : Xof.lead t (a + b) = Xof.lead t a + 256 ^ a * Xof.lead (t.past a) b := by
  rw [Xof.lead, sum_range_add, Xof.lead, Xof.lead, mul_sum]
  exact congrArg _ (sum_congr rfl fun i _ => by rw [Xof.past]; ring)
theorem lead_mod (t : Xof) {a n : ℕ} (h : a ≤ n) : Xof.lead t n % 256 ^ a = Xof.lead t a := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [lead_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (lead_lt ..)]
theorem lead_congr {t u : Xof} {n : ℕ} (h : ∀ i < n, t i = u i) : Xof.lead t n = Xof.lead u n :=
  sum_congr rfl fun i hi => by rw [h i (mem_range.1 hi)]
theorem fromLE : ∀ (n : ℕ) (t : Xof) (l : List U8), Rust.bytes l = Xof.first t n →
    (BitVec.fromLEBytes (l.map U8.bv)).toNat = Xof.lead t n
  | 0, _, [], _ => rfl
  | _ + 1, _, [], h => absurd (congrArg List.length h) (by simp)
  | n + 1, t, b :: l, h => by
    rw [first_succ, Rust.bytes_cons, List.cons.injEq] at h
    have hl : l.length = n := by simpa using congrArg List.length h.2
    have hF := lead_lt n (t.past 1)
    rw [show 256 = 2 ^ 8 by norm_num, ← pow_mul] at hF
    have hb : b.bv.toNat < 2 ^ 8 := b.bv.isLt
    rw [List.map_cons, BitVec.fromLEBytes, BitVec.toNat_or, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft,
      BitVec.toNat_setWidth, fromLE n _ l h.2, lead_succ, ← h.1]
    simp only [List.length_cons, List.length_map, hl]
    have p : 2 ^ (8 * (n + 1)) = 2 ^ (8 * n) * 2 ^ 8 := by rw [← pow_add]; rfl
    have q : 0 < 2 ^ (8 * n) := by positivity
    rw [Nat.mod_eq_of_lt (by rw [p]; nlinarith), Nat.mod_eq_of_lt (a := Xof.lead _ _) (by rw [p]; nlinarith),
      Nat.mod_eq_of_lt (by rw [p, Nat.shiftLeft_eq]; nlinarith), Nat.or_comm, Nat.shiftLeft_eq, Nat.mul_comm,
      ← Nat.two_pow_add_eq_or_of_lt hb, Nat.add_comm]
    rfl
theorem u64_from_le (a : Array U8 8#usize) {t : Xof} (h : Rust.bytes a.val = Xof.first t 8) :
    (core.num.U64.from_le_bytes a).val = Xof.lead t 8 := fromLE 8 t _ h
theorem u128_from_le (a : Array U8 16#usize) {t : Xof} (h : Rust.bytes a.val = Xof.first t 16) :
    (core.num.U128.from_le_bytes a).val = Xof.lead t 16 := fromLE 16 t _ h
theorem integer_first : ∀ (n : ℕ) (t : Xof), integer (t.first n) = Xof.lead t n
  | 0, _ => rfl
  | n + 1, t => by rw [first_succ, lead_succ, ← integer_first n]; rfl
theorem toLE (n : ℕ) (x : BitVec (8 * n)) : Rust.bytes (x.toLEBytes.map (@UScalar.mk .U8)) = MoulinMajority.le n x.toNat := by
  induction n with
  | zero => unfold BitVec.toLEBytes; simp [MoulinMajority.le]
  | succ n ih =>
    unfold BitVec.toLEBytes
    rw [if_pos (by omega), List.map_cons, Rust.bytes_cons, Byte.le_succ]
    have hx := x.isLt
    refine List.cons_eq_cons.2 ⟨Fin.ext (by simp [byte, UScalar.val]), ?_⟩
    have := ih ((x >>> 8).setWidth (8 * n))
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt
      (by rw [Nat.div_lt_iff_lt_mul (by norm_num), ← pow_add]; exact hx)] at this
    exact this
theorem u16_to_le (x : U16) : Rust.bytes (core.num.U16.to_le_bytes x).val = MoulinMajority.le 2 x.val := by
  simpa [core.num.U16.to_le_bytes] using toLE 2 x.bv
theorem u64_to_le (x : U64) : Rust.bytes (core.num.U64.to_le_bytes x).val = MoulinMajority.le 8 x.val := by
  simpa [core.num.U64.to_le_bytes] using toLE 8 x.bv
end Refine.Moulin
