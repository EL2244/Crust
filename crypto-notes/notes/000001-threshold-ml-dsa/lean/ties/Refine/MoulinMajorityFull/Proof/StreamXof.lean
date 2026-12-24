import Refine.MoulinMajorityFull.Proof.Game.Field
import Rust.Std.Bytes
import MoulinMajority.Proof.ByteEncode
/-! # The output of a sponge as a sequence of bytes

A Rust stream is read as the endless sequence of bytes that it gives from its place on. The game's stream has 2^25
bytes, and Xof.Reads compares the two as far as these go. -/
open MoulinMajority
open Rust
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Finset
open Common (Bytes)
open Moulin.Engine (nth)

/-- The bytes that a sponge or a stream gives from now on. -/
abbrev Xof := ℕ → Fin 256
/-- The bytes of s after the first n. -/
def Xof.past (s : Xof) (n : ℕ) : Xof := fun i => s (n + i)
/-- The first n bytes of s, as a list. -/
def Xof.first (s : Xof) (n : ℕ) : Bytes := (List.range n).map s
/-- The bytes that a stream gives: what it holds from the place at on, and then the bytes of its sponge. -/
def ahead (held : List U8) («at» : ℕ) (sponge : Xof) : Xof :=
  fun i => if h : «at» + i < held.length then byte held[«at» + i] else sponge («at» + i - held.length)
/-- The 2^25 bytes of the game's stream g, and from that place on the bytes of more. -/
def Xof.join (g : MoulinMajority.Stream) (more : Xof) : Xof := fun i => if h : i < 2 ^ 25 then g ⟨i, h⟩ else more i
/-- The sequence t gives the bytes of the game's stream g from the place start on, as far as g goes. -/
def Xof.Reads (t : Xof) (g : MoulinMajority.Stream) (start : ℕ) : Prop := ∀ i, start + i < 2 ^ 25 → t i = nth g (start + i)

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
theorem Xof.Reads.past {t : Xof} {g start} (h : t.Reads g start) (n : ℕ) : (t.past n).Reads g (start + n) := fun i hi => by
  rw [Xof.past, h _ (by omega), Nat.add_assoc]
theorem Xof.Reads.first {t : Xof} {g start} (h : t.Reads g start) {n : ℕ} (hn : start + n ≤ 2 ^ 25) :
    t.first n = g.read start n := List.map_congr_left fun i hi => h i (by have := List.mem_range.1 hi; omega)

@[simp] theorem first_length (t : Xof) (n : ℕ) : (Xof.first t n).length = n := by simp [Xof.first]
@[simp] theorem first_zero (t : Xof) : Xof.first t 0 = [] := rfl
theorem first_add (t : Xof) (a b : ℕ) : Xof.first t (a + b) = Xof.first t a ++ Xof.first (t.past a) b := by
  simp only [Xof.first, Xof.past, List.range_add, List.map_append, List.map_map]; rfl
theorem first_succ (t : Xof) (n : ℕ) : Xof.first t (n + 1) = t 0 :: Xof.first (t.past 1) n := by
  rw [Nat.add_comm, first_add]; rfl
theorem first_congr {t u : Xof} {n : ℕ} (h : ∀ i < n, t i = u i) : Xof.first t n = Xof.first u n :=
  List.map_congr_left fun i hi => h i (List.mem_range.1 hi)
theorem length_of_first {l : List U8} {t : Xof} {n : ℕ} (h : bytes l = Xof.first t n) : l.length = n := by
  rw [← bytes_length, h, first_length]
theorem fix_first (t : Xof) (n : ℕ) : fix n (Xof.first t n) = fun i : Fin n => t i := by
  funext i; simp [fix, Xof.first, List.getD_eq_getElem?_getD]
theorem vb_slice (l : List U8) (a b : ℕ) : bytes (l.slice a b) = (bytes l).slice a b := by
  simp only [List.slice, bytes_take, bytes_drop]
theorem first_ahead (held : List U8) (sponge : Xof) {a n : ℕ} (h : a + n ≤ held.length) :
    bytes (held.slice a (a + n)) = Xof.first (ahead held a sponge) n := by
  apply List.ext_getElem (by simp [List.slice]; omega)
  intro i h1 h2
  have : i < n := by simpa using h2
  simp [bytes, List.slice, Xof.first, ahead, show a + i < held.length by omega]
theorem ahead_block (sponge : Xof) {held : List U8} {n : ℕ} (h : bytes held = Xof.first sponge n) :
    ahead held 0 (sponge.past n) = sponge := by
  have hl : held.length = n := by simpa using congrArg List.length h
  funext i
  simp only [ahead, Nat.zero_add]
  split
  · have := congrArg (·[i]?) h
    simpa [bytes, Xof.first, List.getElem?_eq_getElem, *, show i < n by omega] using this
  · rw [Xof.past]; congr 1; omega

/-- The number that the first n bytes spell, least significant first. -/
def lead (t : Xof) (n : ℕ) : ℕ := ∑ i ∈ range n, (t i).val * 256 ^ i
theorem lead_succ (t : Xof) (n : ℕ) : lead t (n + 1) = (t 0).val + 256 * lead (t.past 1) n := by
  rw [lead, sum_range_succ', lead, mul_sum, Nat.add_comm]
  congr 1
  · simp
  · exact sum_congr rfl fun i _ => by rw [Xof.past, Nat.add_comm 1 i]; ring
theorem lead_lt : ∀ (n : ℕ) (t : Xof), lead t n < 256 ^ n
  | 0, _ => by simp [lead]
  | n + 1, t => by have := lead_lt n (t.past 1); have := (t 0).isLt; rw [lead_succ, pow_succ]; omega
theorem lead_add (t : Xof) (a b : ℕ) : lead t (a + b) = lead t a + 256 ^ a * lead (t.past a) b := by
  rw [lead, sum_range_add, lead, lead, mul_sum]
  exact congrArg _ (sum_congr rfl fun i _ => by rw [Xof.past]; ring)
theorem lead_mod (t : Xof) {a n : ℕ} (h : a ≤ n) : lead t n % 256 ^ a = lead t a := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [lead_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (lead_lt ..)]
theorem lead_congr {t u : Xof} {n : ℕ} (h : ∀ i < n, t i = u i) : lead t n = lead u n :=
  sum_congr rfl fun i hi => by rw [h i (mem_range.1 hi)]
theorem integer_first : ∀ (n : ℕ) (t : Xof), integer (t.first n) = lead t n
  | 0, _ => rfl
  | n + 1, t => by rw [first_succ, lead_succ, ← integer_first n]; rfl
theorem toLE (n : ℕ) (x : BitVec (8 * n)) : bytes (x.toLEBytes.map (@UScalar.mk .U8)) = MoulinMajority.le n x.toNat := by
  induction n with
  | zero => unfold BitVec.toLEBytes; simp [MoulinMajority.le]
  | succ n ih =>
    unfold BitVec.toLEBytes
    rw [if_pos (by omega), List.map_cons, bytes_cons, Byte.le_succ]
    have hx := x.isLt
    refine List.cons_eq_cons.2 ⟨Fin.ext (by simp [byte, UScalar.val]), ?_⟩
    have := ih ((x >>> 8).setWidth (8 * n))
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt
      (by rw [Nat.div_lt_iff_lt_mul (by norm_num), ← pow_add]; exact hx)] at this
    exact this
theorem u16_to_le (x : U16) : bytes (core.num.U16.to_le_bytes x).val = MoulinMajority.le 2 x.val := by
  simpa [core.num.U16.to_le_bytes] using toLE 2 x.bv
theorem u64_to_le (x : U64) : bytes (core.num.U64.to_le_bytes x).val = MoulinMajority.le 8 x.val := by
  simpa [core.num.U64.to_le_bytes] using toLE 8 x.bv
end Refine.MoulinMajorityFull
