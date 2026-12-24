import Rust.Proof.Math.Defs

/-! Words and windows of sequences that are cut and joined. -/

namespace FrodoAsm.Verus.Kem

variable [Unspecified]

theorem word_take (s : Seq u8) {k i : Int} (h0 : 0 ≤ i) (h1 : 2 * i + 2 ≤ k) (h : k ≤ Seq.len s) :
    word (Seq.take s k) i = word s i := by
  grind [word]

theorem word_sub (s : Seq u8) {a b i j : Int} (h0 : 0 ≤ i) (ha : 0 ≤ a) (h1 : a + 2 * i + 2 ≤ b) (h : b ≤ Seq.len s)
    (hj : 2 * j = a + 2 * i) : word (Seq.subrange s a b) i = word s j := by
  grind [word]

theorem word_add_left (s t : Seq u8) {i : Int} (h0 : 0 ≤ i) (h : 2 * i + 2 ≤ Seq.len s) :
    word (Seq.add s t) i = word s i := by
  grind [word]

theorem word_add_right (s t : Seq u8) {i j : Int} (h0 : 0 ≤ j) (h : 2 * j + 2 ≤ Seq.len t)
    (hj : 2 * i = Seq.len s + 2 * j) : word (Seq.add s t) i = word t j := by
  grind [word]

theorem front_splice (s t u : Seq u8) {o a : Int} (h0 : 0 ≤ o) (ha : 0 ≤ a) (h : o + a ≤ Seq.len s) :
    Seq.subrange (Seq.skip (Seq.add (Seq.add (Seq.take s (o + a)) t) u) o) 0 a = Seq.subrange (Seq.skip s o) 0 a := by
  apply Seq.ext <;> grind

theorem inner_splice (s t u : Seq u8) {o a : Int} (h0 : 0 ≤ o) (ha : 0 ≤ a) (h : o + a ≤ Seq.len s) :
    Seq.subrange (Seq.skip (Seq.add (Seq.add (Seq.take s (o + a)) t) u) o) a (a + Seq.len t) = t := by
  apply Seq.ext <;> grind

theorem len_skip_splice (s t u : Seq u8) {o a : Int} (h0 : 0 ≤ o) (ha : 0 ≤ a) (h : o + a ≤ Seq.len s) :
    a + Seq.len t ≤ Seq.len (Seq.skip (Seq.add (Seq.add (Seq.take s (o + a)) t) u) o) := by
  grind

theorem len_skip (s : Seq u8) {o : Int} (h0 : 0 ≤ o) (h : o ≤ Seq.len s) :
    (Seq.len (Seq.skip s o) : Int) = Seq.len s - o := by
  grind

end FrodoAsm.Verus.Kem
