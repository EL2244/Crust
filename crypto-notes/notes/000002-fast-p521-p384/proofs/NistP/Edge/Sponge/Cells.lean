import NistP.Edge.Lists
import NistP.Edge.Sponge.Steps
/-!
# The state of the Rust example in memory

The 25 words and the position of `Shake256` are 208 bytes: the 200 bytes of the machine, then the position as 8
bytes, least significant first.  Here are the names of Memory.lean for the numbers and bytes of Bytes.lean.
-/
namespace NistP.Edge
namespace Sponge

theorem le_eq_unle : ∀ l : Bytes, Sponge.le l = unle l
  | [] => rfl
  | b :: r => by rw [le_cons, le_eq_unle r]; rfl

theorem enc_eq_le (n x : Nat) : enc n x = Edge.le n x := rfl

theorem splice_eq {α : Type} (s u : List α) (o : Nat) : Sponge.splice s o u = Edge.splice s o u := rfl

theorem window_eq {α : Type} (s : List α) (o n : Nat) : window s o n = slice s o n := rfl

theorem words_eq (w : List UInt64) : words w = Hash.Keccak.bytes w := by
  simp only [words, Hash.Keccak.bytes]
  congr 1; funext x
  apply le_inj (by simp)
  rw [← enc_eq_le, le_enc, Sponge.le, List.reverse_reverse, beNat_beBytes_mod]

end Sponge

/-- The bytes of a state of the Rust example. -/
def Sponge.mem (s : Sponge) : Bytes := s.st ++ Edge.le 8 s.pos

theorem Sponge.length_mem {s : Sponge} (h : s.st.length = 200) : s.mem.length = 208 := by simp [Sponge.mem, h]

end NistP.Edge
