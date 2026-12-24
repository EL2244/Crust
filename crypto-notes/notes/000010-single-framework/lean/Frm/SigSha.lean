import Base.Prog
import Standards.Fips180
/-! Byte strings written as numbers, and SHA-256 and SHA-512 on them, for the test vectors. -/
namespace Frm.Vec
open Skel Skel.Dist Standards

/-- A string of len bytes, read as a number with the first byte on top: the hexadecimal string as it is printed. -/
structure Bytes where
  (len val : Nat)
instance : Append Bytes := ⟨fun a b => ⟨a.len + b.len, a.val * 256 ^ b.len + b.val % 256 ^ b.len⟩⟩
def join (l : List Bytes) : Bytes := l.foldl (· ++ ·) ⟨0, 0⟩
/-- The number in the n bytes from position i. -/
def Bytes.get (a : Bytes) (i n : Nat) : Nat := a.val / 256 ^ (a.len - i - n) % 256 ^ n
def vec (n x : Nat) : Vector Byte n := bytesBE (.ofNat _ x)
def Bytes.list (a : Bytes) : Standards.Bytes := (vec a.len a.val).toList

/-- The digest as a number, and 0 for a message that is too long. -/
def digest (H : Hash) (x : Bytes) : Nat := if h : x.list.length < H.max then natOfBytesBE (H x.list h).toList else 0
def sha256 : Bytes → Nat := digest Fips180.SHA256.bytes
def sha512 : Bytes → Nat := digest Fips180.SHA512.bytes

/-- The oracle that answers H x, and the program whose output against it is b. -/
def fn {HX HY : Type} (H : HX → HY) : Sys HX HY := ⟨Unit, .pure (), fun _ x => .pure (H x, ())⟩
def Gives {HX HY α : Type} (H : HX → HY) (T : Prog HX HY α) (b : α) : Prop := Eqv (T.out (fn H)) (.pure b)
variable {HX HY α : Type} {H : HX → HY}
theorem gives_ret {a b : α} : Gives H (.ret a) b ↔ a = b := by
  simp only [Gives, Eqv, Prog.out, fn, Prog.run, E_map, E_bind, E_pure]
  refine ⟨fun h => Classical.byContradiction fun c => ?_, fun e _ => by rw [e]⟩
  have := h fun x => open Classical in if x = b then 1 else 0
  simp [c] at this
theorem gives_ask {x : HX} {k : HY → Prog HX HY α} {b : α} : Gives H (.ask x k) b ↔ Gives H (k (H x)) b := by
  simp only [Gives, Eqv, Prog.out, fn, Prog.run, E_map, E_bind, E_pure]
theorem gives_test {p : Prop} {i : Decidable p} {b : Bool} : Gives H (.ret (@decide p i)) b ↔ (p ↔ b = true) := by
  rw [gives_ret]; cases b <;> simp

end Frm.Vec
