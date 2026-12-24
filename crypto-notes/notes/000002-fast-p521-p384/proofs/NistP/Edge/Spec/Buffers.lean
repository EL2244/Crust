import NistP.Edge.Call
import NistP.Protocol.ApiExec
/-! # Strings of any length, and what reading a digest means -/
namespace NistP.Edge

/-- A string that the caller gives: at a pointer, or empty at any integer (the null pointer or a dangling one). -/
def Mem.Buf (m : Mem) (v : Val) (l : Bytes) : Prop := (∃ n, v = .int n) ∧ l = [] ∨ ∃ p, v = .ptr p ∧ m.Holds p l

/-- The call ends with the value `v`, writes `out` at `o` and changes nothing else. -/
def Writes (P : Program) (X : Outside) (f : String) (args : List Val) (m : Mem) (v : Val) (o : Ptr) (out : Bytes) : Prop :=
  ∃ seen, Runs P X f args m v (m.write o (out.map .byte)) seen

/-- For either curve and a digest of any length, which lies apart from the output or begins where it begins. -/
def DigestToE (P : Program) (X : Outside) (f : String) : Prop :=
  ∀ c ∈ [params384, params521], ∀ (m : Mem) (e : Ptr) (d : Val) (digest : Bytes), m.room e c.bytes 1 = true → m.Buf d digest →
    digest.length < 2 ^ 64 → (∀ p, d = .ptr p → p.blk = e.blk ∧ p.off = e.off ∨ p.apart digest.length e c.bytes = true) →
    Writes P X f [.ptr e, .int c.bits, d, .int digest.length] m .unset e (Api.digestToE c digest)

end NistP.Edge
