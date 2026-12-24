import Sylvanite.Proof.Math.Fips202.Kernel
import Sylvanite.Proof.Math.Fips202.Vectors
/-! What the test vectors of Nist*.lean state, and how the kernel checks them. -/
namespace Sylvanite.Fips202.Nist

/-- A message, in pieces of 136 bytes and a rest of `len` bytes, and an output of `n` bytes. -/
structure Vec where
  pieces : List Nat
  (len rest n out : Nat)

def Vec.msg (v : Vec) : List (BitVec 8) := v.pieces.flatMap (hex 136) ++ hex v.len v.rest

/-- SHAKE256 gives this output. -/
def Vec.Holds (v : Vec) : Prop := shake256 v.msg v.n = hex v.n v.out

def squeezeF (rate : Nat) : Nat → List (BitVec 64) → List (BitVec 8)
  | 0, _ => []
  | n + 1, s => (bytesOfState s).take rate ++ squeezeF rate n (Kernel.keccak s)

theorem squeeze_eq (rate n s) : squeeze rate n s = squeezeF rate n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [squeeze, squeezeF, ih, Kernel.keccak_eq]

def Vec.check (v : Vec) : Bool :=
  let p := pad 136 0x1f#8 v.msg
  (squeezeF 136 ((v.n + 136 - 1) / 136) ((blocks 136 (p.length / 136) p).foldl
    (fun s b => Kernel.keccak (xorBlock s b)) zeroState)).take v.n == hex v.n v.out

theorem holds_of {l : List Vec} (h : l.all Vec.check = true) : ∀ v ∈ l, v.Holds := by
  intro v hv
  have := List.all_eq_true.1 h v hv
  rw [Vec.Holds, shake256_eq, sponge, squeeze_eq, absorbed, absorb]
  unfold absorbBlock
  rw [Kernel.keccak_eq]
  exact eq_of_beq this

end Sylvanite.Fips202.Nist
