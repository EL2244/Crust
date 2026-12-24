import Common.Basic
import Fips204.Statement.Algorithms
import Refine.MoulinMajorityFull.Proof.Keccak.Spec
import Refine.MoulinMajorityFull.Proof.SpongeSpec
import Refine.MoulinMajorityFull.Proof.StreamXof
import Replay.Streams
/-! The hashes that the run gives to Fips204's verifier are the standard's. Two values that the drivers form follow. -/
open MoulinMajority Refine.MoulinMajorityFull Replay.Sha3
open Common Rust
namespace Replay
def shake128All (y : Bytes) : Xof := Cur.out ⟨21, absorbed 21 0x1F (ofBytes y), 0⟩
def fipsXof : Fips204.Xof := ⟨shake256Run, shake128All⟩
theorem fipsXof_eq : fipsXof = Fips204.real := by
  have run (n : Nat) (y : Bytes) (i : Nat) : Cur.out ⟨n, absorbed n 0x1F (ofBytes y), 0⟩ i = Fips204.Keccak.sponge (8 * n) 0x1F y i := by
    conv_rhs => rw [← view_ofBytes y]
    exact ((sponge_eq n 0x1F (ofBytes y) i).trans (by simp [Cur.out])).symm
  unfold fipsXof Fips204.real
  congr 1 <;> funext y i
  · rw [Fips204.Keccak.shake256]; exact run 17 y i
  · rw [Fips204.Keccak.shake128]; exact run 21 y i
/-- The two salts of a batch, from the coordinator's 128 bytes, as Session::batch forms them. -/
noncomputable def salts (b : Bytes) : Bytes × Bytes :=
  let salt (x : Bytes) := List.ofFn (ext.calls.hash (encode [MoulinMajority.label "salt", x]))
  (salt (b.take 64), salt (b.drop 64))
/-- The label with the order number after that of the old committee. -/
def later (old label : Bytes) : Bytes := Rust.le 8 (Rust.number ((old.drop (old.length - 96)).take 8) + 1) ++ label.drop 8
end Replay
