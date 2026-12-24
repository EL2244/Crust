import Sylvanite.Spec.Math.Nizk.WireOracle
import Sylvanite.Spec.Nizk.Wire
import Sylvanite.Proof.Math.Sampler.Uniform
import Sylvanite.Proof.Math.Hash
import Sylvanite.Proof.Math.Oracle.Bridge
import Sylvanite.Proof.Math.Nizk.Natural
/-!
The proof system's typed oracle as a view of the oracle on byte strings.
-/
namespace Sylvanite.Nizk
open Hash Fips202

namespace Wire
variable {St Msg Leaf : Type} (w : Wire St Msg Leaf) (B : ℕ) (O : List Byte → Block)

theorem oracle_leaf {i : ℕ} (hi : i < 2 ^ 32) (v : Leaf) :
    (w.oracle B O).hash (.leaf i v) = Hash.hash O (tag (w.dom + 2) i) (w.leaf v) := by
  simp only [oracle, enc, str, hashStr, if_pos hi]; rfl

theorem oracle_node {i : ℕ} (hi : i < 2 ^ 32) (a b : Digest) :
    (w.oracle B O).hash (.node i a b) = Hash.node O (tag (w.dom + 3) 0) i a b := by
  simp only [oracle, enc, str, hashStr, if_pos hi, Hash.node, tag_add, Nat.zero_add]; rfl

theorem oracle_absorb {i : ℕ} (hi : i < 2 ^ 32) (h : Digest) {m : Msg} {ws}
    (hm : w.msg i m = some ws) :
    (w.oracle B O).hash (.absorb i h m) = fs O (tag (w.dom + 4) i) h ws := by
  simp only [oracle, enc, str, hashStr, if_pos hi, hm]; rfl

variable {B}

/-- A sampler reads the same words from a challenge as from the stream. -/
theorem run_chal {α} {p : Sampler α} {n i : ℕ} (hp : p.Reads n) (hB : n ≤ 17 * B)
    (hB' : B ≤ 2 ^ 64) (hi : i < 2 ^ 32) (h : Digest) (s : Fin 2) :
    (p.run (Raw.stream ((w.oracle B O).xof (.chal i h)) s)).1 =
      (p.run (stream O (tag (w.dom + 5) i) h (BitVec.ofNat 64 s))).1 := by
  rw [stream, hp.run_flat hB, Raw.stream]
  congr 4; funext j
  simp only [oracle, enc, str, xofStr, if_pos (And.intro hi (j.2.trans_le hB'))]; rfl

theorem run_query {α} {p : Sampler α} {n nonce : ℕ} (hp : p.Reads n) (hB : n ≤ 17 * B)
    (hB' : B ≤ 2 ^ 64) (hi : nonce < 2 ^ 32) (h : Digest) :
    (p.run (Raw.stream ((w.oracle B O).xof (.query h nonce)) 0)).1 =
      (p.run (stream O (tag (w.dom + 6) 0) h (BitVec.ofNat 64 nonce))).1 := by
  rw [stream, hp.run_flat hB, Raw.stream]
  congr 4; funext j
  simp only [oracle, enc, str, xofStr, hi, j.2.trans_le hB', and_self, if_true]; rfl

/-- The words of a challenge below `17 B` are those of the stream. -/
theorem stream_chal {i n : ℕ} (hn : n < 17 * B) (hB' : B ≤ 2 ^ 64) (hi : i < 2 ^ 32)
    (h : Digest) (s : Fin 2) :
    Raw.stream ((w.oracle B O).xof (.chal i h)) s n =
      stream O (tag (w.dom + 5) i) h (BitVec.ofNat 64 s) n := by
  have : n / 17 < B := by omega
  simp only [Raw.stream, stream, Hash.flat, Sampler.extend, dif_pos this, oracle, enc, str, xofStr,
    if_pos (And.intro hi (this.trans_le hB'))]; rfl

theorem stream_query {nonce n : ℕ} (hn : n < 17 * B) (hB' : B ≤ 2 ^ 64) (hi : nonce < 2 ^ 32)
    (h : Digest) :
    Raw.stream ((w.oracle B O).xof (.query h nonce)) 0 n =
      stream O (tag (w.dom + 6) 0) h (BitVec.ofNat 64 nonce) n := by
  have : n / 17 < B := by omega
  simp only [Raw.stream, stream, Hash.flat, Sampler.extend, dif_pos this, oracle, enc, str, xofStr,
    hi, this.trans_le hB', and_self, if_true]; rfl

end Wire
end Sylvanite.Nizk
