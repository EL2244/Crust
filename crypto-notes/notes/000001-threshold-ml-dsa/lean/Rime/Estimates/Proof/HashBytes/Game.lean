import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Rime.Estimates.Proof.HashBytes.Code
/-! # Suites 7 and 11: streams, the two oracles on bytes, and the bytes of answers

These parts use nothing of Rime.Estimates.Repair.Model. Rime.Estimates.Repair.Proof.HashBytes.Game builds the game on bytes from them. -/
noncomputable section
namespace Rime.Estimates.Whole
open Classical Finset Function Shared.Games Common Rime.Estimates.Encoding
variable {G : Setting}

/-- A string of n bytes as a stream, with zeros after it. -/
def stream {n : ℕ} (o : B n) : Encoding.Stream := fun i => if h : i < n then o ⟨i, h⟩ else 0
/-- The bytes that give the answer to a draw from the secret of a run. -/
def packName : (x : DrawName G) → x.Ans → Bytes | .role, a | .kem, a | .nonce, a | .sig, a | .m .., a => a.bytes
/-- The bytes that give the answer to a draw from the value rs of a run: a coin, a root, the seed of a piece or an
opening. -/
def packDeal : (x : Deal G) → x.Ans → Bytes | .opening _, a | .coin, a | .root, a | .seed _, a => a.bytes
/-- The bytes that give the answer at an input of a session: the digest and the pads of a commitment, or 64 bytes. -/
def packFlags {ρ : Row} {W : World ρ.n} : (x : Masked.Point ρ W) → x.Ans → Bytes
  | .commit .., a => a.1.bytes ++ wraps a.2
  | .handle _, a | .token .., a | .nonce .., a | .coin .., a | .mask .., a | .session .., a | .challenges .., a | .estimate _, a => a.bytes

/-- The two oracles of this game: SHAKE256 at a string, and ExpandA at ρ. -/
inductive Hash | o (y : Bytes) | a (rho : Key)
/-- SHAKE256 returns L bytes, and ExpandA returns a matrix. -/
abbrev Hash.Ans (L : ℕ) : Hash → Type | o _ => B L | a _ => Mat
/-- Both oracles answer uniformly. -/
def Hash.law (L : ℕ) : (z : Hash) → PMF (z.Ans L) | o _ => unif _ | a _ => unif _
/-- A step from one view to the next that fits its encoding: the round fits two bytes, there are under 2^50 digests, and
the common string has under 2^60 bytes. -/
def short (s : Step) : Prop := s.1 < 2 ^ 16 ∧ s.2.1.length < 2 ^ 50 ∧ s.2.2.length < 2 ^ 60

end Rime.Estimates.Whole
