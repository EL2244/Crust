import Fips.Verify
import Fips.Keccak
import Lang.Eval
import Calls.Answers
import Common.Oracle
import Fips204.Statement.Algorithms
import Bridge.Level
import Bridge.Weights
/-! The hash functions, the verifier and the meaning of programs in machine/ (namespaces Threshold and Skel) against those of the main
development (Fips204 and Common). Bridge.Level names the parameter set P of the folder. -/
namespace Bridge
open Threshold Skel
open E2E (Y)

/-! ## Hash functions and verifier -/

/-- The functions H and G that an oracle function gives on bytes: byte i lies in chunk i / 64. -/
def xof (O : XQ → Y) : Fips204.Xof where
  H x i := O (.shake256, Octets.nat x, i / 64) (.ofNat 64 i)
  G x i := O (.shake128, Octets.nat x, i / 64) (.ofNat 64 i)

/-- The three streams are those of Fips204.Keccak, and each pair of functions H and G comes from an oracle function. -/
structure SameHashes : Prop where
  shake128 : ∀ (M : Octets) i, keccakOracle (.shake128, M.nat, i / 64) (.ofNat 64 i) = Fips204.Keccak.shake128 M i
  shake256 : ∀ (M : Octets) i, keccakOracle (.shake256, M.nat, i / 64) (.ofNat 64 i) = Fips204.Keccak.shake256 M i
  cshake256 : ∀ (S M : Octets) i, S.nat = Keccak.custom →
    keccakOracle (.cshake, M.nat, i / 64) (.ofNat 64 i) = Fips204.Keccak.cshake256 S M i
  custom : ∃ S : Octets, S.nat = Keccak.custom
  real : xof keccakOracle = Fips204.real
  onto : ∀ X, ∃ O, xof O = X

/-- The bounds of the verifier in machine/: 336 turns of RejNTTPoly, and 256 bytes for SampleInBall (384 at ML-DSA-87). -/
def Bounded (b : Fips204.Bound) : Prop := b.ntt = 336 ∧ b.ball = if P.k = 8 then 384 else 256

/-- Under each oracle function the verifier of the games gives the value of Verify_internal in Fips204 at these bounds, none included,
but for the empty M' at ML-DSA-87, which it refuses. ML-DSA-87 has k = 8. -/
def SameVerify : Prop := ∀ O b (pk M σ : Octets), Bounded b → Gives O (Fips.verify pk.nat M.nat σ.nat)
  (if P.k = 8 ∧ M = [] then some false else Fips204.verifyInternal P (xof O) b pk M σ)

/-- What the standard accepts under SHAKE at any bounds the games do not refuse, and what the games accept the standard accepts. -/
def Standard : Prop := ∀ (pk M σ : Octets) v, M ≠ [] → Gives keccakOracle (Fips.verify pk.nat M.nat σ.nat) v →
  ((∃ b, Fips204.verifyInternal P Fips204.real b pk M σ = some true) → v ≠ some false) ∧
  (v = some true → ∃ b, Fips204.verifyInternal P Fips204.real b pk M σ = some true)

/-! ## Distributions and programs -/
variable {Q A α β : Type}

/-- A finite list of rational weights as a distribution of Mathlib. The mass that the list lacks lies on none. -/
noncomputable def pmf (d : Skel.Dist β) : PMF (Option β) := ⟨weight d, hasSum_weight d⟩
/-- A program of machine/ as a program of Common. It returns none where a draw lacks mass. -/
noncomputable def up : Prog Q A α → Common.Prog Q (fun _ => A) (Option α)
  | .ret a => .ret (some a)
  | .ask x k => .ask x fun y => up (k y)
  | .coin d k => .draw (pmf d) fun | some b => up (k b) | none => .ret none
/-- The random oracles of Common, with uniform answers of 64 bytes. -/
noncomputable def rom : Common.Env XQ fun _ => Y := .random fun _ => Common.unif Y

/-- A program returns true with the same chance in both developments, over random oracles and under a fixed function. -/
structure SameChances : Prop where
  random : ∀ T : Orc Bool, (((T.run (lazy (MM.univ Y)) []).Pr (·.1) : ℚ) : ℝ) = rom.Pr ((· = some true) <$> up T)
  fixed : ∀ O (T : Orc Bool), (((T.run (fixed O) ()).Pr (·.1) : ℚ) : ℝ) = (Common.Env.fixed O).Pr ((· = some true) <$> up T)

end Bridge
