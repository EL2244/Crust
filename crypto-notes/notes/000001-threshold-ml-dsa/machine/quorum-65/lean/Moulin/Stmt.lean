import Moulin.Game
import Moulin.Kem
import Lang.Machine
import Fips.Verify
/-! The statement of security. -/
namespace Threshold.Moulin
open Skel
open E2E (Y Mat Sb Sol advMLWE succSTM)

/-- The code as a machine. Stores start as zero strings. -/
def codeMachine (code : Entry → Lang.Proc) : Machine XQ Lang.Store where
  blank a b := (.replicate a 0, .replicate b 0)
  view := (·.1)
  exec e s x := (code e).events [s.1, s.2, x.inp, x.msg, x.priv, x.coins]
/-- A distinguisher for MLWE, a solver for SelfTargetMSIS, and an adversary against ML-KEM. -/
structure Red : Type 1 where
  dist : Mat → List Fields.Fq → Dist Bool
  solve : Sb → Mat → List Fields.Fq → Prog Bytes Y Sol
  kem : KemAdv
/-- The small terms, for q queries in all, n commands, and c ciphertexts. -/
def delta (γ : Rat) (q n c : Nat) : Rat :=
  1 / 2 ^ 278 + 65 * q / 2 ^ 262 + 6 * (q : Rat) ^ 2 / 2 ^ 512 + (c * (c + 2 ^ 8 * n) + n * q / 2 ^ 239) * γ
/-- Guessed late coins and keys of phases, keys that meet, and collisions of H, for each key. -/
def seeds (q n : Nat) : Rat := q * (n + 1) / 2 ^ 321 + ((n : Rat) + 1) ^ 2 / 2 ^ 300 + (q : Rat) ^ 2 / 2 ^ 512
/-- A false conversion passes, for each key. -/
def tieLoss (q : Nat) : Rat := 1 / 2 ^ 258 + q / 2 ^ 407

/-- For all families of committees and all adversaries with q queries to the oracles and n other commands, among them k set-ups,
r starts of key generations and resharings, and g starts and clones of key generations: the chance of a win is at most the bound, and the solvers ask
at most q + 2^33 (n + 1) queries, and the adversary against ML-KEM at most 2^9 n encapsulations and decapsulations. -/
def Secure (code : Entry → Lang.Proc) (red : (Num → Com) → Adv XQ → (n k r g : Nat) → Red) : Prop :=
  ∀ (W : Num → Com) (A : Adv XQ) (q n k r g : Nat) (γ : Rat), (∀ d, (W d).Fit) → Spread γ → q ≤ 2 ^ 252 → n ≤ 2 ^ 59 →
    Prog.Budget Cmd.isXof A q → Prog.Budget Cmd.isCall A n → Prog.Budget Cmd.isMake A k → Prog.Budget Cmd.isKeyRun A r →
    Prog.Budget Cmd.isKeygen A g →
    let all := q + 2 ^ 33 * (n + 1)
    let B := red W A n k r g
    succ (codeMachine code) W Fips.verify A ≤
      21 / 20 * (g * (153 / 100 * (advMLWE B.dist + succSTM B.solve) + 1 / 2 ^ 195 + seeds all n) + advKem k r B.kem + delta γ all n (k * r)) ∧
    (∀ sb M t, Prog.Budget (fun _ => 1) (B.solve sb M t) all) ∧ Prog.Budget (fun | .ek _ => 0 | _ => 1) B.kem (2 ^ 9 * n)
end Threshold.Moulin
