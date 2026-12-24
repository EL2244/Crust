import SpongeEnd.Reads
import Sponge.Machine
import ByRun.Stmt
import OneOracle.Form
/-! Security of machine code with Keccak-f[1600] as a random permutation π: each call of keccak_f, in ML-KEM too, is a call of π. -/
namespace Threshold.Moulin.Perm
open Skel Processor Sponge
open E2E (Y Mat Sb Sol advMLWE)
open E2E.AK (OQ)

/-- A distinguisher for MLWE, a solver for SelfTargetMSIS, and an adversary against ML-KEM. -/
structure Red (D : Type 1) : Type 1 where
  dist : Mat → List Fields.Fq → Dist Bool
  solve : Sb → Mat → List Fields.Fq → Prog Bytes Y Sol
  kem : D
/-- An input of J in ML-KEM meets the hash of a message, for k keys and q queries, or a stream of ExpandA runs out. -/
def meet (k q : Nat) : Rat := k * q / 2 ^ 256 + (q : Rat) ^ 2 / 2 ^ 512 + 1 / 2 ^ 279
abbrev AdvP (C R : Type) := Prog (C ⊕ PQ) (R ⊕ St) Forgery
variable {ι : Type} (B : ι → Binary Entry) (code : Entry → Lang.Proc) (at_ : ι → Nat)
/-- As machine, with the code of the hash functions, and with π at byte at_ i of binary i. -/
noncomputable def machineP (π : St → St) (x : ι × Caller Entry) : Machine XQ Lang.Store := { codeMachine code with
  exec e s y := .ret (settle s (x.2.eventsOn (at_ x.1) π (B x.1) code e [s.1, s.2, y.inp, y.msg, y.priv, y.coins])) }
/-- The games of SecureOn and SecureOnA over π. -/
noncomputable def fixed (W : Num → Com) := Sponge.wins pinned (fun π w (c : CmdOn ι) => step (machineP B code at_ π c.2) W w c.1) (start _)
  fun o w => won (codeMachine code) W w Fips.verify o
noncomputable def falling (W : Num → Com) := Sponge.wins pinned
  (fun π => adaptive (fun c : CmdOn ι => some c.1) fun W s c => step0 (machineP B code at_ π c.2) W s c.1) (W, start _, ())
  fun o s => won (codeMachine code) s.1 s.2.1 Fips.verify o
/-- A makes at most z.q calls of π and no query to an oracle, keeps the other budgets and the rules for calling programs, and forges on at most l bytes.
ext f b is the cost f of commands, with b for a corruption. -/
def Keeps {C R : Type} (ext : (CmdOn ι → Nat) → Nat → C → Nat) (A : AdvP C R) (z : Size) (l : Nat) : Prop :=
  let b := fun (f : Cmd XQ → Nat) (x n : Nat) => A.Budget (onCmd (ext (f ·.1) x)) n
  z.q ≤ 2 ^ 250 ∧ z.n ≤ 2 ^ 59 ∧ A.Budget isPerm z.q ∧ A.Budget (onCmd (ext (off B code) 0)) 0 ∧ b Cmd.isXof 0 0 ∧ b Cmd.isCall 1 z.n ∧
    b Cmd.isMake 0 z.k ∧ b Cmd.isKeyRun 0 z.r ∧ b Cmd.isKeygen 0 z.g ∧ b Cmd.isFirst 0 z.u ∧ Ends (·.2.1.length ≤ l) A

variable (φ : OneOracle.Form)
/-- As ByRun.SecureOn, with a form of the term for SelfTargetMSIS and no premise on the largest chance of one ciphertext. -/
def Secure (red : Nat → (Num → Com) → AdvP (CmdOn ι) Ans → Size → Nat → Red KemAt) : Prop :=
  ∀ m W A z l, (∀ d, (W d).Fit) → Stays W m → Keeps B code (fun f _ => f) A z l →
    let few := z.q + 2 ^ 33 * (z.n + 1); let all := 4 * z.q + 2 ^ 33 * (z.n + 1); let R := red m W A z l
    fixed B code at_ W A ≤ 21 / 20 * ((z.g / m : Nat) * (153 / 100 * (advMLWE R.dist + φ.term few R.solve) + 1 / 2 ^ 195 + seeds few z.n) +
      advKemAt z.k z.r R.kem + delta (1 / 2 ^ 255) all z.n (z.k * z.r) + meet z.k few + 1 / 2 ^ 289) + term (few + l / 136) ∧
    φ.calls few R.solve ∧ (∀ O, (R.kem O).Budget (fun | .ek _ => 0 | _ => 1) (2 ^ 9 * z.n)) ∧ Reads toQ ofA all R.kem
/-- As Bounds, for the chance x. -/
def Under (x : Rat) (R : Red OpenAt) (m : Nat) (z : Size) (l ν : Nat) : Prop :=
  let few := z.q + 2 ^ 34 * (z.n + 1); let all := 4 * z.q + 2 ^ 34 * (z.n + 1)
  x ≤ 21 / 20 * ((z.g / m : Nat) * (153 / 100 * (advMLWE R.dist + φ.term few R.solve) + 1 / 2 ^ 195 + seeds few z.n) + checks z ν +
    advOpenAt z.k z.r R.kem + deltaA (1 / 2 ^ 255) all z.n (z.k * z.r) + meet z.k few + 1 / 2 ^ 290) + term (few + l / 136) ∧
  φ.calls few R.solve ∧ (∀ O, (R.kem O).Budget OQ.isUse (2 ^ 9 * z.n) ∧ (R.kem O).Budget OQ.isTest all) ∧ Reads toO ofO all R.kem
/-- As SecureOnG. -/
def SecureA (red : Nat → (Num → Com) → AdvP (Adaptive (CmdOn ι)) (Ans ⊕ Loot Lang.Store) → Size → Nat → Red OpenAt) : Prop :=
  ∀ m W A z l ν, (∀ d, (W d).Fit ∧ sets (W d).N (W d).spare ≤ ν) → Stays W m → Keeps B code Adaptive.cost A z l →
    Under φ (falling B code at_ W A) (red m W A z l) m z l ν
end Threshold.Moulin.Perm
