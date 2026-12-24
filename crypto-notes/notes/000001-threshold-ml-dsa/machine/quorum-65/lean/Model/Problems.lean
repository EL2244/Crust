import Model.Iface
import Model.Sign.KeyRun
import Model.Sign.AttemptRun
import Model.Sign.Stock
import Model.Sign.RealShift
import Model.Sign.RealReject
import Model.Sign.CircSeed
import Model.Share
import Model.Reshare
import Model.Deal
import Model.Skel.Multi
import Model.Skel.Final
/-! Definitions that do not depend on the protocol: bytes, keys, the verifier, and the two problems. -/
namespace E2E
open Lean.Grind MM Fields Classical Skel
open Sig.Assemble (Rq coef toq ofInts)
attribute [local instance] Semiring.natCast Ring.intCast

abbrev Bytes := List Nat
def tab {α : Type} (n : Nat) (g : Nat → α) : List α := (List.range n).map g

abbrev Rho := Fin (2 ^ 256)
/-- ρ and t. The key hash is ideal, so it stands for them. -/
structure Key where
  ρ : Rho
  t : List Fq

/-- Uniform on a finite type. -/
noncomputable def unifT (α : Type) [FinT α] : Skel.Dist α := Skel.Dist.unif (univ α)
def upd {α β : Type} [DecidableEq α] (g : α → β) (a : α) (b : β) : α → β := fun x => if x = a then b else g x
def ofFin {α : Type} {n : Nat} (v : Fin n → α) (z : α) (i : Nat) : α := if h : i < n then v ⟨i, h⟩ else z
abbrev Wv := Fin 1536 → Fq
abbrev Zv := Fin 1280 → Fq

/-- An output of H: 64 bytes. c̃ is its first 48. -/
abbrev Y := Fin 64 → Fin 256
def bytesOf {n : Nat} (y : Fin n → Fin 256) : Bytes := (List.finRange n).map fun i => (y i).val
theorem bytesOf_isBytes {n : Nat} (y : Fin n → Fin 256) : Sig.Encode.IsBytes (bytesOf y) := fun _ m => by
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 m; exact (y i).isLt
/-- ExpandA, and SHAKE256 on inputs of 48 bytes (256 bytes of it), as random functions that everyone reads freely. No party
and no verifier calls H on 48 bytes, so the two parts of SHAKE256 are independent. -/
structure Env where
  xa : Rho → Mat
  sb : (Fin 48 → Fin 256) → Fin 256 → Fin 256
/-- specs/moulin-majority-bytes.md, section 8: SampleInBall reads the first 256 bytes of its stream alone, and positions that it has not
filled by then stay 0. -/
def Env.sib (E : Env) (ct : Bytes) : Sig.NP Int :=
  let s := bytesOf (E.sb fun i => Fin.ofNat 256 (ct.getD i 0))
  Sig.sampleInBall (fun t => (s.getD (t / 8) 0).testBit (t % 8)) (s.drop 8)
def Env.chal (E : Env) (y : Y) : Sig.NP Int := E.sib ((bytesOf y).take 48)

def polyQ (v : Nat → Fq) (o i : Nat) : Rq := .ofCoeffs fun j => v (o + 256 * i + j)

def rhoBytes (ρ : Rho) : Bytes := tab 32 fun i => ρ.val / 256 ^ i % 256
def Key.t1 (k : Key) (i j : Nat) : Nat := (MLDSA.power2Round (k.t.getD (256 * i + j) 0).val).1.toNat
/-- specs/moulin-signing.md, section 3.3: pk = pkEncode(ρ, t_1). -/
def Key.pk (k : Key) : Bytes := Sig.Stock.pkEncode (rhoBytes k.ρ) k.t1
theorem rhoBytes_lt (ρ : Rho) : Sig.Encode.IsBytes (rhoBytes ρ) := fun _ m => by
  obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; exact Nat.mod_lt _ (by decide)
theorem Key.pk_eq (k : Key) : k.pk = rhoBytes k.ρ ++ (List.range 6).flatMap fun i => Sig.Encode.simpleBitPack 10 (k.t1 i) :=
  Sig.Stock.pkEncode_eq (by simp [rhoBytes, tab]) (rhoBytes_lt _) _
def askH (x : Bytes) : Prog Bytes Y Y := .ask x .ret
/-- specs/moulin-signing.md, section 1: μ = H(H(pk, 64)‖M', 64). -/
def muProg (k : Key) (M : Bytes) : Prog Bytes Y Y := (askH k.pk).bind fun tr => askH (bytesOf tr ++ M)
/-- The w_1 that the verifier hashes, or none if the signature fails a test before the hash (FIPS 204, Algorithm 8). -/
noncomputable def sigW1 (E : Env) (k : Key) (σ : Bytes) : Option (Nat → Nat → Int) :=
  if σ.length = 3309 ∧ Sig.Assemble.ShortZ (Sig.Encode.sigZ σ) then
    (Sig.Encode.sigH σ).map (Sig.Assemble.useHints (E.xa k.ρ) (fun i => Sig.Assemble.ofInts fun j => k.t1 i j)
      (toq (E.sib (Sig.Encode.sigC σ))) (Sig.Encode.sigZ σ))
  else none
/-- Verify_internal(pk, M', σ). -/
noncomputable def verifyProg (E : Env) (k : Key) (M σ : Bytes) : Prog Bytes Y Bool :=
  match sigW1 E k σ with
  | none => .ret false
  | some w1 => (muProg k M).bind fun μ => (askH (bytesOf μ ++ Sig.Encode.w1Encode w1)).map fun y =>
      decide (Sig.Encode.sigC σ = (bytesOf y).take 48)
def Env.pass (E : Env) (y : Y) : Bool := decide (Sig.Assemble.Filter (E.chal y))

/-- ExpandA gives an independent uniform matrix for each ρ, and each stream of SampleInBall is uniform. -/
noncomputable def xaLaw : Dist (Rho → Mat) := prodF (fun _ => matLaw) (fun _ _ _ => 0) (univ Rho)
abbrev Sb := (Fin 48 → Fin 256) → Fin 256 → Fin 256
noncomputable def envLaw : Dist Env := xaLaw.bind fun xa => (unifT Sb).map fun sb => ⟨xa, sb⟩

/-- t = Ā s modulo q. -/
def tOf (A : Mat) (s : Nat → Int) : List Fq := tab 1536 fun n => (abar A (polysQ s) (n / 256)).coeff (n % 256)
def Short (s : Nat → Int) : Prop := ∀ n, n < 2816 → -4 ≤ s n ∧ s n ≤ 4

noncomputable def sysH : Sys Bytes Y := ⟨Table Bytes Y, .pure [], lazy (univ Y)⟩
/-- The key of FIPS 204 at η = 4. -/
def keyLaw : Dist (Nat → Int) := draws ((unifNat 9).map fun x : Nat => (x : Int) - 4) 0 2816
/-- Key-only forgery against ML-DSA-65 with t_0 known: the forger gets ρ and all of t. -/
noncomputable def succKO (B : Env → Key → Prog Bytes Y (Bytes × Bytes)) : Rat :=
  envLaw.E fun E => (unifT Rho).E fun ρ => keyLaw.E fun s =>
    let k : Key := ⟨ρ, tOf (E.xa ρ) s⟩
    (((B E k).bind fun o => verifyProg E k o.1 o.2).out sysH).Pr id
def flatT : Dist (List Fq) := (draws (unifNat 8380417) 0 1536).map fun v => tab 1536 fun n => nat (v n)
/-- Decision MLWE at (k, ℓ, η) = (6, 5, 4). -/
noncomputable def advMLWE (D : Mat → List Fq → Dist Bool) : Rat :=
  matLaw.E (fun A => keyLaw.E fun s => (D A (tOf A s)).Pr id) - matLaw.E fun A => flatT.E fun t => (D A t).Pr id
/-- A claimed solution of SelfTargetMSIS: μ, w_1, z and e. -/
structure Sol where
  μ : Bytes
  w1 : Nat → Nat → Int
  z : Nat → Int
  e : Nat → Int
/-- [I | A | t] (e, z, −c) = 2γ₂ w_1 with all coefficients at most ζ = 724,481 in size. -/
def Sol.Ok (A : Mat) (t : List Fq) (c : Sig.NP Int) (x : Sol) : Prop :=
  (∀ i j, 0 ≤ x.w1 i j ∧ x.w1 i j < 16) ∧ (∀ n, n < 1280 → -724481 ≤ x.z n ∧ x.z n ≤ 724481) ∧
  (∀ n, n < 1536 → -724481 ≤ x.e n ∧ x.e n ≤ 724481) ∧ ∀ i, i < 6 →
    Sig.Assemble.matVec A (polysQ x.z) i - toq c * polyQ (t.getD · 0) 0 i + polysQ x.e i = ofInts fun j => 523776 * x.w1 i j
/-- SelfTargetMSIS for a uniform (A, t), with the hash chain of ML-DSA: c = SampleInBall(H(μ‖w1Encode(w_1), 48)), cut form. -/
noncomputable def succSTM (B : Sb → Mat → List Fq → Prog Bytes Y Sol) : Rat :=
  (unifT Sb).E fun sb => matLaw.E fun A => flatT.E fun t =>
    (((B sb A t).bind fun x => (askH (x.μ ++ Sig.Encode.w1Encode x.w1)).map fun y =>
      decide (x.Ok A t (Env.chal ⟨fun _ => A, sb⟩ y))).out sysH).Pr id

/-- The environment with A planted at ρ. -/
def Env.plant (E : Env) (ρ : Rho) (A : Mat) : Env := ⟨upd E.xa ρ A, E.sb⟩
/-- Plant (A, t), run the forger with an oracle of one's own, and verify. -/
noncomputable def mlweOf (B : Env → Key → Prog Bytes Y (Bytes × Bytes)) (A : Mat) (t : List Fq) : Dist Bool :=
  envLaw.bind fun E => (unifT Rho).bind fun ρ =>
    ((B (E.plant ρ A) ⟨ρ, t⟩).bind fun o => verifyProg (E.plant ρ A) ⟨ρ, t⟩ o.1 o.2).out sysH
def StmtK (stm : (Env → Key → Prog Bytes Y (Bytes × Bytes)) → Sb → Mat → List Fq → Prog Bytes Y Sol) : Prop :=
  ∀ B, succKO B ≤ advMLWE (mlweOf B) + succSTM (stm B)

end E2E
