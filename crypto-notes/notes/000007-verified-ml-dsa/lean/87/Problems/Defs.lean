import Problems.Env
set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace Problems
open Lean.Grind FinSum Modular Classical Skel
open Sig.Polys (coef toq ofInts)

/-- ExpandA gives an independent uniform matrix for each ρ, and each stream of SampleInBall is uniform. -/
noncomputable def xaLaw : Dist (Rho → Mat) := prodF (fun _ => matLaw) (fun _ _ _ => 0) (univ Rho)
abbrev Sb := (Fin 64 → Fin 256) → Fin 384 → Fin 256
noncomputable def envLaw : Dist Env := xaLaw.bind fun xa => (unifT Sb).map fun sb => ⟨xa, sb⟩

/-- t = Ā s modulo q. -/
def tOf (A : Mat) (s : Nat → Int) : List Fq := tab 2048 fun n => (abar A (polysQ s) (n / 256)).coeff (n % 256)
def Short (s : Nat → Int) : Prop := ∀ n, n < 3840 → -2 ≤ s n ∧ s n ≤ 2

noncomputable def sysH : Sys Bytes Y := ⟨Table Bytes Y, .pure [], lazy (univ Y)⟩
/-- The key of FIPS 204 at η = 2. -/
def keyLaw : Dist (Nat → Int) := draws ((unifNat 5).map fun x : Nat => (x : Int) - 2) 0 3840
def flatT : Dist (List Fq) := (draws (unifNat 8380417) 0 2048).map fun v => tab 2048 fun n => nat (v n)
/-- Decision MLWE at (k, ℓ, η) = (8, 7, 2). -/
noncomputable def advMLWE (D : Mat → List Fq → Dist Bool) : Rat :=
  matLaw.E (fun A => keyLaw.E fun s => (D A (tOf A s)).Pr id) - matLaw.E fun A => flatT.E fun t => (D A t).Pr id
/-- A claimed solution of SelfTargetMSIS: μ, w_1, z and e. -/
structure Sol where
  μ : Bytes
  w1 : Nat → Nat → Int
  z : Nat → Int
  e : Nat → Int
/-- [I | A | t] (e, z, −c) = 2γ₂ w_1 with all coefficients at most ζ = 769,537 in size. -/
def Sol.Ok (A : Mat) (t : List Fq) (c : Sig.NP Int) (x : Sol) : Prop :=
  (∀ i j, 0 ≤ x.w1 i j ∧ x.w1 i j < 16) ∧ (∀ n, n < 1792 → -769537 ≤ x.z n ∧ x.z n ≤ 769537) ∧
  (∀ n, n < 2048 → -769537 ≤ x.e n ∧ x.e n ≤ 769537) ∧ ∀ i, i < 8 →
    Sig.Polys.matVec A (polysQ x.z) i - toq c * polyQ (t.getD · 0) 0 i + polysQ x.e i = ofInts fun j => 523776 * x.w1 i j
/-- SelfTargetMSIS for a uniform (A, t), with the hash chain of ML-DSA: c = SampleInBall(H(μ‖w1Encode(w_1), 64)), cut form. -/
noncomputable def succSTM (B : Sb → Mat → List Fq → Prog Bytes Y Sol) : Rat :=
  (unifT Sb).E fun sb => matLaw.E fun A => flatT.E fun t =>
    (((B sb A t).bind fun x => (askH (x.μ ++ Sig.Encode.w1Encode x.w1)).map fun y =>
      decide (x.Ok A t (Env.chal ⟨fun _ => A, sb⟩ y))).out sysH).Pr id

end Problems
