import AdaptiveBinary.Stmt
/-! Security under adaptive corruption, with key generations counted by run. -/
namespace Threshold.Moulin
open Skel Processor

/-- In each committee, m parties or more stay honest. -/
def Stays (W : Num → Com) (m : Nat) : Prop := 0 < m ∧ ∀ d, m + (W d).f ≤ (W d).N
/-- A key generation passes only after starts or clones at m parties. -/
def Size.per (z : Size) (m : Nat) : Size := { z with g := z.g / m }
variable {ι : Type} (B : ι → Binary Entry) (code : Entry → Lang.Proc)
/-- As SecureA, SecureTA, SecureOnA and SecureOnTA, with g / m for g in the bound. -/
def SecureG (red : Nat → (Num → Com) → AdvA (Cmd XQ) Forgery → Size → RedA) : Prop :=
  ∀ m W A z ν γ, Stays W m → Within some W A z ν γ → Bounds (chance (stepA (codeMachine code)) (W, start _, ())
    (fun o s => won (codeMachine code) s.1 s.2.1 Fips.verify o) A) 0 (red m W A z) (z.per m) ν γ
def SecureTG (red : Nat → (Num → Com) → Clock → AdvA (Timed XQ) Forgery → Size → RedA) : Prop :=
  ∀ m W C A z ν γ, Stays W m → 0 < C.per → Within Timed.cmd W A z ν γ → Bounds (chance (stepTA (codeMachine code) C) (W, start _, {})
    (fun o s => wonT (codeMachine code) s.1 C Fips.verify o s.2) A) 0 (red m W C A z) (z.per m) ν γ
def SecureOnG (red : Nat → (Num → Com) → AdvA (CmdOn ι) Forgery → Size → RedA) : Prop :=
  ∀ m W A z ν γ, Stays W m → Within (some ·.1) W A z ν γ → A.Budget (·.cost (off B code) 0) 0 → Bounds (chance (stepOnA B code) (W, start _, ())
    (fun o s => won (codeMachine code) s.1 s.2.1 Fips.verify o) A) 0 (red m W A z) (z.per m) ν γ
def SecureOnTG (red : Nat → (Num → Com) → Clock → AdvA (TimedOn ι) Forgery → Size → RedA) : Prop :=
  ∀ m W C A z ν γ, Stays W m → 0 < C.per → Within (·.1.cmd) W A z ν γ → A.Budget (·.cost (offT B code) 0) 0 →
    Bounds (chance (stepOnTA B code C) (W, start _, {}) (fun o s => wonT (codeMachine code) s.1 C Fips.verify o s.2) A) 0 (red m W C A z) (z.per m) ν γ
end Threshold.Moulin
