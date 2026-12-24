import Adaptive.Corruption
import Model.AK.KemA
/-! The statement of security under adaptive corruption. -/
namespace Threshold.Moulin
open Skel
open E2E (Y Mat Sb Sol advMLWE succSTM)
open E2E.AK (OQ OA advOpen)

abbrev AdvA (C α : Type) := Prog (Adaptive C) (Ans ⊕ Loot Lang.Store) α
/-- An adversary against ML-KEM with openings. -/
abbrev KemA := Prog (OQ mlkem) (OA mlkem) Unit
structure RedA : Type 1 where
  dist : Mat → List Fields.Fq → Dist Bool
  solve : Sb → Mat → List Fields.Fq → Prog Bytes Y Sol
  kem : KemA
/-- The number of sets of at most f of n parties. -/
def sets : Nat → Nat → Nat | 0, _ => 1 | _, 0 => 1 | n + 1, f + 1 => sets n (f + 1) + sets n f
/-- f less the number of parties that are corrupt. -/
def Com.spare (c : Com) : Nat := c.f - ((List.range c.N).filter (· ∈ c.bad)).length
/-- The small terms, for q queries in all, n commands, and c ciphertexts. -/
def deltaA (γ : Rat) (q n c : Nat) : Rat :=
  1 / 2 ^ 278 + 17 * q / 2 ^ 259 + 85 * (q : Rat) ^ 2 / 2 ^ 512 + (c * (c + 2 ^ 10 * n) + (q : Rat) ^ 2 / 2 ^ 253) * γ
/-- Budgets: q queries and n other commands, corruptions among them; k set-ups, r starts of key runs, g starts and clones of key generations,
u replies to round 1. -/
structure Size where
  (q n k r g u : Nat)
/-- The family fits, no committee has more than ν sets of at most spare parties, and A keeps the budgets; its command c acts as cmd c. -/
def Within {C α : Type} (cmd : C → Option (Cmd XQ)) (W : Num → Com) (A : AdvA C α) (z : Size) (ν : Nat) (γ : Rat) : Prop :=
  let b := fun (f : Cmd XQ → Nat) (a n : Nat) => A.Budget (·.cost (fun c => ((cmd c).map f).getD 0) a) n
  (∀ d, (W d).Fit ∧ sets (W d).N (W d).spare ≤ ν) ∧ Spread γ ∧ z.q ≤ 2 ^ 252 ∧ z.n ≤ 2 ^ 59 ∧
    b Cmd.isXof 0 z.q ∧ b Cmd.isCall 1 z.n ∧ b Cmd.isMake 0 z.k ∧ b Cmd.isKeyRun 0 z.r ∧ b Cmd.isKeygen 0 z.g ∧ b Cmd.isFirst 0 z.u
/-- All queries, with e calls at the end of the play. -/
def Size.all (z : Size) (e : Nat) : Nat := z.q + 2 ^ 34 * (z.n + e + 1)
/-- x is at most y and the terms of the store; D makes at most 2^9 (n + e) encapsulations, decapsulations and openings, and all tests. -/
def Below (x y : Rat) (D : KemA) (z : Size) (e : Nat) (γ : Rat) : Prop :=
  x ≤ 21 / 20 * (y + advOpen mlkem z.k z.r D + deltaA γ (z.all e) (z.n + e) (z.k * z.r)) ∧
    D.Budget OQ.isUse (2 ^ 9 * (z.n + e)) ∧ D.Budget OQ.isTest (z.all e)
/-- The checks of a run, under a late choice of the corrupt set; 2^110 stands for resharings. -/
def checks (z : Size) (ν : Nat) : Rat := z.u * (ν + 2 ^ 110 : Nat) / 2 ^ 384
/-- The bound of Secure with these terms and y. -/
def Bounds (x y : Rat) (B : RedA) (z : Size) (ν : Nat) (γ : Rat) : Prop :=
  Below x (z.g * (153 / 100 * (advMLWE B.dist + succSTM B.solve) + 1 / 2 ^ 195 + seeds (z.all 0) z.n) + checks z ν + y) B.kem z 0 γ ∧
    ∀ sb M t, Prog.Budget (fun _ => 1) (B.solve sb M t) (z.all 0)

/-- As Secure; the end of the game reads the family as it stands then. -/
def SecureA (code : Entry → Lang.Proc) (red : (Num → Com) → AdvA (Cmd XQ) Forgery → Size → RedA) : Prop :=
  ∀ W A z ν γ, Within some W A z ν γ → Bounds (chance (stepA (codeMachine code)) (W, start _, ())
    (fun o s => won (codeMachine code) s.1 s.2.1 Fips.verify o) A) 0 (red W A z) z ν γ
def SecureTA (code : Entry → Lang.Proc) (red : (Num → Com) → Clock → AdvA (Timed XQ) Forgery → Size → RedA) : Prop :=
  ∀ W C A z ν γ, 0 < C.per → Within Timed.cmd W A z ν γ → Bounds (chance (stepTA (codeMachine code) C) (W, start _, {})
    (fun o s => wonT (codeMachine code) s.1 C Fips.verify o s.2) A) 0 (red W C A z) z ν γ
end Threshold.Moulin
