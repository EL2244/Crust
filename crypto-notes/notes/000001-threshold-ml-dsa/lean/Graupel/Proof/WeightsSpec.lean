import Common.Hops.Statement.Boxes
import Graupel.Reshare.Statement.Range
noncomputable section
namespace Graupel.Proof.Weights
open Classical Function Common
open Common (Game Gains)
open Common.Hop (Caller)
open Graupel.Reshare.Range (chance vectors)

abbrev Entries := {l : List Dig // l.length ≤ 128}
abbrev Cell := Dig × Entries
def Holds (d : Dig) (i : ℕ) (u : Dig) (x : Cell) : Prop := x.1 = d ∧ x.2.1[i]? = some u
structure Setup where
  (Value O : Type) (VO : O → Type) (νO : (z : O) → PMF (VO z)) (cap : ℕ) (eps : ℝ)
  [values : Fintype Value] [filled : Nonempty Value]
attribute [instance] Setup.values Setup.filled
variable (S : Setup)
abbrev Ora := S.O ⊕ Cell
abbrev Ora.Ans : Ora S → Type := Two S.VO fun _ => S.Value
def Ora.law : (z : Ora S) → PMF (Ora.Ans S z) := laws S.νO fun _ => unif S.Value
abbrev Sets := Cell → Set S.Value
inductive Call | ora (z : Ora S) | moment (d : Dig) (i : ℕ) (bad : Sets S) | test (x : Cell)
abbrev Call.Reply : Call S → Type | ora z => z.Ans S | moment .. => Option Dig | test _ => S.Value
def Call.isOra {S : Setup} : Call S → Bool | ora _ => true | _ => false
def Call.isTest {S : Setup} : Call S → Bool | test _ => true | _ => false

structure State where (used : List Dig) (bad : Sets S) (won : Bool)
def State.start : State S := ⟨[], fun _ => ∅, false⟩
def Rare (bad : Sets S) : Prop := ∀ x, chance (unif S.Value) (· ∈ bad x) ≤ .ofReal S.eps
variable {S}
def State.Opens (s : State S) (d : Dig) (bad : Sets S) : Prop := d ∉ s.used ∧ s.used.length < S.cap ∧ Rare S bad
def State.after (s : State S) (d : Dig) (i : ℕ) (bad : Sets S) (u : Dig) : State S :=
  ⟨d :: s.used, fun x => if Holds d i u x then s.bad x ∪ bad x else s.bad x, s.won⟩
def State.tested (s : State S) (x : Cell) (y : S.Value) : State S := ⟨s.used, s.bad, s.won || decide (y ∈ s.bad x)⟩
variable (S)
abbrev X := Prog (Ora S) (Ora.Ans S)
def serve : (c : Call S) → State S → X S (c.Reply × State S)
  | .ora z, s => (·, s) <$> call z
  | .moment d i bad, s => if s.Opens d bad then (fun u => (some u, s.after d i bad u)) <$> sample (unif Dig)
      else pure (none, s)
  | .test x, s => (fun y => (y, s.tested x y)) <$> call (Sum.inr x)
def game : Game Unit (Call.Reply S) Bool := Hop.box (Ora.law S) (.start S) (serve S) (·.won)

def mass : ℝ := 1 / 2 ^ 512
def Bound : Prop := ∀ S : Setup, 0 ≤ S.eps → ∀ B (v : Gains) (n : ℕ), v.Bounds Call.isOra B →
  Law.Calls Call.isTest (B ()) n →
  Near ((game S).chance B) (max 0 (v.search 1 n S.eps)) (v.freshX 1 n S.cap mass) (v.freshE 1 n S.cap mass)
def Counted : Prop := ∀ S : Setup, 0 ≤ S.eps → ∀ B (q n : ℕ), Law.Calls Call.isOra (B ()) q →
  Law.Calls Call.isTest (B ()) n → (game S).chance B ≤ (q + n) * S.eps + (q + n) * S.cap * mass
def closed (c eps d q N m : ℝ) : ℝ := (√eps * (2 * √(d * q) + √N) + c * √(m * (q + N) * mass)) ^ 2
def Quantum : Prop := ∀ S : Setup, 0 ≤ S.eps → ∀ (B : Quantum.Attacker Unit (Call S) (Call.Reply S) Bool) (q d h n : ℕ),
  B.Caps Call.isOra 1 q d h → Law.Calls Call.isTest (B.shadow ()) n →
  (game S).chance B.shadow ≤ closed 2 S.eps d q (n + h) S.cap
def Host : Prop := ∀ S : Setup, (∀ z s, (game S).host (.ora z) s = .ask (.inr z) fun o => .ret (o, s)) ∧
  (game S).Steps Call.isOra (fun _ => true) (fun _ => True) 1 ∧
  ∀ d i bad s, Law.Calls (fun _ => true) ((game S).host (.moment d i bad) s) 0

abbrev Drawn := Fin 40 → Fin 15360 → Fin 256
def decode (y : Drawn) : Fin 40 → Fin 15360 → ℤ := fun l k => (y l k).val - 128
def eps : ℝ := 11 * 2 ^ (-233.5 : ℝ)
def Decodes : Prop := (unif Drawn).map decode = vectors 15360 ∧
  ∀ E, chance (vectors 15360) E ≤ 11 * 2 ^ (-233.5 : ℝ) → chance (unif Drawn) (fun y => E (decode y)) ≤ .ofReal eps
def grows (d q : ℝ) : ℝ := 2 * √(eps * (d * q)) + 2 * √(2 ^ 22 * q * mass)
def floor (N : ℝ) : ℝ := √(eps * N) + 2 * √(2 ^ 22 * N * mass)
def Figures : Prop := mass = 1 / Fintype.card Dig ∧
  (∀ d q N : ℝ, 0 ≤ d → 0 ≤ q → 0 ≤ N → closed 2 eps d q N (2 ^ 22) ≤ (grows d q + floor N) ^ 2) ∧
  (∀ d q : ℝ, 1 ≤ d → 0 ≤ q → 2 ^ 36 * grows d q ^ 2 ≤ d * q / 2 ^ 192) ∧
  (∀ d q : ℝ, 1 ≤ d → 0 < q → d * q / 2 ^ 192 < 2 ^ (36.1 : ℝ) * grows d q ^ 2) ∧ floor (2 ^ 84) ^ 2 ≤ 1 / 2 ^ 146
def Claims : Prop := Bound ∧ Counted ∧ Quantum ∧ Host ∧ Decodes ∧ Figures
end Graupel.Proof.Weights
