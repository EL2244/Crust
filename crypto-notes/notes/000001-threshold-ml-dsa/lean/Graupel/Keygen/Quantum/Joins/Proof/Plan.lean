import Graupel.Keygen.Quantum.Joins.Statement.Claim
import Graupel.Keygen.Quantum.Proof.Late.Plan
import Graupel.Keygen.Joins.Proof.Wire.Plan
/-! # The plan of the proof -/
noncomputable section
namespace Graupel.Keygen.Quantum.Joins
open Classical Finset Function Common Common.Channels Whole Links _root_.Graupel.Keygen.Joins
open Late (Log Clash watch lastOpen)
open Links.Joins (upper closing wire)
open scoped ENNReal

/-! ## Rounds 23 to 32 -/
section
variable {Λ : Tools} (T N : ℕ) (C : Finset Party) (loads : Table → Prop) {α β : Type} (F : After Λ.Hist α)
def logging : (x : Links.Joins.Call Λ F ⊕ Names) → (Bool × Links.Joins.Floor Λ F) × Log →
    Steps Λ (Tamper.Named (Links.Joins.Call.Ans Λ F) Names x × (Bool × Links.Joins.Floor Λ F) × Log)
  | .inl (.inr (.inr (.inr (i, .reply p sealed tags)))), u => do
    let l ← watch N C (Λ.sid (u.1.2.1 i).hist.1) (p.cut N)
    (fun r => (r.1, r.2, l ++ u.2)) <$> upper Λ T N C loads F (.inl (.inr (.inr (.inr (i, .reply p sealed tags))))) u.1
  | x, u => (fun r => (r.1, r.2, u.2)) <$> upper Λ T N C loads F x u.1
variable {T N C loads F}
/-- The verdict and the log. -/
def logged (A : Links.Joins.Adversary Λ T N C loads F) : Steps Λ (Prop × Log) := do
  let r ← (A ()).serve (logging T N C loads F) ((false, Seat.blank, fun _ => none, F.init), [])
  (·, r.2.2) <$> closing Λ F r.1 r.2.1.2
def watched (A : Links.Joins.Adversary Λ T N C loads F) : Steps Λ Prop := (fun r => r.1 ∧ ¬ Clash r.2) <$> logged A
/-- The oracles of signing and the streams become private. -/
def quiet (Z : Steps Λ β) : Prog (Prim Λ) (Prim.Ans Λ) β :=
  aside dist (Z.via fun | .inl z => .ask (.inr z) .ret | .inr x => .ask (.inl x) .ret)
def onG : Prim Λ → Bool := (· matches .G _)
/-- The orders to parties. -/
def orders : Links.Joins.Call Λ F ⊕ Names → Bool := (· matches .inl (.inr (.inr (.inr _))))
end
/-- From the real game to the last store. Only calls of G and orders are counted. -/
def Hops : Prop := ∀ (Λ : Tools) T N C loads (α : Type) (F : After Λ.Hist α) (A : Links.Joins.Adversary Λ T N C loads F) (q d k h M : ℕ),
  T ≤ N → N ≤ 128 → Acts onG q d k (fun _ : Unit => quiet (logged A)) → Law.Calls orders (A ()) M → k ≤ h + 9216 * M + 4 →
  Near ((wire Λ T N C loads F).chance N C A) (mean (unif Links.Early) (lastOpen N C · (watched A))).toReal (Late.root q d h M) (Late.extra q d h M)
/-- The run with its log acts on G alone. -/
def Logs : Prop := Later.Always fun Λ T N C loads _ F => ∀ (A : Links.Joins.Adversary Λ T N C loads F) (q d h M : ℕ),
  Acts single q d h A → Law.Calls orders (A ()) M → Acts onG q d (h + 512 * M) fun _ : Unit => quiet (logged A)
/-- The last store gives no more than the simulator in the game on ideal channels, for every program. -/
def Simulates : Prop := ∀ (Λ : Tools) T N C loads (α : Type) (F : After Λ.Hist α) (A : Links.Joins.Adversary Λ T N C loads F), T ≤ N → N ≤ 128 →
  mean (unif Links.Early) (lastOpen N C · (watched A)) ≤ .ofReal (Whole.Joins.forge T N C loads F (simulate T N C F A))

/-! ## All rounds -/
open MoulinUnaided MoulinUnaided.EngineWire
/-- The game on a random function of side and input has one chance, whether the oracles are open or tables of the state. -/
def ApartEq : Prop := Always fun _ _ _ _ J loads _ _ _ F ρ Q L n _ κ σ _ _ _ party G _ => ∀ A : Adversary J loads F ρ Q κ σ,
  (Env.random (Outer.law J ρ)).Pr (aside (fun _ => unif Broad) (Crossed.apart (Crossed.judged party (OnKem.half party G) (reading L n A)))) =
  (Env.random Links.Outer.dist).Pr (aside (fun _ => unif Broad) (Crossed.apart (Crossed.judged party (OnKem.half party G) (Links.Joins.Own.reading L n A))))
/-- From cut sides to the ideal engine. -/
def EngineStep : Prop := ∀ T N C R (J : Joint (Program.setup T N C R)) loads (O α : Type) (RO : O → Type) (F : Later O RO J.late.Hist α) ρ Q L n
  (B : Links.Joins.Cutting J loads (F.over ρ) Q) (q d h M : ℕ), Answers F ρ → Program.Sized T N C →
  let B' := fun y => Prod.fst <$> (B y).serve Links.Joins.relabel fun _ => False
  Acts mark q d h B' → (∀ y, Law.Calls (onBelow Early.messages) (B' y) M) → M ≤ R →
  Links.Cut.chance J.wider (Program.rules T N C R n) L (Closed J loads F ρ Q) B' ≤ 512 * M / 2 ^ 256 +
    total L n B q d h M (Program.everyChance (Links.Joins.many J.late T N C loads (F.over ρ) Q) N C (lowered L n B))
end Graupel.Keygen.Quantum.Joins
