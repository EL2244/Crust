import Moulin.IdealSigner.Statement.Released
import Moulin.IdealSigner.Statement.Masks
import Moulin.IdealSigner.Statement.Shake
/-! # Late approval with the parties' sampler, and with ExpandA computed from SHAKE128

These are the claims of `Statement/Masks` and `Statement/Shake` for the game that counts a message at the release, at the same
cost and within the limits that `Statement/Shake` names. -/
noncomputable section
namespace Moulin.IdealSigner.Released
open Common
open ExpandA (Ask widen plusShort narrowAns Full)

/-- The game with wide masks from the parties' sampler. -/
def gameSampled (C : Caps) (new : Fresh) : Game Unit Call.Reply Output :=
  Game.on Oracle.law ((fun s => ((), s, State.empty, Book.empty)) <$> sample Stock.key)
    (fun x σ => (fun y => (y.1, σ.1, y.2, σ.2.2.note y.2.log.head? x y.1)) <$> answerSampled C σ.1 x σ.2.1)
    fun o σ => wins (call <| Oracle.hash ·) new o { σ.2.1 with log := σ.2.2.released }
/-- The sampler costs a factor `exp(2^-88)` for each share conversion, against every adversary. -/
def Masks : Prop := ∀ C new A, (gameSampled C new).chance A ≤ Real.exp ((1 + C.resharings) / 2 ^ 88) * (game C new).chance A

namespace Shake
open IdealSigner.Shake (Plain typed mark toMat)
variable (C : Caps) (A : Unit → Prog (Ask Plain) (Ask.Reply Call.Reply) Output)
/-- The bound `y` on streams: for the game on `μ`, for that game with the parties' masks, and for the whole game on messages. -/
def Under (v : Gains) (M : ℕ) (y : ℝ) : Prop := let n := 30 * (M + 2); let c := Real.exp ((1 + C.resharings) / 2 ^ 88)
  (widen (game C .mu) Plain typed).chance A ≤ plusShort v n y ∧
  (widen (gameSampled C .mu) Plain typed).chance A ≤ plusShort v n (c * y) ∧
  (widen (gameSampled C .message) Plain typed).chance A ≤ plusShort v n (c * (y + v.collide 2 (64 * (M + 2)) (1 / 2 ^ 512)))
/-- The two bounds of `Released.Secure`, for the adversary under `toMat`. -/
def Secure (α : ℝ) (v : Gains) (M : ℕ) : Prop :=
  Under C A v M (bound C.resharings C.attempts α (late (toForgery C (toMat.run A) + v.search 2 (64 * (M + 2)) (1 / 2 ^ 512)))) ∧
  Under C A v M (bound C.resharings C.attempts α (late (toLattices C (toMat.run A))))
def Classical : Prop := ∀ C α A n M, Range C α → (∀ i, Law.Calls mark (A i) n) → Sends mark A M → n + M ≤ 2 ^ 256 →
  Secure C A α (Gains.counted n) M
def Quantum : Prop := ∀ C α (A : Quantum.Attacker Unit _ (Ask.Reply Call.Reply (ok := Plain)) Output) n d h M, Range C α →
  A.Caps mark 1 n d h → Sends mark A.shadow M → n + h + M ≤ 2 ^ 256 → Secure C A.shadow α (Gains.quantum n d h) M
/-- The counts of `IdealSigner.Shake.Light`, for this simulator. -/
def Light {β : Type} (last : Output → Instance → State × Table → Code β) : Prop :=
  Hop.Reduction (toMat.comp (reduction C last)) mark (fun _ => true) (fun A => (reduction C last).run (toMat.run A))
    (fun u => (u.2.1, u.2.2.1.2)) (fun d => {x | d.2 x ≠ none}.encard ≤ (16 * C.attempts : ℕ))
    (fun d x => (narrowAns (.oracle <| .expandA ·) (fun _ A => A) () x).via (Hop.readsBoth reading d)) [Full, Out, Mat, Weights] 2 128 4
/-- **The solvers make few calls.** -/
def Cheap : Prop := ∀ C, Light C lastForgery ∧ Light C lastKey ∧ Light C lastUnwritten ∧ Light C lastTarget
end Shake
/-- The step to the parties' sampler, and the form with ExpandA from SHAKE128, which joins the sampler and new messages.
Neither is joined to `Figure` or `AtStock`. -/
def Further : Prop := Masks ∧ Shake.Classical ∧ Shake.Quantum ∧ Shake.Cheap
end Moulin.IdealSigner.Released
