import Ml87.ShortLived.Statement.Answered
import Ml87.ShortLived.Proof.EnvPlan
-- A copy of `ShortLived.Proof.AnsweredPlan` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The plan of the bound in which only answered sessions count

1. `Guess`: unless two sessions have one high part, some guess `i` leaves a signature at a point of no session. A wrapper
   (`noting`) notes each session's high part, so that the last test of `ShortLived.Env` can read it (`apartTest`).
2. The real half of `ShortLived.Env`, which holds for any last test, with the counts of `Wraps`.
3. `Unset`: beside the simulated signer the noted points are the points that were set.
4. `Ideal`: the steps Copies, Deconvolves, Returns and Ends of `ShortLived.Proof.Plan` with the test `unsetWith`. -/
noncomputable section
namespace ShortLived.Answered
open Common Common.Ladder ShortLived Classical Finset Function
variable {S : Signer}

/-- The high part of each session, by slot. -/
abbrev Notes := ℕ → Option (Vec 8 (ZMod 16))
/-- Passes each move on, and notes the high part of each session that opens. -/
def notingStep : (x : Move S.X S.Off) → Notes → Prog (Env.Move S.X S.Off) Env.Move.Reply (x.Reply × Notes)
  | .open k msg g o, N => (fun y => (y, y.elim N fun x => update N k (some (S.point o x)))) <$>
      call (Env.Move.core (.open k msg g o))
  | x, N => (·, N) <$> call (Env.Move.core x)
/-- The seed and matrix, the output and the notes. -/
abbrev Noted := (Rho × Mat) × (Bytes × List Sig) × Notes
def noting (𝒜 : Adversary S) : Env.Adversary S Noted := fun a => (fun r => (a, r)) <$> (𝒜 a).serve notingStep fun _ => none
/-- All signatures pass, and one has a high part that no session on the message's digest has. -/
def apartTest : Env.Test Noted := fun x t ds => match t with
  | none => pure False
  | some t => do
    let pk := PK.of x.1 t
    let ok ← x.2.1.2.mapM (accepts call 75 pk x.2.1.1)
    let ws ← points call pk x.2.1.1 x.2.1.2
    let mu ← digest call pk x.2.1.1
    pure ((∀ b ∈ ok, b) ∧ ∃ w ∈ ws, ∀ k, ds k = some mu → x.2.2 k ≠ some w)
variable (S) (W : Widths)
/-- `ShortLived.Plan.fixedGame` with the test `unsetWith`. -/
def unsetGame (src : Plan.Source) (𝒜 : Adversary S) : Prg Prop := do
  let a ← sample (unif (Rho × Mat))
  let (outs, cs) ← ahead S
  let cs' := kept S cs
  let (t, h) ← Plan.source S W a src cs'
  let r ← (𝒜 a).serve (simStep S a ⟨fun o => (t + o, t), outs, cs, cs', h⟩) .empty
  unsetWith r.2.table a r.1 (r.2.t.map (·.1))

def Guess : Prop := ∀ (S : Signer) (W : Widths) (eS μ : ℝ), S.Fit W eS μ → ∀ 𝒜 : Adversary S,
  chance S 𝒜 ≤ S.cap ^ 2 * μ + ∑ i ∈ range (S.cap + 1), Env.chance S apartTest (noting (skip i 𝒜))
def Wraps : Prop := ∀ (S : Signer) (i w : ℕ) (𝒜 : Adversary S) (v : Rules),
  (∀ a, Law.Calls Env.Move.isWrite (noting (skip i 𝒜) a) 0) ∧
  ((∀ a, Leaves (fun r => r.2.length ≤ w) (𝒜 a)) →
    ∀ a, Leaves (fun x => ∀ t ss, (apartTest x t ss).Calls (fun _ => true) (8 * w + 2)) (noting (skip i 𝒜) a)) ∧
  (v.Bounds Move.isHash 𝒜 → v.Bounds Env.Move.isHash (noting (skip i 𝒜)))
def Unset : Prop := ∀ (S : Signer) (W : Widths) (𝒜 : Adversary S),
  Pr (Env.Plan.fixedGame S W apartTest .real (noting 𝒜)) ≤ Pr (unsetGame S W .real 𝒜)
def Ideal : Prop := ∀ (S : Signer) (W : Widths) (eS μ : ℝ), S.Fit W eS μ → ∀ 𝒜 : Adversary S,
  (1 + eS) ^ (S.cap + 1) * Pr (unsetGame S W .real 𝒜) ≤
    keyFactor S W eS * World.rom.mlwe87 (toKey W 𝒜) + endFactor S W eS * World.rom.stmsis87 (toSis W 𝒜)
end ShortLived.Answered
