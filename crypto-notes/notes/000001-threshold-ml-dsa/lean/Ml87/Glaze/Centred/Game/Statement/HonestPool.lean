import Ml87.Glaze.Centred.Game.Statement.Honest
import Ml87.Glaze.Centred.Game.Statement.Pool
-- A copy of `Glaze.Centred.Game.Statement.HonestPool` at the constants of ML-DSA-87.
/-! # Glaze with its pool: the honest run

The coordinator makes the coins, leads the seven steps of the pool, and then runs the blocks of `Statement/Honest`. It hands the replies to
Prove on with Answer. With honest members the check of the MACs passes, and the run has the distribution of the plain experiment
(`Runs₂`). As a control, a pool with no check of the MACs lets one corrupt member add any value to the coin (`FalseTotal`), and the check
catches the same member (`FalseCaught`). `Statement/Passing` shows the harm: an attempt that has a challenge passes with a chance of 0.8 or more, against 0.14 at most. -/
noncomputable section
namespace Glaze.Game
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} (J : Job Γ) (pub : Public × Pair)

/-- The replies to Prove: each member's view and share of the link. -/
abbrev Replies (Γ : Setting) := Party Γ.ρ → Option ((Dig × ℕ × Score) × Four)
/-- The input of a block, with the replies of the last round. -/
def In.outer (m : Replies Γ) : In Γ → In₂ Γ
  | commit id b => .commit id b | reveal id b cms sums => .reveal id b cms sums | score id b seeds => .score id b seeds
  | prove id b k os => .prove id b k os | answer id b => .answer id b m | join id S B => .pool1 id S B | ready id => .pool7 id 0
def Said₂.plain : Said₂ Γ → Said Γ | inner y | proved y _ => y | _ => .refused
def Said₂.reply : Said₂ Γ → Option ((Dig × ℕ × Score) × Four) | proved (.proved ct k _ o) ℓ => some ((ct, k, o), ℓ) | _ => none
/-- A scheme with the messages and resources of `scheme₂` and the given steps. -/
abbrev pooled (step : Party Γ.ρ → ℕ → Command (types Γ) ⊕ In₂ Γ → State₂ Γ → Calls₂ Γ (Said₂ Γ × State₂ Γ)) :
    Scheme (types Γ) (Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) (Hashes₂ Γ) :=
  { scheme₂ Γ with step i run x _ s := (fun r => ((r.1, []), r.2)) <$> step i run x s }
variable {step : Party Γ.ρ → ℕ → Command (types Γ) ⊕ In₂ Γ → State₂ Γ → Calls₂ Γ (Said₂ Γ × State₂ Γ)}
/-- The acts of a block, over the board. -/
def boarded : (x : Act (scheme Γ)) → Replies Γ → Prog (Act (pooled step)) Act.Ans (x.Ans × Replies Γ)
  | .oracle (.inl x), m => (·, m) <$> call (Q := Act (pooled step)) (.oracle (.inl x))
  | .oracle (.inr z), m => (·, m) <$> call (Q := Act (pooled step)) (.oracle (.inr (.inl z)))
  | .net _, m => pure ((), m)
  | .round x, m => (fun y => (fun i => (y i).map (·.plain), fun i => (y i).bind (·.reply))) <$>
      call (Q := Act (pooled step)) (.round (x.map id (·.outer m)))
/-- Approval, the coins with `last` as the member whose shares are not named, Pool1 to Pool7, and the blocks. -/
def Job.lead₂ (last : Party Γ.ρ) : Lead (pooled step) Sig := do
  let done : Said₂ Γ → Option Unit := fun | .inner .done => some () | _ => none
  let secret : Said₂ Γ → Option B32 := fun | .secret s => some s | _ => none
  let _ ← J.round (.inl (.sign ⟨holding pub.1, J.S, J.M, ()⟩)) done
  act (𝒮 := pooled step) (.net (.make J.id J.S J.B last 0))
  let lines ← J.round (.inr (.pool1 J.id J.S J.B)) fun | .line x => some x | _ => none
  let secrets ← J.round (.inr (.pool2 J.id lines)) secret
  let shares ← J.round (.inr (.pool3 J.id secrets)) fun | .links l => some fun n => l.getD n 0 | _ => none
  let checks ← J.round (.inr (.pool4 J.id (∑ i ∈ J.S, shares i))) secret
  let commits ← J.round (.inr (.pool5 J.id checks)) fun | .commit d => some d | _ => none
  let openings ← J.round (.inr (.pool6 J.id commits)) fun | .opening x salt => some (x, salt) | _ => none
  let _ ← J.round (.inr (.pool7 J.id openings)) done
  .mk (Prod.fst <$> ((List.range J.B.blocks).firstM (J.block pub)).run.serve boarded fun _ => none)
/-- The honest network. -/
def Job.network₂ (last : Party Γ.ρ) : Adversary (scheme₂ Γ) (Option Sig) := carrying J.S fun pub => (J.lead₂ (step := step₂) pub last).run

/-- **The verifier accepts what Combine returns**, on random oracles and on each fixed table. -/
def Correct₂ : Prop := ∀ (Γ : Setting) Qa Qs Qr C (J : Job Γ) last,
  let P E := (model₂ Γ Qa Qs Qr).adv E C (returns J.M fun ok _ => ¬ ok) (J.network₂ last) = 0
  P (world₂ Γ).env ∧ ∀ g, P (.fixed g)
/-- **The honest run is the plain experiment**, where `last` is an honest member. -/
def Runs₂ : Prop := ∀ (Γ : Setting) Qa Qs Qr C (J : Job Γ) last, Γ.ρ ∈ rows → Γ.Δ.OnRows → J.Fits Qa Qs → #J.S ≤ Qr → last ∈ J.S → last ∉ C →
  (world₂ Γ).env.law ((fun r => (r.2.log.pub.1, r.1)) <$> (model₂ Γ Qa Qs Qr).play C (J.network₂ last)) = (world Γ).env.law J.plain

/-! ## Control: no check of the MACs -/
/-- The steps, where Pool7 makes the pool ready also if the check shares do not sum to zero. -/
def trusting (i : Party Γ.ρ) (run : ℕ) (x : Command (types Γ) ⊕ In₂ Γ) (s : State₂ Γ) : Calls₂ Γ (Said₂ Γ × State₂ Γ) := do
  let r ← step₂ i run x s
  let .inr (.pool7 id _) := x | pure r
  let some p := r.2.2 id | pure r
  if p.step = 8 then do
    let y ← inner i run (fun _ => none) (.inr (.ready id)) (r.2.1, update r.2.2 id (some { p with step := 7 }))
    pure (.inner y.1, y.2)
  else pure r
/-- The code of a member that adds `δ` to its share of each coin. -/
def adding (δ : Score) {α : Type} (p : Calls₂ Γ α) : Calls₂ Γ α := p.via fun
  | .inr (.take id S B) => (·.map fun u n => u n + (δ, 0)) <$> ask₂ (.take id S B)
  | y => call y
/-- **A false total passes.** With one corrupt member `j`, the run has the distribution of the plain experiment with the coin `E + δ`. -/
def FalseTotal : Prop := ∀ (Γ : Setting) (J : Job Γ) last j (δ : ℤ), Γ.ρ ∈ rows → Γ.Δ.OnRows → J.Fits J.B.size J.B.blocks → last ∈ J.S → j ∈ J.S → last ≠ j →
  (world₂ Γ).env.law ((fun r => (r.2.log.pub.1, r.1)) <$> (Model.static (S := pooled trusting) fun c => c.T - 1).play {j}
    (carrying J.S (fun pub => (J.lead₂ pub last).run) fun i x u s => adding δ ((pooled trusting).step i 0 x u s))) =
  (world Γ).env.law (J.plain δ)
/-- **The check of the MACs catches it.** In the scheme itself the same network gets a signature with a chance of at most `3/P³`. -/
def FalseCaught : Prop := ∀ (Γ : Setting) (J : Job Γ) last j (δ : ℤ), Γ.ρ ∈ rows → Γ.Δ.OnRows → J.Fits J.B.size J.B.blocks → last ∈ J.S → j ∈ J.S → last ≠ j →
  (δ : Score) ≠ 0 → (Model.static (S := scheme₂ Γ) fun c => c.T - 1).adv (world₂ Γ).env {j} (fun σ _ => pure (σ ≠ none))
    (carrying J.S (fun pub => (J.lead₂ (step := step₂) pub last).run) fun i x u s => adding δ ((scheme₂ Γ).step i 0 x u s)) ≤ 3 / (prime : ℝ) ^ 3

end Glaze.Game
