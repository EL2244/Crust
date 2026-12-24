import Refine.MoulinBlock.Statement.Game
/-! # The calls of the games return

The games read a call that fails as a default value. On the values that the code takes, no call fails. -/
noncomputable section
namespace Refine.MoulinBlock
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_unaided
open Refine.MoulinUnaided (Setup KeyingFits Sized)
open Refine.MoulinUnaided.Code (slice matrix firstMessage seed seedCheck weights rhoOf opened openedCheck listing accepted conforms batchCheck)
open _root_.Block (Fetched)

def Back {α : Type} (r : Result α) : Prop := ∃ a, r = ok a
variable [Grade] (σ : Setup) (me : Fetched) (first : Bool)
/-- The weights, the matrix and the key. -/
def DrawsBack : Prop := (∀ sid sd u, Back (@convert.weights (σ.weighing sid sd u) (arr 64#usize sid) (slice σ sd))) ∧
  (∀ rho A, Back (@moulin_core.fips.Matrix.expand (σ.expanding rho A).toMoulinMPC (arr 32#usize rho))) ∧
  ∀ [Ext] (pk : PK), Back (moulin_core.fips.PublicKey.new (matrix σ pk.rho pk.A) (σ.hand fun v => ∃ t, Below q v.val t ∧ high t = pk.t1))
/-- Key generation and resharing. -/
def KeysBack [Ext] : Prop := ∀ gen sid sd u rho A D a db Xi b t, let x := keyed me; let w := weights σ sid sd u
  (KeyingFits x → (∀ l dealt, Back (firstMessage σ x first gen l dealt D)) ∧ Back (seed σ x first gen) ∧
    Back (seedCheck σ x first gen sd D) ∧ Back (opened σ x first gen w rho A D a db) ∧
    Back (openedCheck σ x first gen w rho A D a db Xi b t)) ∧
  Back (rhoOf σ sd) ∧ Back (listing σ x w) ∧ Back (accepted σ b t) ∧
  ∀ c l, Sized (committee c) → Back (conforms σ w D a db Xi (committee c) l)
/-- A block and its attempts. Rounds 3 and 4 run on the state that round 2 left. -/
def BlockBack (H : Bytes → Out) : Prop := letI := σ.ext H; ∀ pk D a dw msg W', msg.length ≤ Usize.max →
  Back (batchCheck σ (keyed me) first D) ∧ (∀ pub Z, Back (Code.gather σ pk pub msg W' Z)) ∧
  (Fits me → (∀ l dealt, Back (Code.batchFirst σ me first pk l dealt D)) ∧ Back (Code.openW σ me first pk a dw) ∧
    Code.openV σ me first pk a dw D msg W' ⦃ r => ∀ x ∈ r, ∀ v' σ' l dealt dq,
      Back (Code.openCheck σ x.1 v') ∧ Back (Code.respond σ me x.1 v' σ' l dealt dq) ⦄)
/-- **Each call of the games returns on the values that fit.** -/
def Returns : Prop := ∀ [Grade] σ me first, DrawsBack σ ∧ (∀ [Ext], KeysBack σ me first) ∧ ∀ H, BlockBack σ me first H
end Refine.MoulinBlock
