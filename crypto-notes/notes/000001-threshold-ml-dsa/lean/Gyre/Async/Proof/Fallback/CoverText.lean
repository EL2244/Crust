import Gyre.Async.Proof.Signing.CoverText
import Gyre.Async.Statement.Game.Fallback
open Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Fallback.Cover
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Gyre.Async.Base.Cover Classical Filter
variable {L : Type} [Field L] [Algebra Fq L] {T : Type} {l : Filter T} {t₀ : T}
variable {τ τ' : T → Place (V L) → V L} {ς : T → SaltName (V L) → ℕ}

theorem resolve_loc (p : Setup L) (hτ : ∀ x, Loc l t₀ fun t => τ t x) (hς : ∀ x, Loc l t₀ fun t => ς t x) (o σ a) :
    Loc l t₀ fun t => p.resolve₂ (τ t) (ς t) o σ a := by
  unfold Setup.resolve₂
  split
  · rename_i pid s b _ N
    exact Loc.omap (.const _) fun x => (keys_loc hτ s b (positionOf x s)).comp fun ks => Act.loc pid (.deal (.deal s b ks N))
  · rename_i pid s st _
    exact Loc.omap (.const _) fun x => (Loc.map fun k => hς (s, st, positionOf x s, k)).comp fun ks =>
      Act.loc pid (.arith (.mulSend s st ks))
  · exact .const _
  · exact .const _
  · exact Base.Cover.resolve_loc hτ o σ _

end Gyre.Async.Fallback.Cover
