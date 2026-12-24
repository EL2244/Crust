import Refine.NilasRoot.Statement.Game
import NilasRoot.Statement.Rime
/-!
# Rime is a root of the game on the code

A forger names its target by recovery data and a group's identifier. Verifiers hold the key of the group that Rime's Check
gives for these data. The key is guarded if that group has the identifier and the run kept Rime's counts. The limits of
`NilasRoot.Statement.Rime` carry over.
-/
noncomputable section
namespace Refine.NilasRoot.Code
open Common Refine.Nilas.Code
open _root_.NilasRoot (Root rimeHash)
variable {Y : Setting} {ρ : Rime.Row} {W : Rime.World ρ.n}

/-- Rime's oracles, read from the tables of the game. Its oracle `f` is the shared `H`. -/
def rimeTable (t : Tables Y (rimeHash (ρ := ρ) (W := W)).rest) : (z : Rime.Ora (Rime.Model.signer ρ W)) → z.Ans
  | .f y => t (.inl (.h y)) | .h x => t (.inr ⟨.h x, nofun⟩) | .a x => t (.inr ⟨.a x, nofun⟩) | .s x => t (.inr ⟨.s x, nofun⟩)
/-- The group that Check gives for the recovery data `r`, under the description that the state names. -/
def groupOf (t : Tables Y (rimeHash (ρ := ρ) (W := W)).rest) (s : Rime.Model.State ρ W)
    (r : Rime.RecoveryData (Rime.Model.setting ρ W)) : Option (Rime.Group (Rime.Model.setting ρ W)) :=
  s.description.bind fun p => (Refine.Nilas.eval (rimeTable t) (Rime.check p r).run).join
/-- **Rime has a face**, for each policy on lists and anchors, and meets the other premises that `Carried` puts on a root. -/
def RimeFace : Prop := ∀ (Y : Setting) (ρ : Rime.Row) (W : Rime.World ρ.n) x k least holds both anchors,
  let root := (Root.rime (W := W) x k least).over rimeHash
  (∀ z, Countable ((rimeHash (ρ := ρ) (W := W)).rest.V z)) ∧ root.toChallenger.Works true Sum.isLeft (ρ.K * 16 + 2) ∧
  ∃ F : Face Y root, F.holds = holds ∧ F.both = both ∧ F.anchors = anchors ∧
    ∃ e : Rime.RecoveryData (Rime.Model.setting ρ W) × Rime.Dig ≃ F.Aux, ∀ u t s,
    (∀ m σ, (F.wit (e u) m σ).1.recoveryData = u.1 ∧ (F.wit (e u) m σ).2 = u.2) ∧
    (∀ g ∈ groupOf t s u.1, F.pk t (e u) s = g.pk) ∧ ∀ m, F.guarded t (e u) m s ↔ (∃ g ∈ groupOf t s u.1, g.gid = u.2) ∧
      (∃ ctx msg, ctx.length < 256 ∧ m = Rime.format ctx msg) ∧ Rime.Model.Within k least s
end Refine.NilasRoot.Code
