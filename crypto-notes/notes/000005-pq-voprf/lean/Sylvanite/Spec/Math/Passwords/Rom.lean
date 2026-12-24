import Sylvanite.Spec.Math.Passwords.ToolsDefs
import Sylvanite.Spec.Lemmas.Math.Final.Basic
import Sylvanite.Spec.Lemmas.Math.Final.AverageRom
import Sylvanite.Spec.Lemmas.Math.Hash
import Sylvanite.Spec.Lemmas.Math.Sample.Small
import Sylvanite.Spec.Lemmas.Math.Oracle.Hidden
import Sylvanite.Spec.Math.Passwords.WorldMap
/-! The empty effect for classical adversaries, its ideal world, and simulators carried into that world. -/
open ENNReal MeasureTheory
namespace Sylvanite.Pw
open Final Final.Model Final.Uc
open _root_.Sylvanite.Comp hiding pure

variable (O : Type) [Fintype O] [Nonempty O]

/-- No effect. -/
def Effect.rom : Effect O where
  E := Empty
  RE := Empty.elim
  τ := Unit
  t₀ := ()
  impl e := e.elim
  cost := Empty.elim

variable {O} {blank : O}

/-- Calls of the empty effect's model as calls of `rom`. -/
noncomputable def downRom : ∀ q : ((Effect.rom O).model blank).E ⊕ X,
    (rom X (RX O)).Prog (SumR ((Effect.rom O).model blank).RE (RX O) q)
  | .inl e => e.1.elim
  | .inr x => hon (Comp.ask x)

theorem run_downRom {α} (c : ((Effect.rom O).model blank).Prog α) :
    ((Effect.rom O).model blank).run c = (rom X (RX O)).run (c.subst downRom) := by
  refine (extend_run _ _ _ c).trans (congrArg _ ?_)
  unfold inward
  generalize (Effect.rom O).t₀ = t
  induction c generalizing t with
  | pure a => rfl
  | sample p k ih => exact congrArg (Comp.sample p) (funext fun b => ih b t)
  | query q k ih =>
    rcases q with e | s
    · exact e.1.elim
    · exact congrArg (Comp.query _) (funext fun b => ih b t)

/-! ### The ideal world -/
variable {M₀ : Model Bytes H} {Leak : Type} {bytes : O → Bytes}
/-- The classical world of the proofs. -/
noncomputable abbrev romWorld (bytes : O → Bytes) : World Bytes H O :=
  (Effect.rom O).world bytes (Classical.arbitrary O)

noncomputable def upRom : ∀ q : ((World.rom Bytes H bytes).M.E ⊕ X) ⊕ Triple,
    (romWorld bytes).M.Adv Triple (fun _ => Option O)
      (SumR (SumR (World.rom Bytes H bytes).M.RE (RX O)) (fun _ => Option O) q)
  | .inl (.inl e) => e.elim
  | .inl (.inr x) => Comp.ask (R := SumR (SumR (romWorld bytes).M.RE (RX O)) fun _ => Option O) (.inl (.inr x))
  | .inr t => Comp.ask (R := SumR (SumR (romWorld bytes).M.RE (RX O)) fun _ => Option O) (.inr t)

noncomputable def carryRom : Carry (World.rom Bytes H bytes) (romWorld bytes) where
  up := upRom
  down := downRom
  bytes := rfl
  hash _ := rfl
  read _ := rfl
  access := by
    rintro ((e | (x | p)) | ⟨i, t, x⟩) f
    · exact e.elim
    · rfl
    · show (access (W := romWorld bytes) (.inl (.inr (.inr p))) f >>= _).subst _ = _
      simp only [access]; split_ifs <;> rfl
    · show (access (W := romWorld bytes) (.inr (i, t, x)) f >>= _).subst _ = _
      simp only [access]; split <;> rfl
  run := run_downRom

noncomputable abbrev upSimRom (S : Simulator M₀ (World.rom Bytes H bytes) Leak) :
    Simulator M₀ (romWorld bytes) Leak := carryRom.sim S

end Sylvanite.Pw
