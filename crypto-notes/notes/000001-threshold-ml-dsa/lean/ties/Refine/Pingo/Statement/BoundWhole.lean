import Refine.Pingo.Statement.BoundKeys
import Refine.Pingo.Statement.LateSteps
import Refine.Pingo.Statement.Whole
/-! # From load to the steps, in the bound forms

The limits in the head of Statement.Whole stand, and no clause gives Agree or joins the model's game. -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open List (ofFn)

/-- Under the premises of Composes, none of which is shown, a key that the bound load and key give has the form that the description names, the
digest of the build and that of the description, and meets IsKey and the premises Meets of both forms with the crate's own engine, rotation, steering and draws. -/
def BoundKeys.Composes : Prop := ∀ [Keys] [Nonempty Scores.KeptWords] C, Obeys C → Proposes → Matrices → Prompt → Words64 →
  ∀ (desc stored cert : Slice U8) kid (i : Usize) bd s, keygen.bound.load desc (kid, i) stored cert bd = .ok (.Ok s) → ∃ ρ x k t,
    (loaded C (bytes desc.val) (bytes kid.val) i.val (bytes cert.val) (bytes stored.val)).run = some (.ok (⟨ρ, x, k⟩, t)) ∧ IsStore s.inner ρ x k ∧
    ∀ h X deal (set : Slice Usize) y, let Γ := coded ρ h (scaleOf ρ) X deal
      key.bound.Store.key s set = .ok (.Ok y) → (bytes desc.val).head? = some (byte y.form) ∧ y.build = bd ∧
        bytes y.inner.val.group.val.did.val = didOf (bytes desc.val) ∧
        ∃ (S : Place Γ ↪o Party Γ) (j : Place Γ), nats set.val = ofFn (S · |>.val) ∧ S j = k.i ∧
          let K := signerOf (Γ := Γ) k (Fips204.real.h x.pk 64) S.toEmbedding j
          let sp (n : ℕ) := let z := k.part ((Γ.actives n).map S.toEmbedding); shapeOf ρ (Scores.scaledRest (scaleOf ρ) z) z.kappa
          ∃ O₀ T live, let O := own O₀ ρ T sp (Fips204.toMat (matrix x.rho))
            (∀ tr b n p, ∀ w ∈ O₀.twist tr b n p, w.shift.val < 2 ^ 32 ∧ IsRotation w.rotation (T w)) ∧ IsKey y.inner.val K ∧ Meets y.inner.val K O live ∧
            Late.Meets y.inner.val O (Late.ownDraws ρ T sp (Fips204.toMat (matrix x.rho)))

end Refine.Pingo
