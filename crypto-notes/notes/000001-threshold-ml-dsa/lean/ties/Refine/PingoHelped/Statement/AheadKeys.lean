import Refine.PingoHelped.Statement.AheadCalls
import Refine.PingoHelped.Statement.AheadDesk
import Refine.PingoHelped.Statement.Whole
/-! # Helpers ahead on a key and a group that the code gives -/
noncomputable section
namespace Refine.PingoHelped.Ahead
open Aeneas Aeneas.Std Rust glaze_helped
open _root_.Pingo
open Refine.Pingo (Obeys Proposes Matrices Prompt Words64 Counts matrix flat)
open Fips204 (real ml65 expandA pkDecode verify verifyMu)
open Mldsa (used)

/-- On a row of Table 1 of specs/glaze-helped.md, the online form, a key that Store::key gives on a store that load gives holds the digest of the description and
meets the premise of Refines on keys, and some calls outside meet both premises on calls. -/
def Loaded : Prop := ∀ [X : pingo.Keys] [Nonempty Scores.KeptWords] C, Obeys C → Proposes → Matrices → Prompt → Words64 →
  ∀ (desc stored cert : Slice U8) filed s, keygen.load desc filed stored cert = .ok (.Ok s) → ∃ y k, IsStore s y k ∧
    ∀ Γ : Family, Counts Γ.places → k.x.row = Γ.row → k.x.line ∈ online → ∀ (set active : Slice Usize) z,
      key.Store.key s set active = .ok (.Ok z) → bytes z.group.val.did.val = Refine.Pingo.didOf (bytes desc.val) ∧
        ∃ K : Signer Γ, IsKey z K ∧ K.kid = k.kid ∧
        ∃ O live, @Meets { toPingo := X.toExt } z O live ∧ Brief O live

/-- On such a row, a coordinator that new gives on a group that verify gives meets the premises of Coordinates on coordinator, steering and
group, for the B of Coordinates. What Algorithm 8 accepts from the mu of a context and message, Algorithm 3 accepts on them. -/
def Desks : Prop := ∀ [pingo.Keys] C, Obeys C → Words64 → ∀ (desc record cert : Slice U8) kid (g : alloc.sync.Arc key.Group),
  keygen.verify desc kid record cert = .ok (.Ok g.val) → ∃ x y, IsRecord g.val x y ∧ (x.line ∈ online →
    ∀ (Γ : Family) τ π counts B set signers (s : ahead.Shape) co out, Counts Γ.places → x.row = Γ.row → Opens B →
      ahead.coordinator.Coordinator.new g set signers s = .ok (.Ok (co, out)) → ∃ (K : Signer Γ) (D : Desk τ) (steer : _), co.group = g ∧
        IsDesk B co ⟨K, τ, π, counts, ⟨s.coin, s.series.val, s.blocks.val, s.attempts.val⟩⟩ D ∧
        (Picks g.val steer ∧ ∀ mu l, ∀ c ∈ steer mu l, ∀ v ∈ c.c.val, |v.val| ≤ 1) ∧
        Verifies g.val (matrix y.rho) (flat g.val.fraction.val) ∧ let pk := bytes g.val.public.pk.val
        (matrix y.rho ∈ expandA ml65 real used (pkDecode ml65 pk).1 ↔ (expandA ml65 real used y.rho).isSome) ∧
        ∀ ctx msg σ, ∀ mu ∈ muOf K.tr ctx msg, verifyMu ml65 real used pk mu σ = some true → verify ml65 real used pk msg σ ctx = some (some true))

end Refine.PingoHelped.Ahead
