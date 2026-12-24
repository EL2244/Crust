import Refine.PingoHelped.Statement.Keys
/-! # From verify to the coordinator

A verify of ML-DSA-87 that accepts all meets Obeys, so the certificate gives this claim nothing. -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical glaze_helped
open pingo (Keys)
open _root_.Pingo
open Refine.Pingo (Obeys Words64 Counts matrix flat)
open Fips204 (expandA pkDecode verifyMu verify ml65 real)
open Mldsa (used)
open coordinator (Coordinator)
open List (ofFn)

/-- Each row has a family with the places 1, 2 and so on. -/
def Families : Prop := ∀ r ∈ rows, ∃ Γ : Family, Γ.row = r ∧ Counts Γ.places

/-- A group that verify gives is that of the text, with the kid that verify was given, and a coordinator that new gives on it meets the premises of Pools, Blocks and
Combines, at the matrix of the record's seed, which ExpandA gives just where it ends on the seed. What Algorithm 8 accepts from the mu of a
context and message, Algorithm 3 accepts on them. -/
def Desks : Prop := ∀ [Keys] C, Obeys C → Words64 → ∀ (desc record cert : Slice U8) kid (g : alloc.sync.Arc key.Group),
  keygen.verify desc kid record cert = .ok (.Ok g.val) → ∃ x y t,
    (verified C (bytes desc.val) (bytes record.val) (bytes cert.val) []).run = some (.ok ((x, y), t)) ∧ IsRecord g.val x y ∧ g.val.kid = kid ∧
    ∀ (Γ : Family) set active ℓ co out, Counts Γ.places → x.row = Γ.row → coordinator.Coordinator.new g set active ℓ = .ok (.Ok (co, out)) →
      ∃ (K : Signer Γ) (D : Desk) (steer : _), co.group = g ∧ IsDesk co K D ∧ Picks co.group.val steer ∧
        Verifies co.group.val (matrix y.rho) (flat co.group.val.fraction.val) ∧ let pk := bytes co.group.val.public.pk.val
        (matrix y.rho ∈ expandA ml65 real used (pkDecode ml65 pk).1 ↔ (expandA ml65 real used y.rho).isSome) ∧
        ∀ ctx msg σ, ∀ mu ∈ muOf K.tr ctx msg, verifyMu ml65 real used pk mu σ = some true → verify ml65 real used pk msg σ ctx = some (some true)

/-- So a coordinator on this group that holds its coins gives only signatures that Algorithm 3 accepts on the context and message of
reveal, whatever revealed, scored and proved were given and returned, if ExpandA ends on the seed. -/
def Accepted : Prop := ∀ [Keys] C, Obeys C → Words64 → ∀ (desc record cert : Slice U8) kid (g : alloc.sync.Arc key.Group) x y t,
  keygen.verify desc kid record cert = .ok (.Ok g.val) → (verified C (bytes desc.val) (bytes record.val) (bytes cert.val) []).run = some (.ok ((x, y), t)) →
  x.line ∈ online → (expandA ml65 real used y.rho).isSome → ∀ (Γ : Family) co (K : Signer Γ) D c z, co.group = g → IsDesk co K D →
  D.coins.length = K.blocks * K.size → IsSummed K c z → ∀ V ctx msg s out x₁ r₁ s₁ x₂ r₂ s₂ x₃ r₃ s₃ x₄ σ,
  Coordinator.reveal co c V ctx msg = .ok (.Ok (s, out)) → Coordinator.revealed co s x₁ = .ok (r₁, s₁) →
  Coordinator.scored co s₁ x₂ = .ok (r₂, s₂) → Coordinator.proved co s₂ x₃ = .ok (r₃, s₃) → Coordinator.answered co s₃ x₄ = .ok (.Ok (some σ)) →
  verify ml65 real used y.pk (bytes msg.val) (Glaze.text σ) (bytes ctx.val) = some (some true)

end Refine.PingoHelped
