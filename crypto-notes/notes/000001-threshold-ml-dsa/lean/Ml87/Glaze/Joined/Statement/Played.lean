import Ml87.Glaze.Joined.Statement.Runs
-- A copy of `Glaze.Joined.Statement.Played` at the constants of ML-DSA-87.
/-! # The joined form: the top game can be played and won

An honest network signs in the game of `Statement/Dealt` with the dealer that reads seeds, over the ideal session (`SignsDealt`). No rate is shown, and the event names no key, so it also includes the runs in which no deal passes and the key is zero. In the protocol with its argument, a network forges as often
as the honest one signs if the parties do not check the approval (`LaxForged₃`). -/
noncomputable section
namespace Glaze.Game.Joined
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} {O α : Type} {RO : O → Type} {𝒮 : Scheme (types Γ) O RO} {B : Begins 𝒮} {oneKey : Bool} {d : ℕ}

/-- The same network beside the dealer that reads seeds. It reads no seed and calls no oracle of the deal. -/
def seeding (A : Adversary 𝒮 α) : Adversary (B.seeded oneKey d) α := fun (pub, st) =>
  let move (x : Move (B.seeded oneKey d)) : Prog (Move (B.seeded oneKey d)) Move.Reply x.Reply := call x
  (A (pub, fun i => (st i).map (·.1))).via fun
    | .oracle z => move (.oracle (.inl z)) | .step i run x => move (.step i run x) | .ideal c x => move (.ideal c x) | .corrupt _ => pure none
/-- **The protocol signs under the seeded dealer**, with a positive chance, on each listed row and under each string of the right length with a kept pass. -/
def SignsDealt : Prop := ∀ (Γ : Setting) oneKey d Qa Qs C kept (J : Job Γ) last R, 0 < d → Γ.OnLines → Γ.R = .spec → Γ.Sound R → J.B.file.length = 619072 → J.Fits Qa Qs → 0 < J.B.blocks →
  last ∈ J.S → last ∉ C → let P := argued Γ (early Γ); let M : Model (protocol Γ (early Γ) oneKey d) := sameModel (model₇ P Qa Qs)
  0 < (Env.random (laws₇ P)).Pr (aside Ora₄.law (M.game C (returns J.M fun ok _ => ok) (seeding (installing J kept last))))

/-- The scheme in which each input names a message, and a party takes it as approved. -/
abbrev lax₃ (Γ : Setting) : Scheme (types Γ) (Bytes ⊕ (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ) (Hashes₃ Γ) :=
  { scheme₃ Γ (early Γ) with
    In := In₃ Γ × Bytes
    step i run x u s := match x with
      | .inl t => (scheme₃ Γ (early Γ)).step i run (.inl t) u s
      | .inr (x, M) => (scheme₃ Γ (early Γ)).step i run (.inr x) u (((s.1.1.1, { s.1.1.2.1 with approved := fun _ => some M }, s.1.1.2.2), s.1.2), s.2) }
/-- The honest coordinator, which now skips the approval and names the message itself. -/
def Job.unasked₃ (J : Job Γ) (last : Party Γ.ρ) : Adversary (lax₃ Γ) (Option Sig) := carrying J.S fun pub => (J.lead₃ last pub).via fun
  | .oracle x => call (Q := Act (lax₃ Γ)) (.oracle x)
  | .net x => call (Q := Act (lax₃ Γ)) (.net x)
  | .round (.inl _) => pure fun _ => some (.inner .done, none)
  | .round (.inr x) => call (Q := Act (lax₃ Γ)) (.round (.inr (x, J.M)))
/-- **The approval must be checked.** Without the check, the network forges at least as often as the honest network signs. -/
def LaxForged₃ : Prop := ∀ (Γ : Setting) Qa Qs C (J : Job Γ) last, J.Fits Qa Qs → #C < Γ.ρ.T → let M : Model (lax₃ Γ) := .static fun c => c.T - 1
  (model₃ Γ (early Γ) Qa Qs).adv (world₃ Γ).env C (returns J.M fun ok _ => ok) (J.network₃ last) ≤ M.adv (world₃ Γ).env C (M.unapproved 0) (forging J.M (J.unasked₃ last))

end Glaze.Game.Joined
