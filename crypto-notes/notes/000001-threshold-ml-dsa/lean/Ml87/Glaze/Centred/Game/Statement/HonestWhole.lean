import Ml87.Glaze.Centred.Game.Statement.HonestPool
import Ml87.Glaze.Centred.Game.Statement.Extract
import Ml87.Glaze.Centred.Game.Statement.Controls
-- A copy of `Glaze.Centred.Game.Statement.HonestWhole` at the constants of ML-DSA-87.
/-! # Glaze with its pool and its argument: the honest run

The coordinator of `Statement/HonestPool` now also hands the openings that came with Prove on with Answer. An honest opening checks unless the
proof of work ran out of tries. So the run has the distribution of the plain experiment up to that chance, once for each member and block
(`Runs₃`). No rate of signing is shown in numbers, so `Signs₃` says apart that a signature comes with a positive chance. -/
noncomputable section
namespace Glaze.Game
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} (J : Job Γ)

/-- The acts of the coordinator over the board, with the openings of the last round. -/
def opened : (x : Act (scheme₂ Γ)) → (Party Γ.ρ → Option Opening) → Prog (Act (scheme₃ Γ)) Act.Ans (x.Ans × (Party Γ.ρ → Option Opening))
  | .oracle (.inl x), m => (·, m) <$> call (Q := Act (scheme₃ Γ)) (.oracle (.inl x))
  | .oracle (.inr z), m => (·, m) <$> call (Q := Act (scheme₃ Γ)) (.oracle (.inr (.inl z)))
  | .net x, m => if h : x matches .make .. | .take .. then (·, m) <$> call (Q := Act (scheme₃ Γ)) (.net ⟨x, h⟩) else pure ((), m)
  | .round x, m => (fun y => (fun i => (y i).map (·.1), fun i => (y i).bind (·.2))) <$>
      call (Q := Act (scheme₃ Γ)) (.round (x.map id (·, m)))
/-- The honest network. -/
def Job.network₃ (last : Party Γ.ρ) : Adversary (scheme₃ Γ) (Option Sig) :=
  carrying J.S fun pub => Prod.fst <$> (J.lead₂ (step := step₂) pub last).run.serve opened fun _ => none

/-- **The verifier accepts what Combine returns**, on random oracles and on each fixed table. -/
def Correct₃ : Prop := ∀ (Γ : Setting) Qa Qs Qr C (J : Job Γ) last,
  let P E := (model₃ Γ Qa Qs Qr).adv E C (returns J.M fun ok _ => ¬ ok) (J.network₃ last) = 0
  P (world₃ Γ).env ∧ ∀ g, P (.fixed g)
/-- Whatever answers the rounds and the calls of the resource, the verifier accepts each signature that `K` returns. -/
def Accepted {O : Type} {RO : O → Type} {𝒮 : Scheme (types Γ) O RO} (K : Public × Pair → Prog (Act 𝒮) Act.Ans (Option Sig)) : Prop :=
  ∀ g pub (σ : Type) (reply : (x : Act 𝒮) → σ → PMF (x.Ans × σ)) s, (∀ y s, reply (.oracle y) s = pure (g y, s)) →
    ∀ r ∈ (lawWith reply (K pub) s).support, ∀ x ∈ r.1, fixed g (𝒮.verify pub pub.1.pk J.M x) = pure True
/-- **The three coordinators are correct for all replies.** -/
def AnyReplies : Prop := ∀ (Γ : Setting) (J : Job Γ) last, Accepted J (fun pub => (J.lead pub).run) ∧
  Accepted J (fun pub => (J.lead₂ (step := step₂) pub last).run) ∧
  Accepted J fun pub => Prod.fst <$> (J.lead₂ (step := step₂) pub last).run.serve opened fun _ => none
/-- **The honest run is the plain experiment**, up to `2⁻³⁶⁹` for each member and block. -/
def Runs₃ : Prop := ∀ (Γ : Setting) Qa Qs Qr C (J : Job Γ) last, Γ.ρ ∈ rows → Γ.Δ.OnRows → Γ.R.Tame → J.Fits Qa Qs → #J.S ≤ Qr → last ∈ J.S → last ∉ C →
  statDist ((world₃ Γ).env.law ((fun r => (r.2.log.pub.1, r.1)) <$> (model₃ Γ Qa Qs Qr).play C (J.network₃ last)))
    ((world Γ).env.law J.plain) ≤ #J.S * J.B.blocks * 2⁻¹ ^ 369
/-- The chance of a valid signature under a key that meets `P`. -/
def Job.signs₃ (Qa Qs Qr : ℕ) (C : Finset (Party Γ.ρ)) (last : Party Γ.ρ) (P : Public → Prop := fun _ => True) : ℝ :=
  (model₃ Γ Qa Qs Qr).adv (world₃ Γ).env C (returns J.M fun ok k => ok ∧ P k) (J.network₃ last)
/-- **The whole protocol signs**, with the printed rotation, each sound dealer and all rules, under each good key. -/
def Signs₃ : Prop := ∀ (Γ : Setting) Qa Qs Qr C (J : Job Γ) last r, Γ.ρ ∈ rows → Γ.Δ.OnRows → Γ.R = .spec → Γ.Δ.Sound r → J.Fits Qa Qs → 0 < J.B.blocks →
  #J.S ≤ Qr → last ∈ J.S → last ∉ C → ∀ a : Rho × Mat, Smoothing.Even (2⁻¹ ^ 110) (√32 * 941) 941 a.2 →
  ∀ d ∈ (given (deal Γ.ρ) Γ.Δ.pass).support, 0 < J.signs₃ Qa Qs Qr C last (· = (a, image a.2 d.secret))

/-! ## Control: no check of the approval -/
/-- The state of a party that takes `M` as approved in the run. -/
def approving (run : ℕ) (M : Bytes) (s : (scheme₃ Γ).State) : (scheme₃ Γ).State :=
  (((s.1.1.1, { s.1.1.2.1 with approved := update s.1.1.2.1.approved run (some M) }, s.1.1.2.2), s.1.2), s.2)
/-- The scheme in which each input names a message, and a party takes it as approved. -/
abbrev lax₃ (Γ : Setting) : Scheme (types Γ) (Bytes ⊕ (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ) (Hashes₃ Γ) :=
  { scheme₃ Γ with
    In := (scheme₃ Γ).In × Bytes
    step i run x u s := match x with
      | .inl t => (scheme₃ Γ).step i run (.inl t) u s
      | .inr (x, M) => (scheme₃ Γ).step i run (.inr x) u (approving run M s) }
/-- The honest coordinator, which now skips the approval and names the message itself. -/
def Job.unasked₃ (last : Party Γ.ρ) : Adversary (lax₃ Γ) (Option Sig) := carrying J.S fun pub =>
  (Prod.fst <$> (J.lead₂ (step := step₂) pub last).run.serve opened fun _ => none).via fun
    | .oracle x => call (Q := Act (lax₃ Γ)) (.oracle x)
    | .net x => call (Q := Act (lax₃ Γ)) (.net x)
    | .round (.inl _) => pure fun _ => some (.inner .done, none)
    | .round (.inr x) => call (Q := Act (lax₃ Γ)) (.round (.inr (x, J.M)))
/-- **The approval must be checked.** Without the check, the network forges at least as often as the honest network signs. -/
def LaxForged₃ : Prop := ∀ (Γ : Setting) Qa Qs Qr C (J : Job Γ) last, J.Fits Qa Qs → #J.S ≤ Qr → #C < Γ.ρ.T →
  let M : Model (lax₃ Γ) := .static fun c => c.T - 1
  J.signs₃ Qa Qs Qr C last ≤ M.adv (world₃ Γ).env C (M.unapproved 0) (forging J.M (J.unasked₃ last))

end Glaze.Game
