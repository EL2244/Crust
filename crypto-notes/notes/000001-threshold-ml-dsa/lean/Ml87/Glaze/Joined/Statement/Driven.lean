import Ml87.Glaze.Joined.Statement.Played
import Ml87.Glaze.Joined.Statement.Driver
-- A copy of `Glaze.Joined.Statement.Driven` at the constants of ML-DSA-87.
/-! # The joined form: the top game can be played on the engine

The honest network of `Statement/Played`, with a driver for its session (`Statement/Driver`). The members install a file under a kept pass, the driver runs the session up to List, the coordinator leads the pool,
the driver ends the final check, and the blocks follow. A signature comes with a positive chance in the game of `Statement/Secure`, with no corrupt party. No rate is shown, and the event names no key, so it also includes the runs in which no deal passes and the key is zero. -/
noncomputable section
namespace Glaze.Game.Joined
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} {S : Session Γ} (D : S.Driver) (J : Job Γ)

/-- A coordinator that also calls the session and reads its replies. -/
abbrev Driving (S : Session Γ) := Prog (Act (scheme₇ (argued Γ S)) ⊕ S.Net) (Two Act.Ans S.Reply)
def acting (x : Act (scheme₇ (argued Γ S))) : Driving S x.Ans := call (R := Two Act.Ans S.Reply) (.inl x)
/-- The acts of the coordinator of `Statement/Runs` under the name `sn`. The driver takes the place of the call that makes the session, and it runs again before the last step of the pool. -/
def onSession (sn : Sn) : (x : Act (scheme₃ Γ (early Γ))) → Driving S x.Ans :=
  let net (p : Prog S.Net S.Reply Unit) : Driving S Unit := p.via fun y => call (R := Two Act.Ans S.Reply) (.inr y)
  fun
  | .oracle z => acting (.oracle (.inl z))
  | .net _ => net (D.before J.id J.S J.B.bare)
  | .round x => do
    if x matches .inr (.ready _, _) then net (D.after J.id J.S J.B.bare)
    (fun y i => (y i).bind fun | .inner o => some o | _ => none) <$> acting (.round (x.map id fun | (.list id T B, _) => .request id T B.blocks sn | y => .other y))
/-- The honest network. The game answers each call of the network to the session, so the value in place of a missing reply is not read. -/
def driving (kept : Dig) (last : Party Γ.ρ) : Adversary (scheme₇ (argued Γ S)) (Option Sig) := fun x =>
  let lead : Driving S (Option Sig) := do
    let y ← acting (.round (.inr (.install J.B.row J.B.file (some kept))))
    let some (.installed (some sn)) := y last | pure none
    let J : Job Γ := { J with B := { J.B with name := sn.2 } }
    (J.lead₃ last x.1).via (onSession D J sn)
  Prod.fst <$> lead.serve (fun
    | .inl a, st => carry ((scheme₇ (argued Γ S)).step · 0) J.S a st
    | .inr y, st => (fun r => (r.getD (S.net (fun _ => False) y S.start.support_nonempty.some).support_nonempty.some.1, st)) <$>
        call (Q := Move (scheme₇ (argued Γ S))) (.ideal none (.inl y))) x.2
/-- The chance of a valid signature in the game with the seeded dealer. -/
def drivenSigns (oneKey : Bool) (d Qa Qs : ℕ) (kept : Dig) (last : Party Γ.ρ) : ℝ := let M : Model (protocol Γ S oneKey d) := sameModel (model₇ (argued Γ S) Qa Qs)
  (Env.random (laws₇ (argued Γ S))).Pr (aside Ora₄.law (M.game ∅ (returns J.M fun ok _ => ok) (seeding (driving D J kept last))))
/-- **The protocol signs over each session that a driver plays.** -/
def SignsDriven : Prop := ∀ (Γ : Setting) (S : Session Γ) (D : S.Driver) oneKey d Qa Qs kept (J : Job Γ) last R, 0 < d → Γ.OnLines → Γ.R = .spec → Γ.Sound R → J.B.file.length = 619072 →
  J.Fits Qa Qs → 0 < J.B.blocks → last ∈ J.S → (∀ name, D.Plays J.id J.S { J.B with name }.bare) → 0 < drivenSigns D J oneKey d Qa Qs kept last
/-- **The protocol signs on the engine**, on each listed row and for each pool within the caps of the layout. -/
def OnEngine.Signs : Prop := ∀ (Γ : Setting) r oneKey d Qa Qs kept (J : Job Γ) last R, 0 < d → Γ.OnLines → Γ.R = .spec → Γ.Sound R → J.B.file.length = 619072 →
  J.Fits Qa Qs → 0 < J.B.blocks → last ∈ J.S → Γ.ρ.N ≤ r → J.B.row < 256 → (OnEngine.request J.B).Accepted → 0 < drivenSigns (OnEngine.driver Γ ∅ r) J oneKey d Qa Qs kept last

end Glaze.Game.Joined
