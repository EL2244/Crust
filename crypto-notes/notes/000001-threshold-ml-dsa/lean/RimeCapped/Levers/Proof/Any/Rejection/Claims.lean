import RimeCapped.Levers.Proof.Any.Rejection.Engine
/-! # The steps from the core to the simulator, for teams -/
noncomputable section
namespace RimeCapped.Levers.Any.Teams
open Classical Finset Function Real Common Levers.Row
open RimeCapped.Reject (chal)
open RimeCapped.Any (nearest)
open Reject (seeking)
open scoped ENNReal
variable {ρ : Row} {G : Sharing}

/-- Each plan keeps the records in order. -/
def Keeps : Prop := ∀ (G : Sharing) κ g (key : Key G) t t' c (p : Plan G c), Wf key t → p.Valid key t → p.Leads key κ g t t' → Wf key t'

/-! ## One engine hides more than another -/
/-- post gives the law of the hidden value of E, given the record and the hidden value of E', on the values that Ok allows. -/
structure Refines (E E' : Engine ρ) (post : View ρ → E'.H → PMF E.H) (Ok : View ρ → E'.H → Prop) : Prop where
  gone : ∀ h, post .gone h = .pure E.nil
  goneOk : ∀ h, Ok .gone h
  draw : E.draw = E'.draw.bind fun r => (post (.fresh r.1) r.2).map (r.1, ·)
  drawOk : ∀ r ∈ E'.draw.support, Ok (.fresh r.1) r.2
  refine : ∀ l I h, Ok (.fresh l) h →
    (post (.fresh l) h).bind (E.refine l I) = (E'.refine l I h).bind fun r => (post (.refined l I r.1) r.2).map (r.1, ·)
  refineOk : ∀ l I h, Ok (.fresh l) h → ∀ r ∈ (E'.refine l I h).support, Ok (.refined l I r.1) r.2
  shownFresh : ∀ l h, Ok (.fresh l) h → (post (.fresh l) h).bind (E.shown l none) = E'.shown l none h
  shownDropped : ∀ l I h, Ok (.refined l I false) h → (post (.refined l I false) h).bind (E.shown l (some I)) = E'.shown l (some I) h
  reveal : ∀ l I h, Ok (.refined l I true) h → (post (.refined l I true) h).bind (E.reveal l I) =
    (E'.reveal l I h).bind fun r => (post (.aimed I (point r.1 + modq r.2.1)) r.2.2).map (r.1, r.2.1, ·)
  revealOk : ∀ l I h, Ok (.refined l I true) h → ∀ r ∈ (E'.reveal l I h).support, Ok (.aimed I (point r.1 + modq r.2.1)) r.2.2
  flag : ∀ I w c x h, Ok (.aimed I w) h → (post (.aimed I w) h).bind (E.flag I w c x) =
    (E'.flag I w c x h).bind fun r => r.elim (.pure none) fun h' => (post (.flagged I w c x) h').map some
  flagOk : ∀ I w c x h, Ok (.aimed I w) h → ∀ h', some h' ∈ (E'.flag I w c x h).support → Ok (.flagged I w c x) h'
  release : ∀ I w c x h, Ok (.flagged I w c x) h → (post (.flagged I w c x) h).bind (E.release I w c x) = E'.release I w c x h
/-- Then both engines give one law of result and common state. -/
def Hides : Prop := ∀ (G : Sharing) κ A g key (E E' : Engine G.ρ) post Ok, Refines E E' post Ok →
  ∀ φ B, E.value κ A g key φ B = E'.value κ A g key φ B

/-! ## The two ends -/
/-- The win, where a lost game has the value v. -/
def final (v : ℝ≥0∞) (w : Win) (a : Rho × Mat) (o : Forgery) (t : Shared G) : ℝ≥0∞ := if t.lost then v else t.win w a o
/-- The core lies below the signer's engine, where a lost game counts as won. -/
def FromCore : Prop := ∀ G κ ℓ, Fit G κ ℓ → ∀ (a : Rho × Mat) g key (Λ : Laws G.ρ), Λ.rank = unif _ → ∀ w B,
  law (Core.run Λ w a key B) (preload g) True ≤ (signer a.2 Λ).value κ a.2 g key (final 1 w a) B
/-- The nonce of the signer is read in steps. -/
def Steps : Prop := ∀ ρ κ, Levers.Fit ρ κ → ∀ A, Good ρ κ A → ∀ D : Levers.Draws ρ,
  ∃ post Ok, Refines (signer A D.exact) (exactReads A D.laws.accept).engine post Ok
/-- The sum of a nonce and a sum of h nonces, each on its coset. -/
def Peel : Prop := ∀ ρ κ, Levers.Fit ρ κ → κ.ζ ≤ 1 / 2 → ∀ A, Good ρ κ A → ∀ h, 1 ≤ h → ∀ (I : ρ.Places) u u' w w',
  RatioLe (.ofReal κ.e1) ((onCoset 0 A u I w).bind fun y => (onCoset (ρ := ρ.summed h) 0 A u' I w').map (y + ·))
    (onCoset (ρ := ρ.summed (h + 1)) 0 A (u + u') I (w + w'))
/-- The nonces of a team are summed. -/
def Summed : Prop := ∀ G κ ℓ, Fit G κ ℓ → ∀ (a : Rho × Mat), Good G.ρ κ a.2 → ∀ g key w B,
  (idealReads a.2).engine.value κ a.2 g key (final 0 w a) B ≤ .ofReal (sumFactor κ G) * (late G).value κ a.2 g key (final 0 w a) B
/-- Arms, coins and sums may be drawn early. -/
def Coins : Prop := ∀ G κ ℓ, Fit G κ ℓ → ∀ A g key, Even G.ρ g → ∀ φ B,
  (late G).value κ A g key φ B = (early G g ((fitLaw G.ρ (chal g)).map some)).value κ A g key φ B
/-- A search for a fit value that may fail, in place of an exact draw. -/
def Tried : Prop := ∀ G κ ℓ, Fit G κ ℓ → ∀ A g key, Even G.ρ g → ∀ B φ, (∀ o t, φ o t ≤ 1) →
  (early G g ((fitLaw G.ρ (chal g)).map some)).value κ A g key φ B ≤
    (early G g (tries (seeking G.ρ g) (2 ^ 19))).value κ A g key φ B + .ofReal (stopTerm G)
/-- The game that arms by tries lies below the simulator on the late box. -/
def ToSim : Prop := ∀ G κ ℓ, Fit G κ ℓ → ∀ (a : Rho × Mat) g key w B,
  (early G g (tries (seeking G.ρ g) (2 ^ 19))).value κ a.2 g key (final 0 w a) B ≤ law (ideal w a key (image a.2 (nearest (key.piece G.C))) B) (preload g) True
/-- The rests of the honest signers sum to the hidden piece plus a known vector, and their answering shares to its rounding plus a known vector. -/
def Rests : Prop := ∀ (G : Sharing) (key : Key G) (S : Signers G), S.honest.Nonempty →
  ∑ l ∈ S.honest, key.rest l S = real (key.piece G.C) + ∑ l ∈ S.honest, key.shown.rest l S ∧
  ∑ l ∈ S.honest, key.answering l S = (nearest (key.piece G.C)).1 + ∑ l ∈ S.honest, key.shown.answering l S

/-! ## Sets and challenges -/
/-- The chance of a long shift, and the mean of ψ for h signers, over a fit challenge. -/
def longRate (g : Seed → Out) (x : Centre) (I : G.ρ.Places) : ℝ≥0∞ :=
  mean (fitLaw G.ρ (chal g)) fun o => ind (Over x (G.ρ.level G.ρ.Z) (I, chal g o - G.ρ.fixed))
def psiMean (κ : Choice) (h : ℕ) (g : Seed → Out) (x : Centre) (I : G.ρ.Places) : ℝ≥0∞ := mean (fitLaw G.ρ (chal g)) fun o => let c := chal g o - G.ρ.fixed
  if G.ρ.admits I c ∧ nu I c x ≤ G.ρ.level G.ρ.Z then .ofReal (psi G κ h (nu I c x)) else 0
/-- Their means over a uniform set, on an even table and good rests. -/
def Levels : Prop := ∀ G κ ℓ, Fit G κ ℓ → ∀ g (key : Key G), Even G.ρ g → GoodRests κ ℓ key → ∀ S : Signers G, ∀ l ∈ S.honest,
  (∑ I, longRate (G := G) g (key.rest l S) I) / Fintype.card (G.ρ.Places) ≤ .ofReal ((1 + 1 / 2 ^ 72) * (2 ^ ℓ * topRate G.ρ)) ∧
  ∀ h, 1 ≤ h → (∑ I, psiMean (G := G) κ h g (key.rest l S) I) / Fintype.card (G.ρ.Places) ≤
    .ofReal ((1 + 1 / 2 ^ 72) * (h * κ.R * bracket G κ h)) ∧ 0 ≤ bracket G κ h

/-! ## The two aborts, the step to ideal readings, and the moment of the charge -/
def OldBound : Prop := ∀ G κ ℓ, Fit G κ ℓ → ∀ A, Good G.ρ κ A → ∀ g key accept (B : Core.Player G) n, Law.Calls Core.Call.isHash B n →
  (exactReads A accept).engine.value κ A g key (fun _ t => ind t.old) B ≤ .ofReal (oldTerm κ G n)
def LongBound : Prop := ∀ G κ ℓ, Fit G κ ℓ → ∀ A, Good G.ρ κ A → ∀ g key, Even G.ρ g → GoodRests κ ℓ key → ∀ accept (B : Core.Player G),
  (exactReads A accept).engine.value κ A g key (fun _ t => ind t.long) B ≤ .ofReal (overTerm ℓ G)
def Moment : Prop := ∀ G κ ℓ, Fit G κ ℓ → ∀ A g key, Even G.ρ g → GoodRests κ ℓ key → ∀ B : Core.Player G,
  (idealReads A).engine.value κ A g key (fun _ t => .ofReal (exp (κ.R * t.spent))) B ≤ .ofReal (exp (κ.R * loss G κ))
def Priced : Prop := ∀ G κ ℓ, Fit G κ ℓ → ∀ A, Good G.ρ κ A → ∀ g key accept, Accepts κ.d0 accept → ∀ (B : Core.Player G) φ, (∀ o t, φ o t ≤ 1) →
  (exactReads A accept).engine.value κ A g key φ B ≤
    (idealReads A).engine.value κ A g key (fun _ t => .ofReal (exp ((κ.R - 1) * t.spent))) B ^ (1 / ((κ.R - 1) * κ.a)) *
      (idealReads A).engine.value κ A g key φ B ^ (1 - 1 / κ.a0)
end RimeCapped.Levers.Any.Teams
