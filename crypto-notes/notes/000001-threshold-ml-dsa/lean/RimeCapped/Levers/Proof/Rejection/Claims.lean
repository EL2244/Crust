import RimeCapped.Levers.Proof.Rejection.Engine
/-! # The steps from the core to the simulator -/
noncomputable section
namespace RimeCapped.Levers.Reject
open Classical Finset Function Real Common Levers.Row RimeCapped.Reject
open scoped ENNReal
variable {ρ : Row}

/-! ## One engine hides more than another -/
/-- What the law of a hidden value may read of the public record. -/
inductive View (ρ : Row)
  | fresh (l : ρ.Low) | refined (l : ρ.Low) (I : ρ.Places) (keep : Bool) | aimed (I : ρ.Places) (w : Vec 6 Fq)
  | flagged (I : ρ.Places) (w : Vec 6 Fq) (c : Challenge)
/-- post gives the law of the hidden value of E, given the record and the hidden value of E', on the values that Ok allows. -/
structure Refines (E E' : Engine ρ) (post : View ρ → E'.H → PMF E.H) (Ok : View ρ → E'.H → Prop) : Prop where
  draw : E.draw = E'.draw.bind fun r => (post (.fresh r.1) r.2).map (r.1, ·)
  drawOk : ∀ r ∈ E'.draw.support, Ok (.fresh r.1) r.2
  refine : ∀ l I h, Ok (.fresh l) h →
    (post (.fresh l) h).bind (E.refine l I) = (E'.refine l I h).bind fun r => (post (.refined l I r.1) r.2).map (r.1, ·)
  refineOk : ∀ l I h, Ok (.fresh l) h → ∀ r ∈ (E'.refine l I h).support, Ok (.refined l I r.1) r.2
  shownFresh : ∀ l h, Ok (.fresh l) h → (post (.fresh l) h).bind (E.shown l none) = E'.shown l none h
  shownDropped : ∀ l I h, Ok (.refined l I false) h → (post (.refined l I false) h).bind (E.shown l (some I)) = E'.shown l (some I) h
  reveal : ∀ l I s h, Ok (.refined l I true) h → (post (.refined l I true) h).bind (E.reveal l I s) =
    (E'.reveal l I s h).bind fun r => (post (.aimed I (point r.1 + modq r.2.1)) r.2.2.2).map (r.1, r.2.1, r.2.2.1, ·)
  revealOk : ∀ l I s h, Ok (.refined l I true) h → ∀ r ∈ (E'.reveal l I s h).support, Ok (.aimed I (point r.1 + modq r.2.1)) r.2.2.2
  flag : ∀ I w c h, Ok (.aimed I w) h → (post (.aimed I w) h).bind (E.flag I w c) =
    (E'.flag I w c h).bind fun r => r.elim (.pure none) fun h' => (post (.flagged I w c) h').map some
  flagOk : ∀ I w c h, Ok (.aimed I w) h → ∀ h', some h' ∈ (E'.flag I w c h).support → Ok (.flagged I w c) h'
  release : ∀ I w c h, Ok (.flagged I w c) h → (post (.flagged I w c) h).bind (E.release I w c) = E'.release I w c h
/-- Then both engines give one law of result and common state. -/
def Hides : Prop := ∀ ρ κ A g x (E E' : Engine ρ) post Ok, Refines E E' post Ok → ∀ φ B, value κ A g x E φ B = value κ A g x E' φ B

/-! ## The two ends -/
/-- The core lies below the signer's engine, where a lost game counts as won. -/
def FromCore : Prop := ∀ ρ κ, Fit ρ κ → ∀ (a : Rho × Mat) g x (Λ : Laws ρ), Λ.rank = unif _ → ∀ w B, law (Core.run Λ w a x B) (preload g) True ≤
  value κ a.2 g x (signer a.2 x Λ) (fun o t => if t.lost then 1 else win w a o t) B
/-- The ideal engine that arms by tries lies below the simulator on the late box. -/
def ToSim : Prop := ∀ ρ κ, Fit ρ κ → ∀ (a : Rho × Mat) g x w (B : Core.Player ρ),
  value κ a.2 g x (early a.2 g x (tries (seeking ρ g) (2 ^ 19))) (fun o t => if t.lost then 0 else win w a o t) B ≤ law (ideal w a x (image a.2 (whole x)) B) (preload g) True
/-- The nonce of the signer is read in steps, and the coins of the ideal engine may be tossed late. -/
def Steps : Prop := ∀ ρ κ, Fit ρ κ → ∀ A, Good ρ κ A → ∀ x (D : Draws ρ),
  ∃ post Ok, Refines (signer A x D.exact) (exactReads A x D.laws.accept).engine post Ok
def Coins : Prop := ∀ ρ κ, Fit ρ κ → ∀ A g x, Even ρ g →
  ∃ post Ok, Refines (early (ρ := ρ) A g x ((fitLaw ρ (chal g)).map some)) (idealReads A x).engine post Ok
/-- A search for a fit value that may fail, in place of an exact draw. -/
def Tried : Prop := ∀ ρ κ, Fit ρ κ → ∀ A g x, Even ρ g → ∀ (B : Core.Player ρ) φ, (∀ o t, φ o t ≤ 1) →
  value κ A g x (early A g x ((fitLaw ρ (chal g)).map some)) φ B ≤
    value κ A g x (early A g x (tries (seeking ρ g) (2 ^ 19))) φ B + .ofReal (stopTerm ρ)

/-! ## Sets and challenges -/
/-- An offset meets (C4) and gives the set I with a chance of at most p_ok over the number of sets. -/
def Offers : Prop := ∀ (ρ : Row) (base : Core.Base ρ) (G : ρ.Places → ℝ≥0∞),
  mean (unif ρ.Index) (fun k => mean (unif ρ.Keys) fun keys => ∑ e, (offer base.offsets (low k + base.low) keys e).elim 0 fun v => G v.2) ≤
    .ofReal (offers ρ) * ((∑ I, G I) / Fintype.card (ρ.Places))
/-- The chance of a long shift, and the mean of ψ, over a fit challenge. -/
def longRate (g : Seed → Out) (x : Pair) (I : ρ.Places) : ℝ≥0∞ := 
  mean (fitLaw ρ (chal g)) fun o => ind (ρ.Over x (ρ.level ρ.Z) (I, chal g o - ρ.fixed))
def psiMean (κ : Choice) (g : Seed → Out) (x : Pair) (I : ρ.Places) : ℝ≥0∞ := mean (fitLaw ρ (chal g)) fun o =>
  let c := chal g o - ρ.fixed
  if ρ.admits I c ∧ nu I c (real x) ≤ ρ.level ρ.Z then .ofReal (κ.psi ρ.M (nu I c (real x))) else 0
/-- The bracket in Λ. -/
def bracket (ρ : Row) (κ : Choice) : ℝ :=
  κ.psi ρ.M (ρ.level 0) + ∑ z ∈ range ρ.Z, κ.p z * (κ.psi ρ.M (ρ.level (z + 1)) - κ.psi ρ.M (ρ.level z))
/-- Their means over a uniform set, on an even table and a good key. -/
def Levels : Prop := ∀ ρ κ, Fit ρ κ → ∀ g x, Even ρ g → GoodKey ρ κ x →
  (∑ I, longRate (ρ := ρ) g x I) / Fintype.card (ρ.Places) ≤ .ofReal ((1 + 1 / 2 ^ 72) * topRate ρ) ∧
  (∑ I, psiMean (ρ := ρ) κ g x I) / Fintype.card (ρ.Places) ≤ .ofReal ((1 + 1 / 2 ^ 72) * bracket ρ κ) ∧ 0 ≤ bracket ρ κ

/-! ## The two aborts, the step to ideal readings, and the moment of the charge -/
def OldBound : Prop := ∀ ρ κ, Fit ρ κ → ∀ A, Good ρ κ A → ∀ g x accept (B : Core.Player ρ) n, Law.Calls Core.Call.isHash B n →
  value κ A g x (exactReads A x accept).engine (fun _ t => ind t.old) B ≤ .ofReal (oldTerm ρ κ n)
def LongBound : Prop := ∀ ρ κ, Fit ρ κ → ∀ A, Good ρ κ A → ∀ g x, Even ρ g → GoodKey ρ κ x → ∀ accept (B : Core.Player ρ),
  value κ A g x (exactReads A x accept).engine (fun _ t => ind t.long) B ≤ .ofReal (overTerm ρ)
def Moment : Prop := ∀ ρ κ, Fit ρ κ → ∀ A g x, Even ρ g → GoodKey ρ κ x → ∀ B : Core.Player ρ,
  value κ A g x (idealReads A x).engine (fun _ t => .ofReal (exp (κ.R * t.spent))) B ≤ .ofReal (exp (κ.R * loss ρ κ))
def Priced : Prop := ∀ ρ κ, Fit ρ κ → ∀ A, Good ρ κ A → ∀ g x accept, Accepts κ.d0 accept → ∀ (B : Core.Player ρ) φ, (∀ o t, φ o t ≤ 1) →
  value κ A g x (exactReads A x accept).engine φ B ≤
    value κ A g x (idealReads A x).engine (fun _ t => .ofReal (exp ((κ.R - 1) * t.spent))) B ^ (1 / ((κ.R - 1) * κ.a)) *
      value κ A g x (idealReads A x).engine φ B ^ (1 - 1 / κ.a0)
end RimeCapped.Levers.Reject
