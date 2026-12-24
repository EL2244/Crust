import Sylvanite.Spec.Code.Pw.YardOffCode
import Sylvanite.Spec.Code.Pw.Stretched
import Sylvanite.Spec.Passwords.YardArgon
/-! `Yard.Stretched` on the code. At the costs in a set `dear` the host's Argon2id is a uniform function into `digestBytes` bytes that
the adversary may call; at other costs it is any fixed function, which the adversary can know. -/
open Aeneas Aeneas.Std sylvanite_pw ENNReal

namespace Sylvanite.Impl.Pw.YardPlay
open Sylvanite.Pw Sylvanite.Pw.Yard Final Final.Model Code
open RaidPlay (winsBoth)
variable [Pw.Raid.Channel] (X : Setting) {M : Model Bytes H} (N : M.Slices)

/-- Settings, planted records and calls of Argon2id with other costs are refused. -/
noncomputable def onArgon {α} (dear : Stretch → Bool) (rates tenant)
    (win : ∀ {K St SK}, α → Raid.Site K St SK → Option (Raid.Site K St SK) → Prop) (F : ∀ a, HardOut a) (O : Bytes → Block) :=
  let Y := X.argon dear F
  let c := (onYardOff Y rates tenant win O).exposed ((Y.coins O).ans Y.hard)
  { c with small := fun q => c.small q ∧ fine dear q }

/-- The verdicts of `guessingOff` and `forgingOff`. -/
noncomputable def onGuessingArgon (dear rates tenant g p) := onArgon X dear rates tenant fun (x : Bytes) b f =>
  b.pw.map Prod.snd = some x ∧ b.Fair true g (g + 1) p ∧ f = none
noncomputable def onForgingArgon (dear rates tenant g p) :=
  onArgon X dear rates tenant fun (_ : Unit) _ f => ∃ b ∈ f, b.Fair true g g p

variable (o : Oprf M (Option Bool)) (work : Budget → ℕ) (μ δ : ℕ → ℕ → ℝ≥0∞) (β : Budget → ℝ≥0∞)
  (thief : ∀ {α}, Bytes → Adv M (Option Bool) (Op ⊕ Arg) (SumR Op.Ans fun _ => Bytes) α →
    Adv M (Option Bool) (Raid.Op ⊕ Arg) (SumR Raid.Op.Ans fun _ => Bytes) α)

/-- `Yard.Stretched` on the code, for any set of costs and tenants below 2^20 bytes. The clipped adversary does not depend on `F` or `O`. -/
structure StretchedOnCode : Prop where
  covers : ∀ α dear rates tenant (win : ∀ {K St SK}, α → Raid.Site K St SK → Option (Raid.Site K St SK) → Prop) A b m k T F O,
    Spends A b m k → o.fits (Op.weights.count (b.playing m)) (Op.weights.extra (b.playing m)) T →
    let A := thief tenant ((onArgon X dear rates tenant win F O).clip A)
    o.Covers Raid.Op.weights.stretched (b.playing m) T A ∧ Raid.Stretching A (k + b.own)
  guessing : ∀ dear rates (tenant : Bytes) g p A b m k T F O, tenant.length < 2 ^ 20 → Spends A b m k →
    let b := b.playing m
    let w := work (b.playing (k + b.own))
    let c := onGuessingArgon X dear rates tenant g p
    o.fits (Op.weights.count b) (Op.weights.extra b) T →
    winsBoth N c A ≤ p + μ (g + 1) w + o.at' Raid.Op.weights.stretched b T
      (Raid.guessing X.shapes (ratesV rates) true g p).stretched (thief tenant ((c F O).clip A)) + δ b.calls w + β b
  forging : ∀ dear rates (tenant : Bytes) g p A b m k T F O, tenant.length < 2 ^ 20 → Spends A b m k →
    let b := b.playing m
    let w := work (b.playing (k + b.own))
    let c := onForgingArgon X dear rates tenant g p
    o.fits (Op.weights.count b) (Op.weights.extra b) T →
    winsBoth N c A ≤ p + μ g w + o.at' Raid.Op.weights.stretched b T
      (Raid.forging X.shapes (ratesV rates) true g p).stretched (thief tenant ((c F O).clip A)) + δ b.calls w + β b

end Sylvanite.Impl.Pw.YardPlay
