import Sylvanite.Spec.Seeded
import Sylvanite.Spec.Bridge
/-!
The games over one random oracle on strings. Honest parties read their typed hashes from it
through the bridge `β`; the adversary may ask any string.
-/
open ENNReal
namespace Sylvanite.Seeding
open Suite Bridge
variable {S : Suite} {Z : Seeding S} {Bq A : Type} [Fintype A] [Nonempty A] [DecidableEq Bq]
  (β : Bridge Bq A Z.Q Z.R)

/-- String queries go to the oracle; all others to the honest party `g`. -/
noncomputable def onStrings {X σ : Type} {RX : X → Type} (g : ∀ q, σ → Z.M (RX q × σ)) :
    ∀ q : Bq ⊕ X, σ → Comp Bq (RB Bq A) (SumR (RB Bq A) RX q × σ)
  | .inl b, s => (·, s) <$> Comp.ask (R := RB Bq A) b
  | .inr q, s => (g q s).subst β.read

abbrev ByteOmuAdv (Z : Seeding S) (Bq A : Type) := PubKey S.H → S.pk.Proof →
  Comp (Bq ⊕ (S.OQ ⊕ Z.XQ)) (SumR (RB Bq A) (SumR S.OR Z.XR)) S.Forgery

open Classical in
noncomputable def byteOmuGame (Adv : ByteOmuAdv Z Bq A) : Comp Bq (RB Bq A) Bool := do
  let seed ← Comp.coin (PMF.uniformOfFintype Z.Sd)
  let some (_, sk) ← (Z.keyGen seed).subst β.read | pure false
  let (fg, n) ← (Adv sk.pk sk.π).sim (onStrings β (Z.omuOracle sk)) fun _ => 0
  if S.OneMore n fg then
    (Z.lift (allC (fg.2.map fun io =>
      (fun o => decide (o = some io.2)) <$> S.direct sk fg.1 io.1))).subst β.read
  else pure false

noncomputable def byteOmuAdv (Adv : ByteOmuAdv Z Bq A) : ℝ≥0∞ :=
  Pr ((byteOmuGame β Adv).run (ro (unif (RB Bq A))) []) fun o => o.1 = true

end Sylvanite.Seeding
