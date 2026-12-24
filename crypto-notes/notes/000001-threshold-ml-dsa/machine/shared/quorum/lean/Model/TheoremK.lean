import Model.TheoremP
import Model.TheoremC
import Model.SKC.Top
import Model.SKC.Label
import Model.SKC.Lift
import Model.SKC.Rows
set_option exponentiation.threshold 400
namespace E2E.RO
open Classical Skel Skel.Prog E2E E2E.SKC
variable {K : Kem1}

/-- The terms over ideal channels. -/
def consLoss (cap : Caps) (qR qM : Nat) : Rat := cap.run * (1 / 2 ^ 384) + cap.kg * (1 / 2 ^ 258 + (qR + 86 * qM : Nat) / 2 ^ 407)
def Cons (K : Kem1) : Prop :=
  ∀ (gap : Bool) (cd : Codec) (U : Setup) (cap : Caps) (c : Caps2) (δ γ : Rat), K.toKem.Good δ γ → ∀ qH qR qM qA : Nat, c.np ≤ 2 ^ 120 →
    ∀ named (A : RAdv K Unit), RWithin A qH qR qM qA → rsucc (Borne U) cd U cap c named A (rbroken U) ≤
      consLoss cap qR qM + storeLoss (Borne U) cd U cap c named gap A (rbroken U) δ γ qR qM qA
theorem consistent_sealed (K : Kem1) : Cons K := fun gap cd U cap c _ _ g _ _ _ _ sm named A hA =>
  add_left_le (to_store (hops2 K) gap cd U cap c named sm g A _ (fun _ _ _ => trivial) hA)
    (noGood_le SKC.hopL hopRows (hopLift K) cd U cap c.np c.nk c.cm named sm A (fun E => (hA E).2.1) fun E => (hA E).2.2.1)
theorem consLoss_le (cap : Caps) {qR qM a : Nat} (h : qR + 86 * qM ≤ a) :
    consLoss cap qR qM ≤ cap.run * (1 / 2 ^ 384) + cap.kg * (1 / 2 ^ 258 + a / 2 ^ 407) := tie_mono h Rat.le_refl

end E2E.RO
