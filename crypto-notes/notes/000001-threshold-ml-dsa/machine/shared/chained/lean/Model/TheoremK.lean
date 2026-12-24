import Model.TheoremP
import Model.SO.Wide
import Model.TheoremC
import Model.SKC.Top
import Model.SKC.Label
import Model.SKC.Lift
import Model.SKC.Rows
namespace E2E.RO
open Classical Skel Skel.Prog E2E E2E.SKC E2E.RO.Open
variable {K : Kem1}

/-- The terms over ideal channels. -/
def consLoss (cap : Caps) (qR qM : Nat) : Rat := cap.run * (1 / 2 ^ 249) + cap.kg * (1 / 2 ^ 147 + (qR + 49 * qM : Nat) / 2 ^ 407)
def Cons (K : Kem1) (pr : Setup → RWorld K → Prop) (ok : RAdv K Unit → Prop) : Prop :=
  ∀ (gap : Bool) (cd : Codec) (U : Setup) (cap : Caps) (c : Caps2) (δ γ : Rat), K.toKem.Good δ γ → ∀ qH qR qM qA : Nat, c.np ≤ 2 ^ 120 →
    ∀ named (A : RAdv K Unit), ok A → RWithin A qH qR qM qA → rsucc (pr U) cd U cap c named A (rbroken U) ≤
      consLoss cap qR qM + storeLoss (pr U) cd U cap c named gap A (rbroken U) δ γ qR qM qA
theorem cons_of_gives {pr : Setup → RWorld K → Prop} {ok : RAdv K Unit → Prop}
    (hp : ∀ cd U cap c named (A : RAdv K Unit), ok A → Gives (pr U) cd U cap c named A) : Cons K pr ok :=
  fun gap cd U cap c _ _ g _ _ _ _ sm named A o hA =>
    add_left_le (to_store ⟨hopDraw K, hopBox K, hopGood K, hopRL K, SR.hopRef K, SR.hopRefS K⟩ gap _ cd U cap c named g A _
      (fun _ _ _ => trivial) hA) (Rat.le_trans (hp cd U cap c named A o _)
      (noGood_le SKC.hopL hopRows (hopLift K) cd U cap c.np c.nk c.cm named sm A (fun E => (hA E).2.1) fun E => (hA E).2.2.1))
theorem consistent_sealed (K : Kem1) : (∀ m : Prem, Cons K m.holds fun _ => True) ∧ Cons K (fun _ _ => True) NoHit :=
  ⟨fun m => cons_of_gives fun cd U cap c named A _ =>
     m.gives ⟨hopDraw K, hopBox K, hopGood K, hopRL K, SR.hopRef K, SR.hopRefS K⟩ cd U cap c named A,
   cons_of_gives fun cd U cap c named A o fin => nohit_borne cd U cap c.np c.nk c.cm named A fin o⟩
theorem consLoss_le (cap : Caps) {qR qM : Nat} (h : qR + 49 * qM ≤ 2 ^ 260) :
    consLoss cap qR qM ≤ cap.run * (1 / 2 ^ 249) + cap.kg * (1 / 2 ^ 146) := fig146 h Rat.le_refl

end E2E.RO
