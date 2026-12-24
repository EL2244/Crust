import Model.SO.Main
import Model.SK.Given
namespace E2E.RO
open Classical Skel Skel.Dist Skel.Prog E2E E2E.Fig E2E.RO.Open
variable {K : Kem1}

/-- An excuse of the wider game, and the excuse of the present game that the KEM term reads. -/
def WExc (W : Nat → Cmt) (named : Bool) (e e' : RWorld K → Key → Bytes → Prop) : Prop :=
  (e = WSigned W ∧ e' = RSigned (fitted W)) ∨ (e = WLevel1 W ∧ e' = RLevel1 (fitted W)) ∨
    (e = WLevel4 W ∧ e' = RLevel4 (fitted W) ∧ named = true)

/-- What a tier gives for the wider game wplay (Model/SO/Game.lean) over the real store, under the premise pr₀ on hits. U is the family of
the fit committees among W, B the adversary behind the stateless filter, and pr the premise that the KEM term reads. -/
def Wide (K : Kem1) (simR : SimR K) (simS : SimS K) (pr₀ : (Nat → Cmt) → RWorld K → Prop) (pr : Setup → RWorld K → Prop)
    (ok : {α : Type} → RAdv K α → Prop) (v : Forger → Rat) (H : AnaL) (N : Nat) (κ a : Rat) : Prop :=
  ∀ (gap : Bool) (cd : Codec) (W : Nat → Cmt) (cap : Caps) (c : Caps2) (δ γ : Rat), K.toKem.Good δ γ →
  ∀ qH qR qM qA : Nat, cap.blk ≤ N → c.np ≤ 2 ^ 120 → qH ≤ 2 ^ 128 → qM ≤ 2 ^ 82 →
    let U := fitted W; let S := boxSys K cd c.nk c.cm
    (∀ named (A : RAdv K _) e e', WExc W named e e' → ok A → RWithin A qH qR qM qA →
      wplay W cap c.np named (pr₀ W) A (rforged e) S ≤
        cap.kg * (κ * v (forger (wide U cap) cap H false (simR cd U cap c.np c.nk c.cm named (filtered W A))
          (forged (Signed (wide U cap)))) + a +
          seedLoss cap (qH + 600 * qM) (2 ^ 18 * qM)) +
        cap.run * (1 / 2 ^ 249) + storeLoss (pr U) cd U cap c named gap (filtered W A) (rforged e') δ γ qR qM qA) ∧
    (∀ A : RAdv K _, ok A → RWithin A qH qR qM qA →
      wplay W cap c.np false (pr₀ W) A rguessed S ≤
        cap.kg * (κ * v (forger (wide U cap) cap H false (simS cd U cap c.np c.nk c.cm (filtered W A)) guessed) + a +
          seedLoss cap (qH + 600 * qM) (2 ^ 18 * qM)) +
        cap.run * (1 / 2 ^ 249) + storeLoss (pr U) cd U cap c false gap (filtered W A) rguessed δ γ qR qM qA) ∧
    ∀ named (A : RAdv K _), ok A → RWithin A qH qR qM qA →
      wplay W cap c.np named (pr₀ W) A rkeyed S ≤
        cap.kg * (κ * v (forger (wide U cap) cap H false (keyToForge (simR cd U cap c.np c.nk c.cm named (filtered W A)))
          (forged (Signed (wide U cap)))) + a + seedLoss cap (qH + 600 * qM + 3) (2 ^ 18 * qM)) +
        cap.run * (1 / 2 ^ 249) + storeLoss (pr U) cd U cap c named gap (filtered W A) rkeyed δ γ qR qM qA
theorem RWithin.filtered {α : Type} {A : RAdv K α} {qH qR qM qA : Nat} (h : RWithin A qH qR qM qA) (W : Nat → Cmt) :
    RWithin (filtered W A) qH qR qM qA := fun E =>
  ⟨budget_filt W _ _ _ (h E).1, budget_filt W _ _ _ (h E).2.1, budget_filt W _ _ _ (h E).2.2.1, budget_filt W _ _ _ (h E).2.2.2⟩
end E2E.RO
