import Model.SG.Hop
/-! The bound on forgeries with two caps. -/
namespace E2E.SG
open E2E.RO
open Classical Skel Skel.Dist Skel.Prog E2E E2E.SK E2E.Fig
variable {K : Kem1}

def Forges (K : Kem1) (simR : SimR K) (H : AnaL) (N : Nat) (κ a : Rat) : Prop :=
  ∀ (gap : Bool) (cd : Codec) (U : Setup) (cap cap' : Caps) (m : Nat) (c : Caps2) (δ γ : Rat), K.toKem.Good δ γ →
  0 < m ∧ Stays U m → cap' = { cap with kg := cap.kg / m } →
  ∀ qH qR qM qA : Nat, cap'.blk ≤ N → c.np ≤ 2 ^ 120 → qH ≤ 2 ^ 254 + 2 ^ 252 → qM ≤ 2 ^ 82 → ∀ named (A : RAdv K _), RWithin A qH qR qM qA →
    rsucc (Borne U) cd U cap c named A (rforged (Spent U cap.kg)) ≤
      cap'.kg * (κ * hard (forger (wide U cap') cap' H false (simR cd U cap' c.np c.nk c.cm named A) (forged (Signed (wide U cap')))) + a +
        seedLoss cap' (qH + 600 * qM) (2 ^ 18 * qM)) +
      cap'.run * (1 / 2 ^ 384) + storeLoss (Borne U) cd U cap c named gap A (rforged (Spent U cap.kg)) δ γ qR qM qA
theorem forges {simR : SimR K} {simS : SimS K} (H2 : Hops2 K simR simS) {H : AnaL} (hH : H.Holds) {N : Nat} {κ a : Rat} (T : Tier H N κ a) : Forges K simR H N κ a :=
  fun gap cd U cap cap' m c _ _ g hm e qH _ qM _ hn hp _ _ named A hA =>
  have R := H2.ref cd U cap' c.np c.nk c.cm named hp
  add_left_le (to_store H2 gap cd U cap c named hp g A _ (onlyH_forged _) hA) (Rat.le_trans (Rat.le_trans (S.fewer K cd U cap cap' _ _ _ m named A hp hm e) (R.1 A))
    (zero_loss hopKL T hn (by omega) (by omega) (unforgeable (wide U cap') cap' hH false _ fun E => R.2.2 _ A E qH qM (hA E).1 (hA E).2.2.1)))

end E2E.SG
