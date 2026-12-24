import Coordinator.Stmt
import Model.PB.AlgVal
/-! The stores of one set fix each verdict of the test. -/
namespace Threshold.Moulin.Out
open E2E Fields MM Terms Classical PB.Alg
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
/-- Any two readings of the stores of one set X give the same verdict on each nonce, side of a kit and challenge of the request. -/
def Fixed : Prop := ∀ (c : Docket) (w : World Lang.Store) X x d x' d', c.Shares w X x d → c.Shares w X x' d' →
  ∀ a ∈ nonces c.I, ∀ t ∈ c.kits w X, ∀ s, s < 2 → ∀ ch, Accepts x d (a, 2 * t + s, ch) → Accepts x' d' (a, 2 * t + s, ch)
theorem fixed : Fixed := by
  intro c w X x d x' d' ⟨_, _, k, _, u, m⟩ ⟨_, _, k', _, u', m'⟩ a ha t ht s hs ch
  have g : ∀ n, n < 128 → (((rowL.Gam x).coeff n : Int) : FP) = ((rowL.Gam x').coeff n : Int) := fun n h => by
    have := (k (3840 + n) (by omega)).symm.trans (k' _ (by omega))
    simpa only [keySec, show ¬ 3840 + n < 3840 by omega, show 3840 + n < 3968 by omega, if_false, if_true, Nat.add_sub_cancel_left] using this
  have p : ∀ (y : Nat → Int) i, toL (polys y i) = polyP (fun m => (y m : FP)) 0 i := fun y i => (polyP_eq fun j _ => by rw [Nat.zero_add]).symm
  have e : ((rowL.expo x (d.nonce a) ch : Int) : FP) = (rowL.expo x' (d'.nonce a) ch : Int) := by
    rw [expo_cast, expo_cast, g 0 (by decide), show Sig.sum127 (toL (ch * ch.conj)) (toL (rowL.Gam x)) = Sig.sum127 _ (toL (rowL.Gam x')) from
      Sig.sumTo_congr fun j hj => by rw [toL_eq (rowL.Gam x), toL_eq (rowL.Gam x')]; exact congrArg (_ * ·) (g _ (by omega))]
    simp only [p]
    rw [Sig.NP.ext_coeff fun n hn => (u a ha n hn).symm.trans (u' a ha n hn)]
  obtain ⟨r, v, l⟩ := m t ht s hs
  obtain ⟨r', v', l'⟩ := m' t ht s hs
  unfold Accepts
  simp only [show (2 * t + s) / 2 = t by omega, show (2 * t + s) % 2 = s by omega]
  intro ⟨lv, ad⟩
  have j : (d.nonceKit t).r s / 2 ^ 27 < 122 := by unfold P at r; omega
  have z := (l _ j).symm.trans (l' _ j)
  rw [Sig.iv, if_pos ⟨lv, rfl⟩, Sig.iv] at z
  split at z
  · next y =>
    have q : (rowL.expo x (d.nonce a) ch + (d.nonceKit t).kept s) % 16291530649 = (rowL.expo x' (d'.nonce a) ch + (d'.nonceKit t).kept s) % 16291530649 :=
      (Sig.ZP.intCast_eq_iff (p := 16291530649) _ _).1 (by
        show ((_ : Int) : FP) = ((_ : Int) : FP)
        rw [Lean.Grind.Ring.intCast_add, Lean.Grind.Ring.intCast_add, e, v.symm.trans v'])
    exact ⟨y.1, by rw [← q, ← admits_cell, y.2, admits_cell]; exact ad⟩
  · exact absurd z (by decide)
end Threshold.Moulin.Out
