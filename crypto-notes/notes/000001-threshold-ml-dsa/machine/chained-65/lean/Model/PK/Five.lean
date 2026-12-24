import Model.PK.Inst
namespace E2E.Fig
open Skel

def Five (v : Forger → Rat) (H : AnaL) (N : Nat) (κ a : Rat) : Prop :=
  ∀ (U : Setup) (cap : Caps) (qH qM : Nat), cap.blk ≤ N → qH ≤ 2 ^ 128 → qM ≤ 2 ^ 100 →
    (∀ named A, Within A qH qM →
      succUF U cap named (Signed U) A ≤
        cap.kg * (κ * v (forger U cap H named A (forged (Signed U))) + a + seedLoss cap qH qM) + cap.run * (1 / 2 ^ 249) ∧
      succUF U cap named (Level1 U) A ≤
        cap.kg * (κ * v (forger U cap H named A (forged (Signed U))) + a + seedLoss cap qH qM) + cap.run * (1 / 2 ^ 249) ∧
      succUF U cap true (Level4 U) A ≤
        cap.kg * (κ * v (forger U cap H true A (forged (Signed U))) + a + seedLoss cap qH qM) + cap.run * (1 / 2 ^ 249)) ∧
    ∀ A, Within A qH qM → succKey U cap A ≤
        cap.kg * (κ * v (forger U cap H false (keyToForge A) (forged (Signed U))) + a + seedLoss cap (qH + 3) qM) + cap.run * (1 / 2 ^ 249)

theorem Tier.bound' {v : Forger → Rat} (hv : ∀ B, succKL B ≤ v B) {H : AnaL} {N : Nat} {κ a : Rat} (T : Tier H N κ a) {cap : Caps}
    {eps z : Rat} {qH qM : Nat} {B} (hn : cap.blk ≤ N) (hH : qH ≤ 2 ^ 128 + 2 ^ 127) (hM : qM ≤ 2 ^ 100)
    (h : Bounded H cap eps (z + H.loss cap qH qM) B) : eps ≤ cap.kg * (κ * v B + a + seedLoss cap qH qM) + (z + cap.run * (1 / 2 ^ 249)) :=
  Rat.le_trans (T.bound hn hH hM h) (Rat.add_le_add_right.2 (Rat.mul_le_mul_of_nonneg_left
    (Rat.add_le_add_right.2 (Rat.add_le_add_right.2 (Rat.mul_le_mul_of_nonneg_left (hv B) T.1))) Rat.natCast_nonneg))
theorem zero_loss {v : Forger → Rat} (hv : ∀ B, succKL B ≤ v B) {H : AnaL} {N : Nat} {κ a : Rat} (T : Tier H N κ a) {cap : Caps}
    {eps : Rat} {qH qM : Nat} {B} (hn : cap.blk ≤ N) (hH : qH ≤ 2 ^ 128 + 2 ^ 127) (hM : qM ≤ 2 ^ 100)
    (h : Bounded H cap eps (H.loss cap qH qM) B) : eps ≤ cap.kg * (κ * v B + a + seedLoss cap qH qM) + cap.run * (1 / 2 ^ 249) := by
  have := T.bound' hv (z := 0) hn hH hM (by rw [Rat.zero_add]; exact h)
  rwa [Rat.zero_add] at this

theorem five {v : Forger → Rat} (hv : ∀ B, succKL B ≤ v B) {H : AnaL} (hH : H.Holds) {N : Nat} {κ a : Rat} (T : Tier H N κ a) :
    Five v H N κ a := fun U cap qH qM hn h1 h2 =>
  have h3 : qH ≤ 2 ^ 128 + 2 ^ 127 := by omega
  ⟨fun named A hA =>
      have u := unforgeable U cap hH named A hA
      ⟨zero_loss hv T hn h3 h2 u.1, zero_loss hv T hn h3 h2 u.2.1, zero_loss hv T hn h3 h2 u.2.2⟩,
   fun A hA => zero_loss hv T hn (show qH + 3 ≤ 2 ^ 128 + 2 ^ 127 by omega) h2
     (bounded_of hH fun _ => key_bound hops hH U cap hopKey A (fun E => (hA E).1) fun E => (hA E).2)⟩
def Both (H : AnaL) (N : Nat) (κ a : Rat) : Prop := Five succKL H N κ a ∧ Five hard H N κ a
theorem both {H : AnaL} (hH : H.Holds) {N : Nat} {κ a : Rat} (T : Tier H N κ a) : Both H N κ a :=
  ⟨five (fun _ => Rat.le_refl) hH T, five hopKL hH T⟩

theorem five62 : Both a1025 (2 ^ 62) (38 / 25) (1 / 2 ^ 195) := both holds1025 tier62

end E2E.Fig
