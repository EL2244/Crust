import Prog.Math.Ntt
/-! The layers of the transform, block by block. -/
namespace Threshold.Pm

theorem fwd_shape {l : Nat} (hl : l < 8) {b : Nat} (hb : b < 2 ^ l) :
    2 * (128 / 2 ^ l) * b + 2 * (128 / 2 ^ l) ≤ 256 ∧ 2 ^ l + b < 256 := by
  have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 ∨ l = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Nat.reducePow, Nat.reduceDiv] at * <;> omega
theorem fwd_all {l : Nat} (hl : l < 8) : 2 * (128 / 2 ^ l) * 2 ^ l = 256 := by
  revert l; decide
/-- The butterfly at place j of block b. -/
theorem fwd_at {l b j : Nat} (hl : l < 8) (w : Nat → Nat) (h1 : 2 * (128 / 2 ^ l) * b ≤ j)
    (h2 : j < 2 * (128 / 2 ^ l) * b + 128 / 2 ^ l) :
    fwdLayer (128 / 2 ^ l) w j = (w j + zeta (2 ^ l + b) * w (j + 128 / 2 ^ l) % 8380417) % 8380417 ∧
    fwdLayer (128 / 2 ^ l) w (j + 128 / 2 ^ l) =
      (w j + 8380417 - zeta (2 ^ l + b) * w (j + 128 / 2 ^ l) % 8380417) % 8380417 := by
  have e : j % (2 * (128 / 2 ^ l)) < 128 / 2 ^ l ∧ ¬ (j + 128 / 2 ^ l) % (2 * (128 / 2 ^ l)) < 128 / 2 ^ l ∧
      128 / (128 / 2 ^ l) + j / (2 * (128 / 2 ^ l)) = 2 ^ l + b ∧
      128 / (128 / 2 ^ l) + (j + 128 / 2 ^ l) / (2 * (128 / 2 ^ l)) = 2 ^ l + b := by
    have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 ∨ l = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Nat.reducePow, Nat.reduceDiv] at * <;> omega
  rw [fwdLayer, fwdLayer, if_pos e.1, if_neg e.2.1, e.2.2.1, e.2.2.2, Nat.add_sub_cancel]
  exact ⟨rfl, rfl⟩

theorem inv_shape {l : Nat} (hl : l < 8) {b : Nat} (hb : b < 128 / 2 ^ l) :
    2 * 2 ^ l * b + 2 * 2 ^ l ≤ 256 ∧ b ≤ 256 / 2 ^ l - 1 := by
  have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 ∨ l = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Nat.reducePow, Nat.reduceDiv] at * <;> omega
theorem inv_all {l : Nat} (hl : l < 8) : 2 * 2 ^ l * (128 / 2 ^ l) = 256 ∧ 1 ≤ 256 / 2 ^ l ∧ 2 ^ l ≤ 128 := by
  have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 ∨ l = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
theorem inv_at {l b j : Nat} (hl : l < 8) (w : Nat → Nat) (h1 : 2 * 2 ^ l * b ≤ j) (h2 : j < 2 * 2 ^ l * b + 2 ^ l) :
    invLayer (2 ^ l) w j = (w j + w (j + 2 ^ l)) % 8380417 ∧
    invLayer (2 ^ l) w (j + 2 ^ l) = zeta (256 / 2 ^ l - 1 - b) * ((w (j + 2 ^ l) + 8380417 - w j) % 8380417) % 8380417 := by
  have e : j % (2 * 2 ^ l) < 2 ^ l ∧ ¬ (j + 2 ^ l) % (2 * 2 ^ l) < 2 ^ l ∧ (j + 2 ^ l) / (2 * 2 ^ l) = b := by
    have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 ∨ l = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Nat.reducePow] at * <;> omega
  rw [invLayer, invLayer, if_pos e.1, if_neg e.2.1, e.2.2, Nat.add_sub_cancel]
  exact ⟨rfl, rfl⟩

/-- A table on its way through a layer: the places below j, and those from s + h to j + h, hold the new values F. -/
def Mid (a F W : Nat → Nat) (s h j : Nat) : Prop :=
  ∀ i, i < 256 → a i = if i < j ∨ (s + h ≤ i ∧ i < j + h) then F i else W i
/-- The places below s hold the new values. -/
def Upto (a F W : Nat → Nat) (s : Nat) : Prop := ∀ i, i < 256 → a i = if i < s then F i else W i
variable {a a' F W : Nat → Nat} {s h j : Nat}
theorem Upto.start (e : ∀ i, i < 256 → a i = W i) (hs : s = 0) : Upto a F W s := fun i hi => by rw [if_neg (by omega), e i hi]
theorem Upto.done (e : Upto a F W s) (hs : s = 256) : ∀ i, i < 256 → a i = F i := fun i hi => by rw [e i hi, if_pos (by omega)]
theorem Upto.mid (e : Upto a F W s) : Mid a F W s h s := fun i hi => by
  rw [e i hi]; split
  · rw [if_pos (by omega)]
  · rw [if_neg (by omega)]
theorem Mid.upto {t : Nat} (e : Mid a F W s h (s + h)) (ht : t = s + 2 * h) : Upto a F W t := fun i hi => by
  rw [e i hi]; split
  · rw [if_pos (by omega)]
  · rw [if_neg (by omega)]
theorem Mid.old (e : Mid a F W s h j) (h1 : s ≤ j) (h2 : j < s + h) (h3 : s + 2 * h ≤ 256) : a j = W j ∧ a (j + h) = W (j + h) :=
  ⟨by rw [e j (by omega), if_neg (by omega)], by rw [e _ (by omega), if_neg (by omega)]⟩
theorem Mid.step (e : Mid a F W s h j) (h1 : s ≤ j) (h2 : j < s + h) (e1 : a' j = F j) (e2 : a' (j + h) = F (j + h))
    (e3 : ∀ i, i ≠ j → i ≠ j + h → a' i = a i) : Mid a' F W s h (j + 1) := fun i hi => by
  by_cases c1 : i = j
  · rw [c1, e1, if_pos (by omega)]
  · by_cases c2 : i = j + h
    · rw [c2, e2, if_pos (by omega)]
    · rw [e3 i c1 c2, e i hi]; split
      · rw [if_pos (by omega)]
      · rw [if_neg (by omega)]
end Threshold.Pm
