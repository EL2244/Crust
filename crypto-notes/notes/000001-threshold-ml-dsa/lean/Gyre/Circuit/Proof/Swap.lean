import Gyre.Circuit.Proof.Moved
import Gyre.Circuit.Proof.Encode
/-! # The bijection that exchanges the hidden values of an attempt -/
noncomputable section
namespace Gyre.Circuit
open Common Classical Finset
attribute [local irreducible] List.range places setAt factor wireL slotX gauge bitVal tritVal bitAt tritAt dL

/-- The number that kept slot `c` must hold: `ξ`, and then `R = x - D`. -/
def slotVal (A : Mat) (δ : Draw) (d : ℕ → Fq) (c : ℕ) : Fq :=
  if c < 1280 then nth δ.1 c else nth (δ.x A) (c - 1280) - d (c - 1280)
/-- The bits that write `δ` under the opened value `d`. Slots that are not kept keep their bits `β`. -/
def newBit (A : Mat) (β : ℕ → Fq) (slot : ℕ → ℕ) (δ : Draw) (d : ℕ → Fq) (i : ℕ) : Fq :=
  if i < 65090 then setAt 2816 slot (fun c => bitAt (slotVal A δ d c).val (i % 23)) (fun _ => β i) (i / 23)
  else if i < 72770 then bitAt (δ.M ((i - 65090) / 6) / 9) ((i - 65090) % 6)
  else if i < 74306 then bitAt (δ.M' (i - 72770) / 9) 0
  else bitAt (δ.U ((i - 74306) / 4)) ((i - 74306) % 4)
def newTrit (δ : Draw) (i : ℕ) : Fq := tritAt (if i < 2560 then δ.M (i / 2) else δ.M' ((i - 2560) / 2)) (i % 2)

variable {A : Mat} {β β' θ : ℕ → Fq} {slot : ℕ → ℕ} {δ δ' : Draw} {d d' R : ℕ → Fq} {P : ℕ → Prop}
theorem newBit_kept (hs : places 2830 2816 P = some slot) {c j : ℕ} (hc : c < 2816) (hj : j < 23) :
    newBit A β slot δ d (23 * slot c + j) = bitAt (slotVal A δ d c).val j := by
  have := ((places_spec hs).1 c hc).1
  rw [newBit, if_pos (by omega), show (23 * slot c + j) / 23 = slot c by omega, setAt_place hs _ _ hc,
    show (23 * slot c + j) % 23 = j by omega]
theorem newBit_other {i : ℕ} (hi : i < 65090) (hn : ¬ ∃ c < 2816, slot c = i / 23) : newBit A β slot δ d i = β i := by
  rw [newBit, if_pos hi, setAt_other _ _ hn]
theorem newBit_m {c j : ℕ} (hc : c < 1280) (hj : j < 6) : newBit A β slot δ d (65090 + 6 * c + j) = bitAt (δ.M c / 9) j := by
  rw [newBit, if_neg (by omega), if_pos (by omega), show (65090 + 6 * c + j - 65090) / 6 = c by omega,
    show (65090 + 6 * c + j - 65090) % 6 = j by omega]
theorem newBit_m' {c : ℕ} (hc : c < 1536) : newBit A β slot δ d (72770 + c) = bitAt (δ.M' c / 9) 0 := by
  rw [newBit, if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
theorem newBit_u {c j : ℕ} (hj : j < 4) : newBit A β slot δ d (74306 + 4 * c + j) = bitAt (δ.U c) j := by
  rw [newBit, if_neg (by omega), if_neg (by omega), if_neg (by omega), show (74306 + 4 * c + j - 74306) / 4 = c by omega,
    show (74306 + 4 * c + j - 74306) % 4 = j by omega]
theorem newTrit_s {c j : ℕ} (hc : c < 1280) (hj : j < 2) : newTrit δ (2 * c + j) = tritAt (δ.M c) j := by
  rw [newTrit, if_pos (by omega), show (2 * c + j) / 2 = c by omega, show (2 * c + j) % 2 = j by omega]
theorem newTrit_s' {c j : ℕ} (hj : j < 2) : newTrit δ (2 * (1280 + c) + j) = tritAt (δ.M' c) j := by
  rw [newTrit, if_neg (by omega), show (2 * (1280 + c) + j - 2560) / 2 = c by omega,
    show (2 * (1280 + c) + j) % 2 = j by omega]
/-- Each place below 80,450 is a bit of a kept slot, of another slot, of a mask or of `u`. -/
theorem bit_cases (slot : ℕ → ℕ) {i : ℕ} (hi : i < 80450) : (∃ c < 2816, ∃ j < 23, i = 23 * slot c + j) ∨
    (i < 65090 ∧ ¬ ∃ c < 2816, slot c = i / 23) ∨ (∃ c < 1280, ∃ j < 6, i = 65090 + 6 * c + j) ∨
    (∃ c < 1536, i = 72770 + c) ∨ ∃ c < 1536, ∃ j < 4, i = 74306 + 4 * c + j := by
  by_cases h1 : i < 65090
  · rcases place_cases 2816 slot (i / 23) with ⟨c, hc, e⟩ | hn
    exacts [.inl ⟨c, hc, i % 23, by omega, by omega⟩, .inr (.inl ⟨h1, hn⟩)]
  by_cases h2 : i < 72770
  · exact .inr (.inr (.inl ⟨(i - 65090) / 6, by omega, (i - 65090) % 6, by omega, by omega⟩))
  by_cases h3 : i < 74306
  · exact .inr (.inr (.inr (.inl ⟨i - 72770, by omega, by omega⟩)))
  exact .inr (.inr (.inr (.inr ⟨(i - 74306) / 4, by omega, (i - 74306) % 4, by omega, by omega⟩)))
theorem isBit_newBit (hs : places 2830 2816 P = some slot) (hβ : ∀ i < 80450, IsBit (β i)) {i : ℕ} (hi : i < 80450) :
    IsBit (newBit A β slot δ d i) := by
  rcases bit_cases slot hi with ⟨c, hc, j, hj, rfl⟩ | ⟨h, hn⟩ | ⟨c, hc, j, hj, rfl⟩ | ⟨c, hc, rfl⟩ | ⟨c, hc, j, hj, rfl⟩
  · rw [newBit_kept hs hc hj]; exact isBit_bitAt _ _
  · rw [newBit_other h hn]; exact hβ i hi
  · rw [newBit_m hc hj]; exact isBit_bitAt _ _
  · rw [newBit_m' hc]; exact isBit_bitAt _ _
  · rw [newBit_u hj]; exact isBit_bitAt _ _
theorem encodes_new (hs : places 2830 2816 P = some slot) (hb : ∀ i < 80450, β' i = newBit A β slot δ d i)
    (ht : ∀ i < 5632, θ i = newTrit δ i) : Encodes β' θ slot δ fun c => nth (δ.x A) c - d c := by
  have hk (c j : ℕ) (hc : c < 2816) (hj : j < 23) : β' (23 * slot c + j) = bitAt (slotVal A δ d c).val j := by
    have := ((places_spec hs).1 c hc).1
    rw [hb _ (by omega), newBit_kept hs hc hj]
  refine ⟨fun c hc j hj => ?_, fun c hc j hj => ?_, fun c hc j hj => ?_, fun c hc => ?_, fun c hc j hj => ?_,
    fun c hc => ⟨?_, ?_⟩, fun c hc => ⟨?_, ?_⟩⟩
  · rw [hk c j (by omega) hj, slotVal, if_pos hc]
  · rw [hk _ j (by omega) hj, slotVal, if_neg (by omega), Nat.add_sub_cancel_left]
  · rw [hb _ (by omega), newBit_m hc hj]
  · rw [hb _ (by omega), newBit_m' hc]
  · rw [hb _ (by omega), newBit_u hj]
  · rw [ht _ (by omega)]; exact newTrit_s (j := 0) hc (by omega)
  · rw [ht _ (by omega), newTrit_s hc (by omega)]
  · rw [ht _ (by omega)]; exact newTrit_s' (j := 0) (by omega)
  · rw [ht _ (by omega), newTrit_s' (by omega)]
theorem Encodes.newBit_eq (e : Encodes β θ slot δ R) (hs : places 2830 2816 P = some slot) {i : ℕ} (hi : i < 80450) :
    newBit A β slot δ (dL A β θ slot) i = β i := by
  rcases bit_cases slot hi with ⟨c, hc, j, hj, rfl⟩ | ⟨h, hn⟩ | ⟨c, hc, j, hj, rfl⟩ | ⟨c, hc, rfl⟩ | ⟨c, hc, j, hj, rfl⟩
  · rw [newBit_kept hs hc hj, slotVal]
    split_ifs with h
    · exact (e.xi c h j hj).symm
    · obtain ⟨c, rfl⟩ : ∃ c', c = 1280 + c' := ⟨c - 1280, by omega⟩
      rw [Nat.add_sub_cancel_left, e.d_eq (by omega), sub_sub_cancel, e.r c (by omega) j hj]
  · exact newBit_other h hn
  · rw [newBit_m hc hj, e.m c hc j hj]
  · rw [newBit_m' hc, e.m' c hc]
  · rw [newBit_u hj, e.u c hc j hj]
theorem Encodes.newTrit_eq (e : Encodes β θ slot δ R) {i : ℕ} (hi : i < 5632) : newTrit δ i = θ i := by
  by_cases h : i < 2560
  · obtain ⟨c, rfl | rfl⟩ := Nat.even_or_odd' i
    · exact (newTrit_s (j := 0) (by omega) (by omega)).trans (e.s c (by omega)).1.symm
    · exact (newTrit_s (by omega) (by omega)).trans (e.s c (by omega)).2.symm
  · obtain ⟨c, hc⟩ := Nat.even_or_odd' (i - 2560)
    rcases hc with hc | hc
    · rw [show i = 2 * (1280 + c) by omega]
      exact (newTrit_s' (j := 0) (by omega)).trans (e.s' c (by omega)).1.symm
    · rw [show i = 2 * (1280 + c) + 1 by omega]
      exact (newTrit_s' (by omega)).trans (e.s' c (by omega)).2.symm
theorem newBit_congr (hs : places 2830 2816 P = some slot) (hd : ∀ c < 1536, d' c = d c) {i : ℕ} (hi : i < 80450)
    (hb : i < 65090 → (¬ ∃ c < 2816, slot c = i / 23) → β' i = β i) : newBit A β' slot δ d' i = newBit A β slot δ d i := by
  rcases bit_cases slot hi with ⟨c, hc, j, hj, rfl⟩ | ⟨h, hn⟩ | ⟨c, hc, j, hj, rfl⟩ | ⟨c, hc, rfl⟩ | ⟨c, hc, j, hj, rfl⟩
  · rw [newBit_kept hs hc hj, newBit_kept hs hc hj, slotVal, slotVal]
    split_ifs
    · rfl
    · rw [hd _ (by omega)]
  · rw [newBit_other h hn, newBit_other h hn, hb h hn]
  · rw [newBit_m hc hj, newBit_m hc hj]
  · rw [newBit_m' hc, newBit_m' hc]
  · rw [newBit_u hj, newBit_u hj]
end Gyre.Circuit
