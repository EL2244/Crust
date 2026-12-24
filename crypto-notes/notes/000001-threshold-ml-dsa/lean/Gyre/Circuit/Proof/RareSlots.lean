import Gyre.Circuit.Proof.Rare
import Gyre.Circuit.Proof.Encode
/-! # Slots seldom run out

A bijection redraws the scale and the number of each slot as fresh uniform values. A slot then fails only if its scale is 0 or
its number is `q` or more, which has chance `2^-10`. -/
noncomputable section
namespace Gyre.Circuit
open Common Classical Finset
attribute [local irreducible] List.range places setAt slotX bitVal bitAt withBit share

/-- A scale and a number of 23 bits for each slot. -/
abbrev Slots := Fin 2830 → Fq × Fin 8388608
def Fails (x : Fq × Fin 8388608) : Prop := x.1 = 0 ∨ q ≤ x.2.val
theorem share_pair {F : Type} [Fintype F] [Zero F] {M b c : ℕ} (hb : b < M) (hc : Fintype.card F = c) {P : F × Fin M → Prop}
    (hP : ∀ x, P x ↔ x.1 = 0 ∨ b ≤ x.2.val) : share P = (M + (c - 1) * (M - b) : ℕ) / (c * M : ℕ) := by
  rw [← hc, share_eq (({0} : Finset F) ×ˢ (univ : Finset (Fin M)) ∪ ({0}ᶜ : Finset F) ×ˢ Ici (⟨b, hb⟩ : Fin M)) fun x => by
      simp only [mem_union, mem_product, mem_singleton, mem_univ, and_true, mem_compl, mem_Ici, Fin.le_def, hP]; tauto,
    card_union_of_disjoint (disjoint_product.2 (.inl disjoint_compl_right)), card_product, card_product, card_singleton,
    card_univ, Fintype.card_fin, card_compl, card_singleton, Fin.card_Ici, Fintype.card_prod, Fintype.card_fin, one_mul]
theorem share_fails : share Fails = 1 / 2 ^ 10 :=
  (share_pair (b := 8380417) (c := 8380417) (by norm_num) (ZMod.card q) fun _ => Iff.rfl).trans (by norm_num)
theorem bits_inj {V V' : ℕ} (hV : V < 2 ^ 23) (hV' : V' < 2 ^ 23) (h : ∀ j < 23, bitAt V j = bitAt V' j) : V = V' := by
  rw [← Nat.mod_eq_of_lt hV, ← Nat.mod_eq_of_lt hV', ← sum_bits, ← sum_bits]
  refine sum_congr rfl fun j hj => ?_
  have := h j (mem_range.1 hj)
  unfold bitAt at this
  rw [cast_inj (by unfold q; omega) (by unfold q; omega) this]

section
variable {N : ℕ} (n m off : ℕ)
def Found (τ : Fin N → Fq) (p : ℕ → ℕ) : Prop := places n m (fun i => nth τ i * nth τ i ≠ 0) = some p
def placeOf (τ : Fin N → Fq) : ℕ → ℕ := epsilon (Found n m τ)
def newValue (τ : Fin N → Fq) (ε : Slots) : ℕ → Fq := setAt m (placeOf n m τ) (fun i => if i < 65090 then
  withBit (nth τ (placeOf n m τ i)) (bitAt (nth ε (i / 23)).2.val (i % 23)) else nth τ (placeOf n m τ i)) (nth τ)
/-- The tape with the scales and the numbers of the slots set to `ε`. -/
def reslot (τ : Fin N → Fq) (ε : Slots) : Fin N → Fq := fun j =>
  if j.val < n then newValue n m τ ε j else if off ≤ j.val ∧ j.val < off + 2830 then (nth ε (j - off)).1 else τ j
variable {n m off} {τ : Fin N → Fq} {ε ε' : Slots} {p : ℕ → ℕ}
theorem Found.eq (h : Found n m τ p) : placeOf n m τ = p :=
  Option.some.inj ((epsilon_spec (p := Found n m τ) ⟨p, h⟩).symm.trans h)
theorem Found.ne (h : Found n m τ p) {i : ℕ} (hi : i < m) : nth τ (p i) * nth τ (p i) ≠ 0 := ((places_spec h).1 i hi).2
theorem newValue_place (h : Found n m τ p) {i : ℕ} (hi : i < m) : newValue n m τ ε (p i) =
    if i < 65090 then withBit (nth τ (p i)) (bitAt (nth ε (i / 23)).2.val (i % 23)) else nth τ (p i) := by
  rw [newValue, h.eq, setAt_place h _ _ hi]
theorem newValue_other (h : Found n m τ p) {j : ℕ} (hj : ¬ ∃ i < m, p i = j) : newValue n m τ ε j = nth τ j := by
  rw [newValue, h.eq, setAt_other _ _ hj]
theorem newValue_sq (h : Found n m τ p) (j : ℕ) : newValue n m τ ε j * newValue n m τ ε j = nth τ j * nth τ j := by
  rcases place_cases m p j with ⟨i, hi, rfl⟩ | hn
  · rw [newValue_place h hi]
    split_ifs
    exacts [withBit_sq _ (isBit_bitAt _ _), rfl]
  · rw [newValue_other h hn]
variable (hn : n ≤ off) (hN : off + 2830 ≤ N)
include hn hN
theorem reslot_low {j : ℕ} (hj : j < n) : nth (reslot n m off τ ε) j = newValue n m τ ε j := by
  rw [nth_lt _ (by omega), reslot, if_pos hj]
theorem reslot_scale {s : ℕ} (hs : s < 2830) : nth (reslot n m off τ ε) (off + s) = (nth ε s).1 := by
  rw [nth_lt _ (by omega), reslot]; dsimp only
  rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
theorem Found.reslot (h : Found n m τ p) : Found n m (reslot n m off τ ε) p :=
  (places_congr fun i hi => by rw [reslot_low hn hN hi, newValue_sq h]).trans h
theorem reslot_bit (hm : 65090 ≤ m) (h : Found n m τ p) {s j : ℕ} (hs : s < 2830) (hj : j < 23) :
    bitVal (nth (reslot n m off τ ε) (p (23 * s + j))) = bitAt (nth ε s).2.val j := by
  rw [reslot_low hn hN ((places_spec h).1 _ (by omega)).1, newValue_place h (by omega), if_pos (by omega),
    bitVal_withBit (h.ne (by omega)) (isBit_bitAt _ _), show (23 * s + j) / 23 = s by omega, show (23 * s + j) % 23 = j by omega]
theorem reslot_reslot (h : Found n m τ p) : reslot n m off (reslot n m off τ ε) ε' = reslot n m off τ ε' := by
  funext j
  rw [reslot, reslot, reslot]
  split_ifs with h1 h2
  · rcases place_cases m p j with ⟨i, hi, e⟩ | hj
    · have := reslot_low (m := m) (τ := τ) (ε := ε) hn hN (e ▸ h1 : p i < n)
      rw [← e, newValue_place (h.reslot hn hN) hi, newValue_place h hi, this, newValue_place h hi]
      split_ifs
      exacts [withBit_withBit _ (isBit_bitAt _ _) _, rfl]
    · rw [newValue_other (h.reslot hn hN) hj, reslot_low hn hN h1, newValue_other h hj, newValue_other h hj]
  · rfl
  · rfl
omit hn hN in
theorem exists_reslot (hm : 65090 ≤ m) (h : Found n m τ p) : ∃ ε, reslot n m off τ ε = τ := by
  have h1 (s : Fin 2830) : ∃ V : Fin 8388608, ∀ j < 23, bitVal (nth τ (p (23 * s + j))) = bitAt V.val j := by
    have := s.2
    obtain ⟨V, hV, e⟩ := exists_number (β := fun j => bitVal (nth τ (p (23 * s + j)))) (len := 23) fun j hj =>
      isBit_bitVal (h.ne (by omega))
    exact ⟨⟨V, hV⟩, e⟩
  choose V hV using h1
  refine ⟨fun s => (nth τ (off + s), V s), funext fun j => ?_⟩
  unfold reslot
  split_ifs with h1 h2
  · rw [← nth_val τ j]
    rcases place_cases m p j with ⟨i, hi, e⟩ | hj
    · rw [← e, newValue_place h hi]
      split_ifs with h3
      · have := hV ⟨i / 23, by omega⟩ (i % 23) (by omega)
        rw [show 23 * (⟨i / 23, by omega⟩ : Fin 2830).val + i % 23 = i from Nat.div_add_mod i 23] at this
        rw [nth_lt _ (show i / 23 < 2830 by omega), ← this, withBit_bitVal (h.ne hi)]
      · rfl
    · exact newValue_other h hj
  · rw [nth_lt _ (show j.val - off < 2830 by omega)]
    show nth τ (off + (j.val - off)) = _
    rw [Nat.add_sub_cancel' h2.1, nth_val]
  · rfl
theorem reslot_inj (hm : 65090 ≤ m) (h : Found n m τ p) (e : reslot n m off τ ε = reslot n m off τ ε') : ε = ε' := by
  funext s
  rw [← nth_val ε, ← nth_val ε']
  refine Prod.ext (by rw [← reslot_scale (m := m) (τ := τ) hn hN s.2, e, reslot_scale hn hN s.2])
    (Fin.ext (bits_inj (Fin.is_lt _) (Fin.is_lt _) fun j hj => ?_))
  rw [← reslot_bit hn hN hm h s.2 hj, e, reslot_bit hn hN hm h s.2 hj]
/-- The bits are found, and fewer than 2,816 of the 2,830 slots pass. -/
theorem slots_rare (hm : 65090 ≤ m) : share (fun τ : Fin N → Fq => ∃ p, Found n m τ p ∧
    places 2830 2816 (fun k => ¬ IsSquare (nth τ (off + k) ^ 2 * slotX (fun i => bitVal (nth τ (p i))) k)) = none) ≤
      (2830 : ℕ).choose 15 * (1 / 2 ^ 10) ^ 15 := by
  obtain ⟨Φ, hΦ⟩ := exists_swap (fun τ : Fin N → Fq => ∃ p, Found n m τ p) (reslot n m off)
    (fun _ _ ⟨p, h⟩ => ⟨p, h.reslot hn hN⟩) (fun _ _ _ ⟨_, h⟩ => reslot_reslot hn hN h)
    (fun _ ⟨_, h⟩ => exists_reslot hm h) fun _ _ _ ⟨_, h⟩ => reslot_inj hn hN hm h
  rw [← share_fst (D := Slots), ← share_equiv Φ, ← share_fails]
  refine (share_mono ?_).trans ((share_snd (T := Fin N → Fq) _).trans_le (share_run (off := 0) Fails (N := 2830) le_rfl 15))
  rintro ⟨τ, ε⟩ ⟨p, h, hs⟩
  rw [hΦ] at h hs
  have g : ∃ p, Found n m τ p := by
    by_contra g
    rw [if_neg g] at h
    exact g ⟨p, h⟩
  rw [if_pos g] at h hs
  obtain ⟨p', h'⟩ := g
  obtain rfl : p = p' := Option.some.inj (h.symm.trans (h'.reslot hn hN))
  refine (places_none (by norm_num) hs).trans (tally_mono fun k hk hsq => ?_)
  have hk := mem_range.1 hk
  rw [not_not, reslot_scale hn hN hk] at hsq
  rw [zero_add]
  by_contra hf
  obtain ⟨h0, hq⟩ := not_or.1 hf
  refine (slotX_iff (β := fun i => bitVal (nth (reslot n m off τ ε) (p i))) (s := k) (nth ε k).2.2 fun j hj => 
    reslot_bit hn hN hm h' hk hj).2 (not_le.1 hq) ?_
  obtain ⟨r, hr⟩ := hsq
  exact ⟨r / (nth ε k).1, by field_simp; linear_combination hr⟩
end
end Gyre.Circuit
