-- Counterpart under static corruption: `MoulinHelped.Proof.Packed.AlgCovers`.
import MoulinHelped.Adaptive.Static.Proof.Packed.AlgTies
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Packed
open Classical Finset Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {t : Task G} {H : Finset (Party G)} {S : SessionView G}

theorem coverCurve_deg {D : ℕ → Vals} (hDd : Deg (#t.parties - 1) D) (i : Party G) (g : ℕ) :
    Deg (#t.parties - 1) (coverCurve t H D i g) := by
  unfold coverCurve
  by_cases hiH : i ∈ H
  · simp only [hiH, if_true]; exact coverMove_deg hDd i g
  · simp only [hiH, if_false]; exact Deg.zero _
theorem coverCurve_slot (st : Setting t H S) (δ : Bool → Vals) {D : ℕ → Vals}
    (hslot : ∀ s < t.slots, ∀ n < width t * coverDealings t, (D (slotAt s) n).1 = tieMove t δ s n) (i : Party G) {g : ℕ}
    (hg : g < coverDealings t) {s : ℕ} (hs : s < t.slots) :
    (coverCurve t H D i g (slotAt s)).1 = if i ∈ H then tieShift t H δ i g s else 0 := by
  have hcov : coverDealings t ≤ 2 ^ 21 := st.sized.counts.2.2.2.2.2.1
  unfold coverCurve
  split_ifs with hiH
  · unfold coverMove tieShift
    rw [cut_pair, if_pos (by omega)]
    simp only [leadL, lead, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_sum, smul_eq_mul, Prod.fst_mul]
    refine sum_congr rfl fun r hr => ?_
    have := Nat.mul_le_mul_left (width t) (Nat.succ_le_of_lt hg)
    rw [Nat.mul_succ] at this
    rw [hslot s hs _ (by have := mem_range.1 hr; omega)]
  · rfl
theorem weightIn_ne (hG : G.Ok) (ht : Ok t) {i : Party G} (hi : i ∈ t.parties) : (weightIn t.parties i).1 ≠ 0 := by
  rw [weightIn, if_pos hi, weight, Prod.fst_prod]
  refine prod_ne_zero_iff.2 fun b hb => ?_
  have hb' : b ∈ t.parties.erase i := by convert hb
  have hbi := ne_of_mem_erase hb'
  have hbo := mem_of_mem_erase hb'
  have h1 := point_le hG b
  have h2 := point_le hG i
  have hne : G.point i ≠ G.point b := fun e => hbi (point_injOn_old ht hbo hi e.symm)
  simp only [Prod.fst_mul, Prod.fst_sub, Prod.fst_natCast, Prod.fst_inv, Nat.cast_zero, zero_sub]
  refine mul_ne_zero (neg_ne_zero.2 ?_) (inv_ne_zero (sub_ne_zero.2 (natCast_ne_P255 hne (by omega) (by omega))))
  simpa using natCast_ne_P255 (b := 0) (by omega) (by omega) (by omega)

theorem own_cover_fst (i : Party G) (o : PartyState G) (g : ℕ) : (cover t i o i g).1 = ((weightIn t.parties i).1)⁻¹ *
    (tie t i o g 0 - ∑ j ∈ t.parties.erase i, (weightIn t.parties j).1 * (nth ((o.streams j).1 (.deal false)) g).1) := by
  unfold cover
  simp [ofP, Finset.sum_apply, Prod.fst_sum]
theorem cover_moved (st : Setting t H S) (T : Table G) (δ : Bool → Vals) {D : ℕ → Vals} (hDd : Deg (#t.parties - 1) D)
    (hD : ∀ c ∈ t.parties ∩ G.corrupt, D (G.point c) = 0)
    (hslot : ∀ s < t.slots, ∀ n < width t * coverDealings t, (D (slotAt s) n).1 = tieMove t δ s n)
    {i : Party G} (hi : i ∈ t.parties \ G.corrupt) {g : ℕ} (hg : g < coverDealings t) {c : Party G} (hc : c ∈ t.parties) :
    (cover t i (S.holds (T + shiftP t H δ + veilP t H D) i) c g).1 =
      (cover t i (S.holds T i) c g).1 + (coverCurve t H D i g (G.point c)).1 := by
  have hG := st.ok.setup
  have ht := st.ok
  have hz : ∀ j ∈ t.parties, j ≠ i → nth (((S.holds (T + shiftP t H δ + veilP t H D) i).streams j).1 (.deal false)) g =
      nth (((S.holds T i).streams j).1 (.deal false)) g + coverCurve t H D i g (G.point j) := fun j hj hji => by
    rw [add_assoc, nth_fst_move st.keyed T _ hi hj (Ne.symm hji) (both_streams st δ hD i g j hj hji).1, Pi.add_apply,
      (both_streams st δ hD i g j hj hji).2.2]
  by_cases hci : c = i
  swap
  · unfold cover; simp only [if_neg hci]; rw [hz c hc hci, Prod.fst_add]
  subst hci
  have hk := (seat_counts ht).2.1
  have hm := (seat_counts ht).2.2.2.1
  have htie := tie_move st T δ hD hi g (s := 0) (by omega)
  have hE0 : (coverCurve t H D c g 0).1 = if c ∈ H then tieShift t H δ c g 0 else 0 := coverCurve_slot st δ hslot c hg (s := 0) (by omega)
  have hsum : ∑ j ∈ t.parties, (weightIn t.parties j).1 * (coverCurve t H D c g (G.point j)).1 = (coverCurve t H D c g 0).1 := by
    have h := through_deg (point_injOn_old ht) (fun a _ => (point_le hG a).2) (by omega) (coverCurve_deg (H := H) hDd c g) 0
    rw [← h, through, Prod.fst_sum]
    exact sum_congr rfl fun j hj => by rw [weightIn, if_pos hj, smul_eq_mul, Prod.fst_mul]
  rw [← add_sum_erase _ _ hc, hE0] at hsum
  have hw := weightIn_ne hG ht hc
  have hB : ∑ j ∈ t.parties.erase c, (weightIn t.parties j).1 *
        (nth (((S.holds (T + shiftP t H δ + veilP t H D) c).streams j).1 (.deal false)) g).1 =
      ∑ j ∈ t.parties.erase c, (weightIn t.parties j).1 * (nth (((S.holds T c).streams j).1 (.deal false)) g).1 +
      ∑ j ∈ t.parties.erase c, (weightIn t.parties j).1 * (coverCurve t H D c g (G.point j)).1 := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j hj => by rw [hz j (mem_of_mem_erase hj) (ne_of_mem_erase hj), Prod.fst_add, mul_add]
  have hB' : ∑ j ∈ t.parties.erase c, (weightIn t.parties j).1 * (coverCurve t H D c g (G.point j)).1 =
      (if c ∈ H then tieShift t H δ c g 0 else 0) - (weightIn t.parties c).1 * (coverCurve t H D c g (G.point c)).1 := by
    rw [← hsum]; ring
  rw [own_cover_fst, own_cover_fst, htie, hB, hB']
  have key : ∀ a x y z e : Moulin.Fp, a ≠ 0 → a⁻¹ * (x + z - (y + (z - a * e))) = a⁻¹ * (x - y) + e := fun a x y z e ha => by
    rw [show x + z - (y + (z - a * e)) = (x - y) + a * e by ring, mul_add, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
  exact key _ _ _ _ _ hw

theorem toldCovers_moved (st : Setting t H S) (T : Table G) (δ : Bool → Vals) {D : ℕ → Vals} (hDd : Deg (#t.parties - 1) D)
    (hD : ∀ c ∈ t.parties ∩ G.corrupt, D (G.point c) = 0)
    (hslot : ∀ s < t.slots, ∀ n < width t * coverDealings t, (D (slotAt s) n).1 = tieMove t δ s n)
    {j : Party G} (hj : j ∈ t.parties \ G.corrupt) :
    toldCovers t j (S.holds (T + shiftP t H δ + veilP t H D) j) = toldCovers t j (S.holds T j) := by
  have hG := st.ok.setup
  have ht := st.ok
  have hk := (seat_counts ht).2.1
  have hm := (seat_counts ht).2.2.2.1
  unfold toldCovers
  refine cut_congr_lt fun n hn => ?_
  have hn' : n < (t.slots - 1) * coverDealings t := by simpa using hn
  have hg : n / (t.slots - 1) < coverDealings t := (Nat.div_lt_iff_lt_mul (by omega)).2 (by rw [mul_comm]; exact hn')
  have hs : n % (t.slots - 1) + 1 < t.slots := by have := Nat.mod_lt n (show 0 < t.slots - 1 by omega); omega
  simp only [ofP]
  refine Prod.ext ?_ rfl
  dsimp only
  rw [tie_move st T δ hD hj _ hs]
  have key : (through G.point t.parties (cover t j (S.holds (T + shiftP t H δ + veilP t H D) j)) (slotAt (n % (t.slots - 1) + 1))
        (n / (t.slots - 1))).1 =
      (through G.point t.parties (cover t j (S.holds T j)) (slotAt (n % (t.slots - 1) + 1)) (n / (t.slots - 1))).1 +
        (coverCurve t H D j (n / (t.slots - 1)) (slotAt (n % (t.slots - 1) + 1))).1 := by
    rw [← through_deg (point_injOn_old ht) (fun a _ => (point_le hG a).2) (by omega) (coverCurve_deg (H := H) hDd j _) (slotAt _)]
    simp only [through, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Prod.fst_sum, Prod.fst_mul, ← sum_add_distrib,
      ← mul_add]
    exact sum_congr rfl fun c hc => by rw [cover_moved st T δ hDd hD hslot hj hg hc]
  rw [key, coverCurve_slot st δ hslot j hg hs]
  ring
theorem covers_moved (st : Setting t H S) (T : Table G) (δ : Bool → Vals) {D : ℕ → Vals} (hDd : Deg (#t.parties - 1) D)
    (hD : ∀ c ∈ t.parties ∩ G.corrupt, D (G.point c) = 0)
    (hslot : ∀ s < t.slots, ∀ n < width t * coverDealings t, (D (slotAt s) n).1 = tieMove t δ s n)
    {j : Party G} (hj : j ∈ t.parties \ G.corrupt) {n : ℕ} (hn : n < width t * coverDealings t) :
    covers t j (S.holds (T + shiftP t H δ + veilP t H D) j) n = covers t j (S.holds T j) n + (D (G.point j) n).1 := by
  have hG := st.ok.setup
  have ht := st.ok
  have hw := width_two ht
  have hcov : coverDealings t ≤ 2 ^ 21 := st.sized.counts.2.2.2.2.2.1
  have hg : n / width t < coverDealings t := (Nat.div_lt_iff_lt_mul (by omega)).2 (by rw [mul_comm]; exact hn)
  have hR : (D (G.point j) n).1 =
      (∑ c ∈ t.parties, (G.point c : Twin) ^ (n % width t) * coverCurve t H D c (n / width t) (G.point j)).1 := by
    rw [← sum_subset (st.honest.trans sdiff_subset) (fun c _ hc => by simp [coverCurve, hc]),
      ← sum_leads hG ht st.honest st.card (D (G.point j)) (by omega)]
    congr 1
    exact sum_congr rfl fun c hc => by simp only [coverCurve, hc, if_true]; rfl
  have hjo := (mem_sdiff.1 hj).1
  unfold covers outputs
  rw [hR]
  simp only [Prod.fst_sum, Prod.fst_mul, ← sum_add_distrib, ← mul_add]
  refine sum_congr rfl fun c hc => ?_
  congr 1
  by_cases hcj : c = j
  · subst hcj
    simp only [↓reduceIte]
    exact cover_moved st T δ hDd hD hslot hj hg hc
  · simp only [if_neg hcj]
    rw [add_assoc, nth_snd_move st.keyed T _ hj hc (Ne.symm hcj) (both_streams st δ hD j (n / width t) c hc hcj).1, Pi.add_apply,
      (both_streams st δ hD c (n / width t) j hjo (Ne.symm hcj)).2.2, Prod.fst_add]

theorem covers_move : CoversMove := fun _ _ _ _ st T δ _ hj _ hDd hD hslot =>
  ⟨toldCovers_moved st T δ hDd hD hslot hj, fun _ hn => covers_moved st T δ hDd hD hslot hj hn⟩
end MoulinHelped.Adaptive.Packed
