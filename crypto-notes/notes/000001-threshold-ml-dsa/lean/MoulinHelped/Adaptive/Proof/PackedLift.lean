import MoulinHelped.Adaptive.Static.Proof.Packed.AlgCovers
/-! # Moves of the streams of a packed batch by any family of polynomials -/
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
open MoulinMajority
namespace MoulinHelped.Adaptive.Packed
open Classical Finset Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {t : Task G} {H : Finset (Party G)} {S : SessionView G} {Z : Table G}

/-- The move leaves all streams with a corrupt party. -/
def Quiet (Z : Table G) : Prop := ∀ i, ∀ c ∈ G.corrupt, Z i c = 0 ∧ Z c i = 0
/-- In the use u the dealers of H move their streams so that the outputs move by the polynomials R. -/
def Lifts (t : Task G) (H : Finset (Party G)) (Z : Table G) (u : Use) (R : ℕ → Vals) : Prop :=
  ∀ i ∈ t.parties, ∀ c ∈ t.parties, c ≠ i → ∀ g, nth (Z i c u) g = coverCurve t H R i g (G.point c)
theorem coverCurve_deg' {F : ℕ} {R : ℕ → Vals} (hR : Deg F R) (i : Party G) (g : ℕ) : Deg F (coverCurve t H R i g) := by
  unfold coverCurve
  by_cases hiH : i ∈ H
  · simp only [hiH, if_true]; exact coverMove_deg hR i g
  · simp only [hiH, if_false]; exact Deg.zero _
theorem coverCurve_zero {R : ℕ → Vals} {e : ℕ} (h : ∀ n, (R e n).1 = 0) (i : Party G) (g : ℕ) : (coverCurve t H R i g e).1 = 0 := by
  unfold coverCurve coverMove
  split_ifs
  · rw [cut_pair]; split_ifs
    · simp only [leadL, lead, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_sum, smul_eq_mul, Prod.fst_mul, h, mul_zero, sum_const_zero]
    · rfl
  · rfl
theorem outputs_lift (st : Setting t H S) (R : ℕ → Vals) (e : ℕ) {n : ℕ} (hn : n / width t < 2 ^ 21) :
    outputs t (fun i g => coverCurve t H R i g e) n = R e n := by
  unfold outputs
  rw [← sum_subset (st.honest.trans sdiff_subset) (fun i _ hi => by simp [coverCurve, hi]),
    ← sum_leads st.ok.setup st.ok st.honest st.card (R e) hn]
  exact sum_congr rfl fun i hi => by simp only [coverCurve, hi, if_true]; rfl
variable (st : Setting t H S) (hq : Quiet Z) (T : Table G) {j : Party G} (hj : j ∈ t.parties \ G.corrupt)
include st hq hj
section
variable {b : Bool} {R : ℕ → Vals} (hR : Deg (degree t b) R) (hZ : Lifts t H Z (.point b) R)
include hR hZ
theorem poly_lift (g e : ℕ) : poly t j (S.holds (T + Z) j) b e g = poly t j (S.holds T j) b e g + coverCurve t H R j g e :=
  poly_move st.ok.setup st.ok st.keyed T Z hj b g (coverCurve_deg' hR j g)
    (fun c hc hci => ⟨hq j c, hZ j (mem_sdiff.1 hj).1 c hc hci g⟩) e
theorem entry_lift : entry t j (S.holds (T + Z) j) b = entry t j (S.holds T j) b := by
  funext c
  unfold entry
  congr 1
  funext g
  split_ifs with hc
  · obtain ⟨hco, hcj⟩ : c ∈ t.parties ∧ c ≠ j := by
      have := (fixers st.ok b j g).1 (List.mem_toFinset.2 hc)
      exact ⟨seats_sub b (mem_of_mem_erase this), ne_of_mem_erase this⟩
    rw [poly_lift st hq T hj hR hZ, nth_fst_move st.keyed T _ hj hco (Ne.symm hcj) (hq j c), Pi.add_apply,
      hZ j (mem_sdiff.1 hj).1 c hco hcj]
    ring
  · rfl
theorem points_lift (hjb : j ∈ dealtTo t b) :
    points t j (S.holds (T + Z) j) b = points t j (S.holds T j) b + cut (count t b) (R (G.point j)) := by
  have hout : outputs t (fun i => if i = j then poly t j (S.holds (T + Z) j) b (G.point j)
        else nth (((S.holds (T + Z) j).streams i).2 (.point b))) =
      outputs t (fun i => if i = j then poly t j (S.holds T j) b (G.point j) else nth (((S.holds T j).streams i).2 (.point b))) +
      outputs t (fun i g => coverCurve t H R i g (G.point j)) := by
    funext n
    simp only [outputs, Pi.add_apply, ← sum_add_distrib, ← mul_add]
    refine sum_congr rfl fun i hi => ?_
    congr 1
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, if_pos rfl]
      exact poly_lift st hq T hj hR hZ _ _
    · simp only [if_neg hij]
      rw [nth_snd_move st.keyed T _ hj hi (Ne.symm hij) (hq j i), Pi.add_apply, hZ i hi j (mem_sdiff.1 hj).1 (Ne.symm hij)]
  have e1 : cut (count t b) (outputs t (fun i g => coverCurve t H R i g (G.point j))) = cut (count t b) (R (G.point j)) :=
    cut_congr_lt fun n hn => outputs_lift st R _ (lt_of_le_of_lt (Nat.div_le_self _ _) (by have := count_small st.sized b; omega))
  have hh : (S.holds (T + Z) j).received = (S.holds T j).received := rfl
  unfold points
  rw [if_pos hjb, if_pos hjb, hh, hout, cut_plus (count t b), e1, ← add_assoc, cut_plus (place t b 11, _), cut_place]
end
variable {R : Bool → ℕ → Vals} (hR : ∀ b, Deg (degree t b) (R b)) (hZ : ∀ b, Lifts t H Z (.point b) (R b))
  (h0 : ∀ b s, s = 0 ∨ b = false ∧ s < t.slots → R b (slotAt s) = 0)
include hR hZ h0
theorem tie_lift (g : ℕ) {s : ℕ} (hs : s < t.slots) : tie t j (S.holds (T + Z) j) g s = tie t j (S.holds T j) g s := by
  obtain ⟨hck, -⟩ := st.sized.units
  have hc0 : 0 < polysPerUnit t := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hck; omega
  unfold tie
  split_ifs with h1 h2
  · refine unmix_congr fun v hv => ?_
    have hvk : v / polysPerUnit t < t.slots := by
      rcases hv with hv | rfl
      · exact (Nat.div_lt_iff_lt_mul hc0).2 (by rw [mul_comm]; omega)
      · rw [Nat.mul_add_div hc0, Nat.div_eq_of_lt (Nat.mod_lt _ hc0), add_zero]; exact hs
    rw [poly_lift st hq T hj (hR _) (hZ _), Prod.fst_add, coverCurve_zero fun n => by rw [h0 false _ (.inr ⟨rfl, hvk⟩)]; rfl, add_zero]
  · rw [poly_lift st hq T hj (hR _) (hZ _), Prod.fst_add,
      coverCurve_zero fun n => by rw [show R true 0 = 0 from h0 true 0 (.inl rfl)]; rfl, add_zero]
  · rfl
variable {V : ℕ → Vals} (hV : Deg (#t.parties - 1) V) (hY : Lifts t H Z (.deal false) V) (v0 : ∀ s < t.slots, ∀ n, (V (slotAt s) n).1 = 0)
include hV hY v0
theorem cover_lift (g : ℕ) {c : Party G} (hc : c ∈ t.parties) :
    (cover t j (S.holds (T + Z) j) c g).1 = (cover t j (S.holds T j) c g).1 + (coverCurve t H V j g (G.point c)).1 := by
  have hG := st.ok.setup
  have ht := st.ok
  have hz : ∀ i ∈ t.parties, i ≠ j → nth (((S.holds (T + Z) j).streams i).1 (.deal false)) g =
      nth (((S.holds T j).streams i).1 (.deal false)) g + coverCurve t H V j g (G.point i) := fun i hi hij => by
    rw [nth_fst_move st.keyed T _ hj hi (Ne.symm hij) (hq j i), Pi.add_apply, hY j (mem_sdiff.1 hj).1 i hi hij]
  by_cases hci : c = j
  swap
  · unfold cover; simp only [if_neg hci]; rw [hz c hc hci, Prod.fst_add]
  subst hci
  have hk := (seat_counts ht).2.1
  have hm := (seat_counts ht).2.2.2.1
  have htie := tie_lift st hq T hj hR hZ h0 g (s := 0) (by omega)
  have hE0 : (coverCurve t H V c g 0).1 = 0 := coverCurve_zero (v0 0 (by omega)) c g
  have hsum : ∑ j ∈ t.parties, (weightIn t.parties j).1 * (coverCurve t H V c g (G.point j)).1 = (coverCurve t H V c g 0).1 := by
    have h := through_deg (point_injOn_old ht) (fun a _ => (point_le hG a).2) (by omega) (coverCurve_deg (H := H) hV c g) 0
    rw [← h, through, Prod.fst_sum]
    exact sum_congr rfl fun j hj => by rw [weightIn, if_pos hj, smul_eq_mul, Prod.fst_mul]
  rw [← add_sum_erase _ _ hc, hE0] at hsum
  have hw := weightIn_ne hG ht hc
  have hB : ∑ j ∈ t.parties.erase c, (weightIn t.parties j).1 * (nth (((S.holds (T + Z) c).streams j).1 (.deal false)) g).1 =
      ∑ j ∈ t.parties.erase c, (weightIn t.parties j).1 * (nth (((S.holds T c).streams j).1 (.deal false)) g).1 +
      ∑ j ∈ t.parties.erase c, (weightIn t.parties j).1 * (coverCurve t H V c g (G.point j)).1 := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j hj => by rw [hz j (mem_of_mem_erase hj) (ne_of_mem_erase hj), Prod.fst_add, mul_add]
  have hB' : ∑ j ∈ t.parties.erase c, (weightIn t.parties j).1 * (coverCurve t H V c g (G.point j)).1 =
      -((weightIn t.parties c).1 * (coverCurve t H V c g (G.point c)).1) := by
    linear_combination hsum
  rw [own_cover_fst, own_cover_fst, htie, hB, hB']
  have key : ∀ a x y e : Moulin.Fp, a ≠ 0 → a⁻¹ * (x - (y + -(a * e))) = a⁻¹ * (x - y) + e := fun a x y e ha => by
    rw [show x - (y + -(a * e)) = (x - y) + a * e by ring, mul_add, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
  exact key _ _ _ _ hw
theorem toldCovers_lift : toldCovers t j (S.holds (T + Z) j) = toldCovers t j (S.holds T j) := by
  have hG := st.ok.setup
  have ht := st.ok
  have hk := (seat_counts ht).2.1
  have hm := (seat_counts ht).2.2.2.1
  unfold toldCovers
  refine cut_congr_lt fun n hn => ?_
  have hs : n % (t.slots - 1) + 1 < t.slots := by have := Nat.mod_lt n (show 0 < t.slots - 1 by omega); omega
  simp only [ofP]
  refine Prod.ext ?_ rfl
  dsimp only
  rw [tie_lift st hq T hj hR hZ h0 _ hs]
  have key : (through G.point t.parties (cover t j (S.holds (T + Z) j)) (slotAt (n % (t.slots - 1) + 1)) (n / (t.slots - 1))).1 =
      (through G.point t.parties (cover t j (S.holds T j)) (slotAt (n % (t.slots - 1) + 1)) (n / (t.slots - 1))).1 +
        (coverCurve t H V j (n / (t.slots - 1)) (slotAt (n % (t.slots - 1) + 1))).1 := by
    rw [← through_deg (point_injOn_old ht) (fun a _ => (point_le hG a).2) (by omega) (coverCurve_deg (H := H) hV j _) (slotAt _)]
    simp only [through, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Prod.fst_sum, Prod.fst_mul, ← sum_add_distrib, ← mul_add]
    exact sum_congr rfl fun c hc => by rw [cover_lift st hq T hj hR hZ h0 hV hY v0 _ hc]
  rw [key, coverCurve_zero (v0 _ hs), add_zero]
theorem covers_lift {n : ℕ} (hn : n < width t * coverDealings t) :
    covers t j (S.holds (T + Z) j) n = covers t j (S.holds T j) n + (V (G.point j) n).1 := by
  have hw := width_two st.ok
  have hcov : coverDealings t ≤ 2 ^ 21 := st.sized.counts.2.2.2.2.2.1
  have hg : n / width t < coverDealings t := (Nat.div_lt_iff_lt_mul (by omega)).2 (by rw [mul_comm]; exact hn)
  have hjo := (mem_sdiff.1 hj).1
  rw [← outputs_lift st V (G.point j) (n := n) (by omega)]
  unfold covers outputs
  simp only [Prod.fst_sum, Prod.fst_mul, ← sum_add_distrib, ← mul_add]
  refine sum_congr rfl fun c hc => ?_
  congr 1
  by_cases hcj : c = j
  · subst hcj
    simp only [↓reduceIte]
    exact cover_lift st hq T hj hR hZ h0 hV hY v0 _ hc
  · simp only [if_neg hcj]
    rw [nth_snd_move st.keyed T _ hj hc (Ne.symm hcj) (hq j c), Pi.add_apply, hY c hc j hjo (Ne.symm hcj), Prod.fst_add]
end MoulinHelped.Adaptive.Packed
