import Refine.MoulinMajorityFull.Proof.PackedDealNat
import Refine.MoulinMajorityFull.Proof.PackedShapeIs
import MoulinMajority.Proof.Packed.AlgSeats
open MoulinMajority.Check
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open MoulinMajority MoulinMajority.Packed Finset
variable {G : Setup} {t : MoulinMajority.Task G}

theorem countP_range (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    (List.range n).countP (fun g => decide (P g)) = #((Finset.range n).filter P) := by
  rw [Finset.card_def, Finset.filter_val, ← Multiset.countP_eq_card_filter]; rfl

theorem sum_range_list (f : ℕ → ℕ) (n : ℕ) : ((List.range n).map f).sum = ∑ g ∈ Finset.range n, f g := by
  rw [Finset.sum_eq_multiset_sum, Finset.range_val, Multiset.range, Multiset.map_coe, Multiset.sum_coe]

theorem openN_map (L : List (Party G)) (degree g : ℕ) :
    openN (L.map G.point) degree g = ((L.rotate g).take (L.length - degree - 1)).map G.point := by
  unfold openN; rw [List.map_take, List.map_rotate, List.length_map]

theorem toldN_point (ht : Ok t) (b : Bool) {i : Party G} (hi : i ∈ t.parties) (g : ℕ) :
    toldN ((holders t b).map G.point) (Packed.degree t b) (G.point i) g = (toldParties t b i g).map G.point := by
  have inj := point_injOn_old ht
  have sub : ∀ j ∈ holders t b, j ∈ t.parties := fun j hj => seats_sub (t := t) b (List.mem_toFinset.2 hj)
  have hOL : ∀ j ∈ openParties t b g, j ∈ t.parties := fun j hj =>
    sub j (List.mem_rotate.1 (List.mem_of_mem_take hj))
  have hOnd : (openParties t b g).Nodup := (List.nodup_rotate.2 (Packed.seats_nodup (t := t) b)).sublist (List.take_sublist _ _)
  have memL : G.point i ∈ (holders t b).map G.point ↔ i ∈ holders t b := by
    constructor
    · intro h; obtain ⟨j, hj, e⟩ := List.mem_map.1 h; rwa [← inj (sub j hj) hi e]
    · exact List.mem_map_of_mem
  have memO : G.point i ∈ (openParties t b g).map G.point ↔ i ∈ openParties t b g := by
    constructor
    · intro h; obtain ⟨j, hj, e⟩ := List.mem_map.1 h; rwa [← inj (hOL j hj) hi e]
    · exact List.mem_map_of_mem
  have hopen : openN ((holders t b).map G.point) (Packed.degree t b) g = (openParties t b g).map G.point := by
    rw [openN_map]; rfl
  have hmnd : ((openParties t b g).map G.point).Nodup :=
    hOnd.map_on fun x hx y hy e => inj (hOL x hx) (hOL y hy) e
  dsimp only [toldN, toldParties]
  rw [hopen]
  by_cases h1 : i ∈ holders t b
  · have h1' : G.point i ∈ (holders t b).map G.point := memL.2 h1
    simp only [h1, h1', not_true_eq_false, if_false]
    by_cases h2 : i ∈ openParties t b g
    · have h2' : G.point i ∈ (openParties t b g).map G.point := memO.2 h2
      simp only [h2, h2', if_true]
      rw [hmnd.erase_eq_filter, hOnd.erase_eq_filter, List.filter_map]
      congr 1
      apply List.filter_congr
      intro j hj
      have e : G.point j = G.point i ↔ j = i := ⟨fun e => inj (hOL j hj) hi e, fun e => e ▸ rfl⟩
      rw [Function.comp_apply, Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne, Ne, Ne, e]
    · have h2' : G.point i ∉ (openParties t b g).map G.point := fun h => h2 (memO.1 h)
      simp only [h2, h2', if_false]
      exact (List.map_tail ..).symm
  · have h1' : G.point i ∉ (holders t b).map G.point := fun h => h1 (memL.1 h)
    simp only [h1, h1', not_false_eq_true, if_true]

theorem card_mod_fiber {r : ℕ} (hr : 0 < r) {g0 : ℕ} (hg0 : g0 < r) (D : ℕ) :
    #((Finset.range D).filter fun g => g % r = g0) = turnsN r D g0 := by
  have key : ∀ q, q < turnsN r D g0 ↔ g0 + r * q < D := by
    intro q
    unfold turnsN
    split_ifs with h
    · constructor
      · intro h'; omega
      · intro h'; generalize r * q = v at h'; omega
    · rw [per_def, Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hr, Nat.add_mul, one_mul, Nat.mul_comm q r]
      generalize r * q = v
      omega
  have e : (Finset.range D).filter (fun g => g % r = g0) = (Finset.range (turnsN r D g0)).image (fun q => g0 + r * q) := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hg, hm⟩
      have h0 := Nat.mod_add_div g r
      rw [hm] at h0
      exact ⟨g / r, (key _).2 (by rw [h0]; exact hg), h0⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨(key q).1 hq, by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hg0]⟩
  rw [e, Finset.card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_left hr (Nat.add_left_cancel h)),
    Finset.card_range]

theorem card_periodic {r : ℕ} (hr : 0 < r) (P : ℕ → Prop) [DecidablePred P] (hP : ∀ g, P g ↔ P (g % r)) (D : ℕ) :
    #((Finset.range D).filter P) = ∑ g0 ∈ Finset.range r, if P g0 then turnsN r D g0 else 0 := by
  rw [Finset.card_eq_sum_card_fiberwise (f := (· % r)) (t := Finset.range r)
    (fun g _ => Finset.mem_range.2 (Nat.mod_lt g hr))]
  apply Finset.sum_congr rfl
  intro g0 hg0
  rw [Finset.mem_range] at hg0
  rw [Finset.filter_filter]
  split_ifs with h
  · rw [← card_mod_fiber hr hg0 D]
    congr 1
    apply Finset.filter_congr
    intro g _
    constructor
    · exact fun h' => h'.2
    · intro h'; exact ⟨(hP g).2 (h' ▸ h), h'⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro g _ ⟨h1, h2⟩
    have h3 := (hP g).1 h1
    rw [h2] at h3
    exact h h3

def servedN (w c g : ℕ) : ℕ := if c ≤ g * w then 0 else if c - g * w < w then c - g * w else w

theorem card_div_fiber {w : ℕ} (hw : 0 < w) (c g : ℕ) : #((Finset.range c).filter fun n => n / w = g) = servedN w c g := by
  have e : (Finset.range c).filter (fun n => n / w = g) = Finset.Ico (g * w) (min c (g * w + w)) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, lt_min_iff]
    constructor
    · rintro ⟨hn, rfl⟩
      exact ⟨Nat.div_mul_le_self n w, hn, by
        have := Nat.lt_div_mul_add (a := n) hw
        rw [Nat.mul_comm] at this ⊢; linarith [Nat.div_mul_le_self n w]⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h2, ?_⟩
      apply le_antisymm
      · rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hw]; rw [Nat.succ_mul]; exact h3
      · exact (Nat.le_div_iff_mul_le hw).2 h1
  rw [e, Nat.card_Ico, servedN]
  split_ifs with h1 h2 <;> omega

theorem card_by_dealing {w : ℕ} (hw : 0 < w) (P : ℕ → Prop) [DecidablePred P] (c : ℕ) :
    #((Finset.range c).filter fun n => P (n / w)) = ∑ g ∈ Finset.range (ceilDiv c w), if P g then servedN w c g else 0 := by
  rw [Finset.card_eq_sum_card_fiberwise (f := (· / w)) (t := Finset.range (ceilDiv c w)) (fun n hn => by
    have hn : n < c := Finset.mem_range.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hn)).1
    apply Finset.mem_coe.2
    show n / w ∈ Finset.range (ceilDiv c w)
    rw [Finset.mem_range, per_def, Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hw, Nat.add_mul, one_mul]
    have := Nat.div_mul_le_self n w
    omega)]
  apply Finset.sum_congr rfl
  intro g _
  rw [Finset.filter_filter]
  split_ifs with h
  · rw [← card_div_fiber hw c g]
    congr 1
    apply Finset.filter_congr
    intro n _
    constructor
    · exact fun h' => h'.2
    · intro h'; exact ⟨h' ▸ h, h'⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro n _ ⟨h1, h2⟩
    exact h (h2 ▸ h1)
end Refine.MoulinMajorityFull.Packed
