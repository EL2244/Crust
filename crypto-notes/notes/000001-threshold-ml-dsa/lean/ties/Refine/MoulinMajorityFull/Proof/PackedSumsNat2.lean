import Refine.MoulinMajorityFull.Proof.PackedShapeTurn
import Refine.MoulinMajorityFull.Proof.PackedSumsNat
import Refine.MoulinMajorityFull.Proof.Game.Run.DealPlaces
open MoulinMajority.Check MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open MoulinMajority MoulinMajority.Packed Finset
variable {G : Setup} {t : MoulinMajority.Task G}

theorem width_pos (ht : Ok t) : 0 < Packed.width t := by
  have h := seat_counts ht; simp only [deg] at h; unfold Packed.width; omega

theorem dealingsN_pos {w : ℕ} (hw : 0 < w) (c : ℕ) : dealingsN w c = ceilDiv c w := by
  unfold dealingsN; rw [if_neg (by omega)]

theorem sum_filter_map (L : List ℕ) (p : ℕ → Bool) (f : ℕ → ℕ) :
    ((L.filter p).map f).sum = (L.map fun g => if p g then f g else 0).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => by_cases h : p a <;> simp [h, ih]

theorem map_getD_range {α : Type} (L : List α) (d : α) : (List.range L.length).map (fun j => L.getD j d) = L := by
  apply List.ext_getElem (by simp)
  intro n h1 h2
  simp [List.getElem?_eq_getElem h2]

theorem told_sub (b : Bool) (i : Party G) (g : ℕ) {x : Party G} (h : x ∈ toldParties t b i g) : x ∈ openParties t b g := by
  unfold toldParties at h
  dsimp only at h
  split_ifs at h <;> first | exact h | exact List.mem_of_mem_erase h | exact List.mem_of_mem_tail h

theorem opened_rfl (b : Bool) (g : ℕ) :
    openParties t b g = ((holders t b).rotate g).take ((holders t b).length - degree t b - 1) := rfl

theorem sums_count (ht : Ok t) (b : Bool) {p : ℕ} (hp : p < (holders t b).length) (q : Bool) (c : ℕ) :
    (((List.range (dealingsN (Packed.width t) c)).filter fun g =>
        decide (turnPlace (holders t b).length p g < (holders t b).length - degree t b - 1)).map
      (servedN (Packed.width t) c)).sum = (gotAt t ((holders t b)[p]) 2 (b, q, c)).length := by
  have hw := width_pos ht
  have hnd := Packed.seats_nodup (t := t) b
  rw [sum_filter_map, sum_range_list, dealingsN_pos hw]
  have e : (gotAt t ((holders t b)[p]) 2 (b, q, c)).length =
      #((Finset.range c).filter fun n => (holders t b)[p] ∈ openParties t b (n / Packed.width t)) := by
    rw [← countP_range, List.countP_eq_length_filter]
    rfl
  rw [e, card_by_dealing hw (fun g => (holders t b)[p] ∈ openParties t b g)]
  apply Finset.sum_congr rfl
  intro g _
  simp only [opened_rfl, mem_rotate_take hnd hp, decide_eq_true_eq]

theorem tellsN_count (ht : Ok t) (b : Bool) {i : Party G} (hi : i ∈ t.parties) {a : ℕ} (ha : (sPts t).getD a 0 = G.point i)
    {jj : ℕ} (hj : jj < (holders t b).length) (D : ℕ) :
    tellsN (sPts t) ((holders t b).map G.point) (degree t b) D a jj =
      (List.range D).countP fun g => decide ((holders t b)[jj] ∈ toldParties t b i g) := by
  have inj := point_injOn_old ht
  have hr : 0 < (holders t b).length := by omega
  have hjo : (holders t b)[jj] ∈ t.parties := seats_sub (t := t) b (List.mem_toFinset.2 (List.getElem_mem hj))
  have hget : ((holders t b).map G.point).getD jj 0 = G.point (holders t b)[jj] := by
    rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map]
  have mem : ∀ g, G.point (holders t b)[jj] ∈ (toldParties t b i g).map G.point ↔ (holders t b)[jj] ∈ toldParties t b i g := by
    intro g
    constructor
    · intro h
      obtain ⟨x, hx, e⟩ := List.mem_map.1 h
      have hxo : x ∈ t.parties := seats_sub (t := t) b (List.mem_toFinset.2 (List.mem_rotate.1
        (List.mem_of_mem_take (told_sub b i g hx))))
      rwa [← inj hxo hjo e]
    · exact List.mem_map_of_mem
  have per : ∀ g, toldParties t b i g = toldParties t b i (g % (holders t b).length) := by
    intro g; unfold toldParties openParties; rw [List.rotate_mod]
  unfold tellsN
  rw [sum_range_list, countP_range, card_periodic hr _ (fun g => by rw [per g]) D, List.length_map]
  apply Finset.sum_congr rfl
  intro g0 _
  simp only [hget, ha, toldN_point ht b hi, mem g0]

theorem entries_count (ht : Ok t) (b q : Bool) (c : ℕ) {i : Party G} (hi : i ∈ t.parties) {a : ℕ} (ha : a < (sPts t).length)
    (hai : (sPts t).getD a 0 = G.point i) :
    (startsN (sPts t) ((holders t b).map G.point) (degree t b) (dealingsN (Packed.width t) c)).getD
        (((holders t b).length + 1) * a + (holders t b).length) 0 -
      (startsN (sPts t) ((holders t b).map G.point) (degree t b) (dealingsN (Packed.width t) c)).getD
        (((holders t b).length + 1) * a) 0 = (toldAt t i (b, q, c)).length := by
  have hw := width_pos ht
  set r := (holders t b).length with hr
  set D := dealingsN (Packed.width t) c
  have hlen : (startsN (sPts t) ((holders t b).map G.point) (degree t b) D).length = (r + 1) * (sPts t).length := by
    simp [startsN, hr]
  have at1 : (r + 1) * a + r < (r + 1) * (sPts t).length := by
    have : (r + 1) * (a + 1) ≤ (r + 1) * (sPts t).length := Nat.mul_le_mul_left _ ha
    rw [Nat.mul_add, Nat.mul_one] at this; omega
  have at0 : (r + 1) * a < (r + 1) * (sPts t).length := by omega
  have d1 : ((r + 1) * a + r) / (r + 1) = a := by
    rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
  have m1 : ((r + 1) * a + r) % (r + 1) = r := by
    rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have d0 : (r + 1) * a / (r + 1) = a := by rw [Nat.mul_comm, Nat.mul_div_cancel _ (by omega)]
  have m0 : (r + 1) * a % (r + 1) = 0 := by rw [Nat.mul_comm, Nat.mul_mod_left]
  rw [List.getD_eq_getElem _ _ (hlen ▸ at1), List.getD_eq_getElem _ _ (hlen ▸ at0)]
  simp only [startsN, List.getElem_map, List.getElem_range, List.length_map, ← hr, d1, m1, d0, m0, List.range_zero,
    List.map_nil, List.sum_nil, Nat.add_zero, Nat.add_sub_cancel_left]
  rw [sum_range_list]
  have step : ∀ jj ∈ Finset.range r, tellsN (sPts t) ((holders t b).map G.point) (degree t b) D a jj =
      (fun j => (List.range D).countP fun g => decide (j ∈ toldParties t b i g)) ((holders t b).getD jj i) := by
    intro jj hjj
    have hj : jj < r := Finset.mem_range.1 hjj
    rw [tellsN_count ht b hi hai hj D, List.getD_eq_getElem _ _ hj]
  have e2 : ∀ F : Party G → ℕ, (List.range r).map (fun x => F ((holders t b).getD x i)) = (holders t b).map F := by
    intro F
    conv_rhs => rw [← map_getD_range (holders t b) i]
    rw [List.map_map, ← hr]; rfl
  rw [Finset.sum_congr rfl step, ← sum_range_list, e2 (fun j => (List.range D).countP fun g => decide (j ∈ toldParties t b i g)),
    ← Exec.toldLen_eq, Exec.toldLen]
  have hD : D = ceilDiv c (Packed.width t) := dealingsN_pos hw c
  rw [hD]
  congr 1
  apply List.map_congr_left
  intro j _
  congr 1
  funext g
  rw [Exec.toldMarks_at]
end Refine.MoulinMajorityFull.Packed
