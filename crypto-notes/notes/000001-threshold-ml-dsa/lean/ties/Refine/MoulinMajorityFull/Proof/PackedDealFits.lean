import Refine.MoulinMajorityFull.Proof.PackedDealBounds
import Refine.MoulinMajorityFull.Proof.PackedSumsDefs
open MoulinMajority.Check MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Classical Finset Shared.Games Moulin.Proof MoulinMajority MoulinMajority.Packed
variable {G : Setup} {t : MoulinMajority.Task G}

theorem k1_le (P : Plan) : P.k1 ≤ 2 ^ 16 := by
  unfold Plan.k1
  apply Nat.pow_le_pow_right (by norm_num)
  cases h : (List.range 17).argmin (fun j => 2 ^ j + ceilDiv P.products (2 ^ j)) with
  | none => simp
  | some a => have := List.argmin_mem h; simp at this ⊢; omega

theorem products_le (ht : Ok t) : (plan t).products ≤ 2 ^ 22 := by
  have hb := bounds ht
  simp only [plan]
  have hB : polysPerVector t ≤ 11 * 128 * 32 := by
    show 11 * polysPerUnit t * t.attempts ≤ 11 * 128 * 32
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hb.2.2.2.2.2.2.2.1) hb.2.2.2.2.2.2.2.2.2.2.1
  have := hb.2.2.2.2.2.2.2.2.2.2.2
  have := hb.2.2.2.2.2.2.2.1
  have := hb.2.2.2.2.2.2.2.2.2.2.1
  apply max_le <;> omega

theorem k2_le (ht : Ok t) : (plan t).k2 ≤ 2 ^ 22 := by
  have h1 : 0 < (plan t).k1 := by unfold Plan.k1; positivity
  exact (per_le_self _ _ h1).trans (products_le ht)

theorem k12_le (ht : Ok t) : (plan t).k1 + (plan t).k2 ≤ 4097 := by
  have hP := products_le ht
  set f : ℕ → ℕ := fun j => 2 ^ j + ceilDiv (plan t).products (2 ^ j) with hf
  obtain ⟨j, hj⟩ : ∃ j, (List.range 17).argmin f = some j := by
    cases h : (List.range 17).argmin f with
    | none => simp [List.argmin_eq_none] at h
    | some j => exact ⟨j, rfl⟩
  have hk1 : (plan t).k1 = 2 ^ j := by
    show 2 ^ ((List.range 17).argmin f).getD 0 = 2 ^ j; rw [hj]; rfl
  have hk2 : (plan t).k2 = ceilDiv (plan t).products (2 ^ j) := by
    show ceilDiv (plan t).products (plan t).k1 = _; rw [hk1]
  have h11 := List.not_lt_of_mem_argmin (List.mem_range.2 (show 11 < 17 by norm_num)) (Option.mem_def.2 hj)
  have hf11 : f 11 ≤ 4097 := by
    simp only [hf, per_def]
    have : ((plan t).products + 2 ^ 11 - 1) / 2 ^ 11 ≤ 2049 := Nat.div_le_of_le_mul (by norm_num; omega)
    omega
  rw [hk1, hk2]
  have : f j ≤ f 11 := not_lt.1 h11
  simp only [hf] at this hf11
  omega

theorem width_per_le (w x : ℕ) (hw : 0 < w) : w * ceilDiv x w ≤ x + w := by
  simp only [per_def]
  have := Nat.div_mul_le_self (x + w - 1) w
  rw [Nat.mul_comm]; omega

theorem counts_le (ht : Ok t) : (count t false).1 ≤ 2 ^ 26 ∧ (count t true).1 ≤ 2 ^ 26 ∧ (count t true).2 ≤ 2 ^ 26 ∧
    coverCount t ≤ 2 ^ 26 := by
  have hb := bounds ht
  obtain ⟨hw0, hw1, -, -, hk0, hk1, hc0, hc1, hck, htr0, htr1, hT⟩ := hb
  have hca := cands_le ht
  have hB : polysPerVector t ≤ 11 * 128 * 32 := by
    show 11 * polysPerUnit t * t.attempts ≤ 11 * 128 * 32
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hc1) htr1
  have hmix : Packed.width t * mixing t ≤ polysPerUnit t * (11 * t.attempts + Packed.width t) := by
    show Packed.width t * (polysPerUnit t * ceilDiv (11 * t.attempts) (Packed.width t)) ≤ _
    rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left _ (width_per_le _ _ hw0)
  have hmix' : polysPerUnit t * (11 * t.attempts + Packed.width t) ≤ 128 * (11 * 32 + 128) :=
    Nat.mul_le_mul hc1 (by omega)
  have htied : Packed.width t * tied t ≤ 11 * polysPerUnit t * t.candidates + 242 * attemptGroups t + Packed.width t :=
    width_per_le _ _ hw0
  have hcc : 11 * polysPerUnit t * t.candidates ≤ 11 * 128 * 40 := Nat.mul_le_mul (Nat.mul_le_mul_left _ hc1) hca
  have hkt : Packed.width t * (t.slots * tied t) ≤ 63 * (11 * 128 * 40 + 242 * 16 + 128) := by
    rw [Nat.mul_left_comm]; exact Nat.mul_le_mul hk1 (by omega)
  have hk1' := k1_le (plan t)
  have hk2' := k12_le ht
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [count_plain]; omega
  · rw [count_kept]; omega
  · rw [count_kept_q]; omega
  · unfold coverCount
    rw [start_twelve, Nat.mul_add]
    have := tied_le ht
    have : Packed.width t * tied t ≤ 128 * 2 ^ 16 := Nat.mul_le_mul hw1 this
    omega

theorem pts_nodup (ht : Ok t) (b : Bool) : ((holders t b).map G.point).Nodup :=
  (Packed.seats_nodup b).map_on fun _ hx _ hy e =>
    point_injOn_old ht (seats_sub b (List.mem_toFinset.2 hx)) (seats_sub b (List.mem_toFinset.2 hy)) e

theorem pts_sub (b : Bool) : ∀ x ∈ (holders t b).map G.point, x ∈ sPts t := by
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
  have : j ∈ t.parties := seats_sub b (List.mem_toFinset.2 hj)
  exact List.mem_map.2 ⟨j, by simp [holders, Finset.mem_sort, this], rfl⟩

theorem fits_of (ht : Ok t) (b : Bool) {ct : ℕ} (hct : ct ≤ 2 ^ 26) :
    Fits (sPts t) ((holders t b).map G.point) (Packed.width t) ct := by
  have hb := bounds ht
  refine ⟨pts_nodup ht false, pts_nodup ht b, pts_sub b, ?_, hb.2.1, hct, ?_⟩
  · simp only [sPts, List.length_map, seats_length, if_false, Bool.false_eq_true]; exact hb.2.2.1
  · intro x hx
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    have := point_le ht.setup j
    omega

theorem coverings_le (ht : Ok t) : coverDealings t ≤ 2 ^ 21 := by
  have hb := bounds ht
  have hB : polysPerVector t ≤ 11 * 128 * 32 := by
    show 11 * polysPerUnit t * t.attempts ≤ 11 * 128 * 32
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hb.2.2.2.2.2.2.2.1) hb.2.2.2.2.2.2.2.2.2.2.1
  have := per_le_self (start t 12) (Packed.width t) hb.1
  have := mixing_le ht
  have := tied_le ht
  have := hb.2.2.2.2.2.2.2.2.2.2.2
  unfold coverDealings; rw [start_twelve] at *; omega
end Refine.MoulinMajorityFull.Packed
