-- Counterpart under static corruption: `MoulinHelped.Proof.AlgShift`.
import MoulinHelped.Adaptive.Static.Proof.AlgShiftBase
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset
open Moulin.Engine (nth)
variable {G : Setup} {t : Task G} {b : Bool}

theorem count_le {P : Plan} (hP : P.Fits t) (b : Bool) : (P.count t b).1 ≤ 2 ^ 22 ∧ (P.count t b).2 ≤ 2 ^ 22 := by
  obtain ⟨-, -, h1, h2, h3⟩ := hP.counts
  cases t <;> cases b <;> simp [Plan.count] at h1 ⊢ <;> omega
theorem width_two (hG : G.Ok) (ht : t.Ok) (hn : t.receivers = ∅) : 2 ≤ t.width := by
  have h1 := (width_eq hG ht).2.2 hn; have h2 := (f_lt hG ht).1; omega
def Task.reach (t : Task G) : ℕ := if t.receivers = ∅ then 2 ^ 22 else 2 ^ 21
theorem count_reach (ht : t.Ok) {P : Plan} (hP : P.Fits t) (b : Bool) : (P.count t b).1 ≤ t.reach ∧ (P.count t b).2 ≤ t.reach := by
  unfold Task.reach
  split_ifs with hn
  · exact count_le hP b
  · cases t with
    | reshare => cases b <;> simp [Plan.count]
    | _ => exact absurd rfl hn
theorem div_width (hG : G.Ok) (ht : t.Ok) {n : ℕ} (hn : n < t.reach) : n / t.width < 2 ^ 21 := by
  have h1 := (width_eq hG ht).2.1
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  unfold Task.reach at hn
  split_ifs at hn with e
  · have h := width_two hG ht e; omega
  · omega
theorem cut_congr_of {N : ℕ} {m : ℕ × ℕ} (hm : m.1 ≤ N ∧ m.2 ≤ N) {F F' : Vals} (h : ∀ n < N, F n = F' n) :
    cut m F = cut m F' := by
  funext n; simp only [cut]
  by_cases h1 : n < m.1 <;> by_cases h2 : n < m.2 <;> simp only [h1, h2, if_true, if_false] <;>
    rw [h n (by omega)]

def E (t : Task G) (A : Finset (Party G)) (g : Party G → Vals) : Vals :=
  fun n => ∑ j ∈ A, (G.point j : Twin) ^ (n % t.width) * g j (n / t.width)
theorem outputs_E (P : Plan) (s : List (Party G)) (g : Party G → Vals) : P.outputs t b s g = cut (P.count t b) (E t s.toFinset g) := rfl
theorem E_congr {A : Finset (Party G)} {g g' : Party G → Vals} (h : ∀ j ∈ A, g j = g' j) : E t A g = E t A g' := by
  funext n; exact sum_congr rfl fun j hj => by rw [h j hj]
theorem E_lead (hG : G.Ok) (ht : t.Ok) {K : Finset (Party G)} (hK : K ⊆ t.dealers.toFinset \ G.corrupt) (hKw : #K = t.width)
    (δ : Vals) (c : Twin) {A : Finset (Party G)} (hA : K ⊆ A) {n : ℕ} (hn : n < t.reach) :
    E t A (fun j => if j ∈ K then cut (2 ^ 21, 2 ^ 21) (c • fun g => lead K G.point t.width δ j g) else 0) n = c * δ n := by
  have hw := (width_eq hG ht).2.1
  have hd := div_width hG ht hn
  have hKo : K ⊆ G.members t.committee := fun j hj => old_subset ht (dealers_subset t (mem_sdiff.1 (hK hj)).1)
  have hs := sum_lead (x := G.point) (fun a ha c hc e => point_injOn hG _ (hKo ha) (hKo hc) e) (fun a _ => (point_le hG a).2)
    hKw δ (n / t.width) (Nat.mod_lt n (by omega))
  rw [Nat.div_add_mod] at hs
  unfold E
  rw [← sum_subset hA (fun j _ hj => by simp [hj]), ← hs, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  simp only [hj, if_true, cut, hd, smul_eq_mul, Pi.smul_apply]
  ext <;> simp <;> ring

theorem shift_deal (K : Finset (Party G)) (δ : Vals) {j i : Party G} (hu : t.Unseeded b j i) :
    nth (shiftL t b K δ j i (.deal b)) = if j ∈ K then -cut (2 ^ 21, 2 ^ 21) (mv t b K δ j i) else 0 := by
  have hij : i ≠ j := hu.2.2.1
  funext n
  simp only [shiftL_apply, shiftArc, hij, ne_eq, not_false_eq_true, and_true, hu, if_true, reduceCtorEq, if_false]
  split_ifs <;> simp [nth_toArc, nth_neg', nth_zero']
theorem shift_point (K : Finset (Party G)) (δ : Vals) {j i : Party G} (hij : i ≠ j) (hs : i ∈ t.seeded b j) :
    nth (shiftL t b K δ j i (.point b)) = if j ∈ K then cut (2 ^ 21, 2 ^ 21) (mv t b K δ j i) else 0 := by
  funext n
  simp only [shiftL_apply, shiftArc, hij, ne_eq, not_false_eq_true, and_true, hs, if_true]
  split_ifs <;> simp [nth_toArc, nth_zero']
theorem entry_shift (hG : G.Ok) (ht : t.Ok) (hd : b = true ∨ t.receivers = ∅) (K : Finset (Party G)) (P : Plan) {S : SessionView G}
    (hS : S.Keyed t.dealers.toFinset (t.dealtTo b).toFinset) (T : Table G) (δ : Vals) {j : Party G} (hj : j ∉ G.corrupt) :
    P.entry t j (S.holds (T + shiftL t b K δ) j) b = P.entry t j (S.holds T j) b := by
  funext i
  unfold Plan.entry
  split_ifs with hu
  · have hj' : j ∈ t.dealers.toFinset \ G.corrupt := mem_sdiff.2 ⟨List.mem_toFinset.2 hu.1, hj⟩
    congr 1
    rw [curve_shift hG ht hd K hS T δ hj', dealer_fst hG ht K hS T δ hj' hu.2.1 (.deal b), shift_deal K δ hu, mv_eq]
    split_ifs <;> abel
  · rfl

theorem got_shift (hG : G.Ok) (ht : t.Ok) (hd : b = true ∨ t.receivers = ∅) {K : Finset (Party G)} (hK : K ⊆ t.dealers.toFinset \ G.corrupt) {S : SessionView G}
    (hS : S.Keyed t.dealers.toFinset (t.dealtTo b).toFinset) (T : Table G) (δ : Vals) {i j : Party G} (hi : i ∈ t.dealtTo b)
    (hiC : i ∉ G.corrupt) (hj : j ∈ t.dealers) :
    (if j = i then (S.holds (T + shiftL t b K δ) i).curve t i b (G.point i)
      else if t.Unseeded b j i then (S.holds (T + shiftL t b K δ) i).received b j - nth (((S.holds (T + shiftL t b K δ) i).streams j).2 (.deal b))
      else nth (((S.holds (T + shiftL t b K δ) i).streams j).2 (.point b))) =
    (if j = i then (S.holds T i).curve t i b (G.point i)
      else if t.Unseeded b j i then (S.holds T i).received b j - nth (((S.holds T i).streams j).2 (.deal b))
      else nth (((S.holds T i).streams j).2 (.point b))) +
    if j ∈ K then cut (2 ^ 21, 2 ^ 21) (vanishing (t.land b) i • fun g => lead K G.point t.width δ j g) else 0 := by
  have key : ((S.own i).1.named j = none ∧ j ∉ G.corrupt) ∨ shiftL t b K δ j i = 0 := by
    by_cases hjC : j ∈ G.corrupt
    · exact .inr (shift_of_not δ (fun h => (mem_sdiff.1 (hK h)).2 hjC) i)
    by_cases hji : j = i
    · subst hji; exact .inr (shift_self K δ j)
    exact .inl ⟨(hS j (mem_sdiff.2 ⟨List.mem_toFinset.2 hj, hjC⟩) i (mem_sdiff.2 ⟨List.mem_toFinset.2 hi, hiC⟩) hji).2, hjC⟩
  by_cases h1 : j = i
  · subst h1
    rw [if_pos rfl, if_pos rfl, curve_shift hG ht hd K hS T δ (mem_sdiff.2 ⟨List.mem_toFinset.2 hj, hiC⟩), Z_eq]
  rw [if_neg h1, if_neg h1]
  by_cases h2 : t.Unseeded b j i
  · rw [if_pos h2, if_pos h2, keys_snd S T _ key, shift_deal K δ h2, mv_eq, ← Z_eq]
    show (S.own i).1.received b j - _ = (S.own i).1.received b j - _ + _
    split_ifs <;> abel
  · have hs : i ∈ t.seeded b j := ((seats_cases hj b hi).resolve_left (Ne.symm h1)).resolve_right h2
    rw [if_neg h2, if_neg h2, keys_snd S T _ key, shift_point K δ (Ne.symm h1) hs, mv_eq, ← Z_eq]
theorem cut_add' (m : ℕ × ℕ) (x y : Vals) : cut m (x + y) = cut m x + cut m y := (cutL m).map_add x y
theorem cut_smul' (m : ℕ × ℕ) (c : Twin) (x : Vals) : cut m (c • x) = c • cut m x := (cutL m).map_smul c x
theorem E_add' (A : Finset (Party G)) (g g' : Party G → Vals) : E t A (fun j => g j + g' j) = E t A g + E t A g' := by
  funext n; simp [E, mul_add, sum_add_distrib]
theorem points_shift (hG : G.Ok) (ht : t.Ok) (hd : b = true ∨ t.receivers = ∅) {K : Finset (Party G)} (hK : K ⊆ t.dealers.toFinset \ G.corrupt) (hKw : #K = t.width)
    {P : Plan} (hP : P.Fits t) {S : SessionView G} (hS : S.Keyed t.dealers.toFinset (t.dealtTo b).toFinset) (T : Table G) (δ : Vals)
    {i : Party G} (hiC : i ∉ G.corrupt) (hi : i ∈ t.dealtTo b) :
    P.points t i (S.holds (T + shiftL t b K δ) i) b = P.points t i (S.holds T i) b + vanishing (t.land b) i • cut (P.count t b) δ := by
  unfold Plan.points
  rw [if_pos hi, if_pos hi, outputs_E, outputs_E, E_congr fun j hj => got_shift hG ht hd hK hS T δ hi hiC (List.mem_toFinset.1 hj),
    E_add', cut_add', ← cut_smul']
  congr 1
  exact cut_congr_of (count_reach ht hP b) fun n hn => by
    rw [E_lead hG ht hK hKw δ _ (fun j hj => (mem_sdiff.1 (hK hj)).1) hn]; rfl
theorem part_shift (hG : G.Ok) (ht : t.Ok) (hd : b = true ∨ t.receivers = ∅) {K : Finset (Party G)} (hK : K ⊆ t.dealers.toFinset \ G.corrupt) (hKw : #K = t.width)
    {P : Plan} (hP : P.Fits t) {S : SessionView G} (hS : S.Keyed t.dealers.toFinset (t.dealtTo b).toFinset) (T : Table G) (δ : Vals) :
    ∑ j ∈ t.dealers.toFinset \ G.corrupt, P.outputs t b [j] (fun _ => (S.holds (T + shiftL t b K δ) j).curve t j b 0) =
      ∑ j ∈ t.dealers.toFinset \ G.corrupt, P.outputs t b [j] (fun _ => (S.holds T j).curve t j b 0) + cut (P.count t b) δ := by
  have hsum (g : Party G → Vals) : ∑ j ∈ t.dealers.toFinset \ G.corrupt, P.outputs t b [j] (fun _ => g j) =
      cut (P.count t b) (E t (t.dealers.toFinset \ G.corrupt) g) := by
    simp only [outputs_E, ← cutL_apply, ← map_sum]
    congr 1
    funext n; simp [E, Finset.sum_apply]
  rw [hsum, hsum, E_congr fun j hj => curve_shift hG ht hd K hS T δ hj 0, E_add', cut_add']
  congr 1
  refine cut_congr_of (count_reach ht hP b) fun n hn => ?_
  rw [E_lead hG ht hK hKw δ _ hK hn, zAt_zero, one_mul]

theorem shifts : Shifts := fun G t b hG ht => by
  by_cases hd : b = true ∨ t.receivers = ∅
  swap
  · obtain ⟨hb, hn⟩ := not_or.1 hd
    obtain rfl : b = false := by simpa using hb
    have z (P : Plan) (δ : Vals) : cut (P.count t false) δ = 0 := by
      cases t with
      | reshare => rfl
      | _ => exact absurd rfl hn
    have e (T : Table G) (δ : Vals) : T + (0 : Vals →ₗ[Twin] Table G) δ = T := by
      funext i j u n; simp only [LinearMap.zero_apply, Pi.add_apply, Pi.zero_apply, add_zero]
    refine ⟨0, fun _ _ _ _ _ _ => rfl, fun S _ _ _ T δ => ?_⟩
    simp only [e, z, smul_zero, add_zero, implies_true, and_self]
  obtain ⟨K, hK, hKw⟩ := exists_core hG ht
  refine ⟨shiftL t b K, fun δ i j u h1 h2 => shift_other K δ i j u h1 h2, fun S _ hP hS T δ => ?_⟩
  exact ⟨fun j hj => ⟨entry_shift hG ht hd K S.P hS T δ hj, fun hjs => points_shift hG ht hd hK hKw hP hS T δ hj hjs⟩,
    part_shift hG ht hd hK hKw hP hS T δ⟩
end MoulinHelped.Adaptive
