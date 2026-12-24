import Ml87.Pingo.Proof.Lists.Teams
/-! # Pairs with a triangle, and turns -/
namespace Ml87.Pingo.Lists.Proof
open Finset Rime.Turns.Covers
variable {N f : ℕ}

/-- If each set has `k` members in `D`, some member of `D` has the load `k/|D|` or more. -/
theorem least {Ws : Finset (Finset (Fin N))} (D : Finset (Fin N)) {k : ℕ} {ℓ : ℚ} (e : ℓ * #D = k) (D0 : D.Nonempty) (h : ∀ W ∈ Ws, k ≤ #(W ∩ D))
    (w : Finset (Fin N) → ℝ) (w0 : ∀ W, 0 ≤ w W) (w1 : ∑ W ∈ Ws, w W = 1) : ∃ i, (ℓ : ℝ) ≤ ∑ W ∈ Ws with i ∈ W, w W := by
  have e : (ℓ : ℝ) * #D = k := by exact_mod_cast e
  refine (exists_le_of_sum_le D0 ?_).imp fun i hi => hi.2
  simp only [sum_filter]
  rw [sum_comm, sum_const, nsmul_eq_mul, mul_comm, e, ← mul_one (k : ℝ), ← w1, mul_sum]
  refine sum_le_sum fun W hW => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, filter_mem_eq_inter, inter_comm]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h W hW) (w0 W)
theorem rank_lt {s : Finset (Fin N)} {x : Fin N} (hx : x ∈ s) : #{y ∈ s | y < x} < #s :=
  card_lt_card ⟨filter_subset .., fun h => lt_irrefl x (mem_filter.1 (h hx)).2⟩
theorem card_ranked {s : Finset (Fin N)} {k : ℕ} (hk : k < #s) : #(ranked s k) = 1 := by
  have mono {x y : Fin N} (hx : x ∈ s) (l : x < y) : #{z ∈ s | z < x} < #{z ∈ s | z < y} :=
    card_lt_card ⟨fun z hz => mem_filter.2 ⟨(mem_filter.1 hz).1, (mem_filter.1 hz).2.trans l⟩,
      fun h => lt_irrefl x (mem_filter.1 (h (mem_filter.2 ⟨hx, l⟩))).2⟩
  have inj : Set.InjOn (fun x => #{y ∈ s | y < x}) s := fun x hx y hy e => by
    rcases lt_trichotomy x y with l | l | l
    exacts [absurd e (mono hx l).ne, l, absurd e (mono hy l).ne']
  have im : s.image (fun x => #{y ∈ s | y < x}) = range #s := eq_of_subset_of_card_le
    (fun j hj => by obtain ⟨x, hx, rfl⟩ := mem_image.1 hj; exact mem_range.2 (rank_lt hx)) (by rw [card_image_of_injOn inj, card_range])
  obtain ⟨x, hx, e⟩ := mem_image.1 (im ▸ mem_range.2 hk)
  exact card_eq_one.2 ⟨x, eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨hx, e⟩, fun y hy =>
    inj (mem_filter.1 hy).1 hx ((mem_filter.1 hy).2.trans e.symm)⟩⟩
theorem pairs : Pairs := by
  rintro N f pair tri f1 ⟨p2, t3, d, d', c⟩ H Ws
  have card (W : Finset (Fin N)) : #W = ∑ u, #(W ∩ pair u) + #(W ∩ tri) := by
    rw [← card_parts d, ← card_union_of_disjoint (((disjoint_biUnion_left ..).2 fun u _ => d' u).mono inter_subset_right inter_subset_right),
      ← inter_union_distrib_left, show univ.biUnion pair ∪ tri = univ from eq_univ_of_forall fun i => by simpa [or_comm] using c i, inter_univ]
  have side (W : Finset (Fin N)) (h : #(W ∩ tri) ≤ 1) : ∃ u ∈ powersetCard 2 tri, Disjoint u W := by
    obtain ⟨u, a, b⟩ := exists_subset_card_eq (show 2 ≤ #(tri \ W) by have := card_sdiff_add_card_inter tri W; rw [inter_comm] at this; omega)
    exact ⟨u, mem_powersetCard.2 ⟨a.trans sdiff_subset, b⟩, sdiff_disjoint.mono_left a⟩
  have meet (W) : (∀ U ∈ blocks H, ¬ W ⊆ U) ↔ (∀ u, 1 ≤ #(W ∩ pair u)) ∧ 2 ≤ #(W ∩ tri) := by
    simp only [free_iff, H, sides, forall_mem_union, forall_mem_image, mem_univ, forall_const, one_le_card]
    refine and_congr_right fun _ => ⟨fun h => ?_, fun h u hu => ?_⟩
    · by_contra! n
      obtain ⟨u, a, b⟩ := side W (by omega)
      exact not_disjoint_iff_nonempty_inter.2 (h u a) b.symm
    · obtain ⟨a, b⟩ := mem_powersetCard.1 hu
      by_contra n
      have := card_le_card (union_subset (inter_subset_right (s₁ := W)) a)
      rw [card_union_of_disjoint ((disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 n)).mono_left inter_subset_left)] at this
      omega
  have one (W) (w : #W = f + 1) (m : ∀ U ∈ blocks H, ¬ W ⊆ U) : (∀ u, #(W ∩ pair u) = 1) ∧ #(W ∩ tri) = 2 := by
    obtain ⟨a, b⟩ := (meet W).1 m
    have s := card W
    have o := ones a (by rw [Fintype.card_fin]; omega)
    simp only [o, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at s
    exact ⟨o, by omega⟩
  have all (W) : W ∈ Ws ↔ (∀ u, #(W ∩ pair u) = 1) ∧ #(W ∩ tri) = 2 := by
    refine mem_workers.trans ⟨fun w => one W w.1 w.2.1, fun w => ⟨by simp [card W, w]; omega, (meet W).2 ⟨fun u => (w.1 u).ge, w.2.ge⟩, fun i hi => ?_⟩⟩
    rw [length_eq]
    rcases c i with t | ⟨u, hu⟩
    · obtain ⟨j, hj⟩ := card_eq_one.1 (show #((W ∩ tri).erase i) = 1 by rw [card_erase_of_mem (mem_inter.2 ⟨hi, t⟩), w.2])
      obtain ⟨k, hk⟩ := card_eq_one.1 (show #(tri \ W) = 1 by have := card_sdiff_add_card_inter tri W; rw [inter_comm] at this; omega)
      have j1 : j ≠ i ∧ j ∈ W ∧ j ∈ tri := by simpa using hj.ge (mem_singleton_self j)
      have k1 : k ∈ tri ∧ k ∉ W := by simpa using hk.ge (mem_singleton_self k)
      have cover (x) (hx : x ∈ tri) (n : x ≠ i) : x = j ∨ x = k := by
        by_cases a : x ∈ W
        exacts [.inl (mem_singleton.1 (hj.le (mem_erase.2 ⟨n, mem_inter.2 ⟨a, hx⟩⟩))), .inr (mem_singleton.1 (hk.le (mem_sdiff.2 ⟨hx, a⟩)))]
      have sub : {h ∈ H | i ∈ h} ⊆ {{i, j}, {i, k}} := fun x hx => by
        obtain ⟨a, b⟩ := mem_filter.1 hx
        rcases mem_union.1 a with a | a
        · obtain ⟨v, -, rfl⟩ := mem_image.1 a
          exact absurd t (disjoint_left.1 (d' v) b)
        obtain ⟨a, a2⟩ := mem_powersetCard.1 a
        obtain ⟨y, hy⟩ := card_eq_one.1 (show #(x.erase i) = 1 by rw [card_erase_of_mem b, a2])
        have y1 := mem_erase.1 (hy ▸ mem_singleton_self y)
        rw [← insert_erase b, hy]
        rcases cover y (a y1.2) y1.1 with e | e <;> rw [e]
        exacts [mem_insert_self .., mem_insert_of_mem (mem_singleton_self _)]
      refine (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => div_nonneg zero_le_one (sq_nonneg _)).trans ((sum_pair fun e => k1.2 ?_).trans_le (le_of_eq ?_))
      · have : k ∈ ({i, j} : Finset (Fin N)) := e.ge (mem_insert_of_mem (mem_singleton_self k))
        grind
      rw [show W ∩ {i, j} = {i, j} from inter_eq_right.2 (insert_subset hi (singleton_subset_iff.2 j1.2.1)), card_pair j1.1.symm,
        show W ∩ {i, k} = {i} by ext x; simp only [mem_inter, mem_insert, mem_singleton]; grind]
      norm_num
    · rw [show {h ∈ H | i ∈ h} = {pair u} from eq_singleton_iff_unique_mem.2 ⟨by simp [H, sides, hu], fun x hx => by
        obtain ⟨a, b⟩ := mem_filter.1 hx
        rcases mem_union.1 a with a | a
        · obtain ⟨v, -, rfl⟩ := mem_image.1 a
          by_contra n
          exact disjoint_left.1 (d v u fun e => n (e ▸ rfl)) b hu
        · exact absurd ((mem_powersetCard.1 a).1 b) (disjoint_left.1 (d' u) hu)⟩, sum_singleton, w.1 u]
      norm_num
  have inPair (t u i) (hi : i ∈ pair u) : i ∈ turn pair tri t ↔ i ∈ ranked (pair u) (t % 2) := by
    simp only [turn, mem_union, mem_biUnion, mem_univ, true_and, mem_sdiff]
    refine ⟨fun h => h.elim (fun ⟨v, a⟩ => ?_) fun a => absurd a.1 (disjoint_left.1 (d' u) hi), fun a => .inl ⟨u, a⟩⟩
    by_contra n
    exact disjoint_left.1 (d v u fun e => n (e ▸ a)) (mem_filter.1 a).1 hi
  have inTri (t i) (hi : i ∈ tri) : i ∈ turn pair tri t ↔ i ∉ ranked tri (t % 3) := by
    simp only [turn, mem_union, mem_biUnion, mem_univ, true_and, mem_sdiff]
    exact ⟨fun h => h.elim (fun ⟨v, a⟩ => absurd hi (disjoint_left.1 (d' v) (mem_filter.1 a).1)) (·.2), fun a => .inr ⟨hi, a⟩⟩
  refine ⟨?_, fun C hC => ?_, all, fun W w m => (all W).2 (one W w m), fun t => (all _).2 ⟨fun u => ?_, ?_⟩, fun i => ?_,
    least tri (k := 2) (by rw [t3]; norm_num) (card_pos.1 (by omega)) fun W w => ((all W).1 w).2.ge⟩
  · have := card univ
    simp only [univ_inter, p2, t3, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at this
    omega
  · by_cases n : ∀ u, 1 ≤ #(C ∩ pair u)
    · have := sum_le_sum fun u (_ : u ∈ univ) => n u
      have s := card C
      simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at this
      obtain ⟨u, a, b⟩ := side C (by omega)
      exact ⟨u, mem_union_right _ a, b⟩
    · obtain ⟨u, a⟩ := not_forall.1 n
      exact ⟨_, mem_union_left _ (mem_image_of_mem _ (mem_univ u)), disjoint_iff_inter_eq_empty.2 (inter_comm C _ ▸ card_eq_zero.1 (by omega))⟩
  · rw [← card_ranked (s := pair u) (k := t % 2) (by rw [p2]; omega)]
    exact congrArg _ (Finset.ext fun i => ⟨fun a => (inPair t u i (mem_inter.1 a).2).1 (mem_inter.1 a).1,
      fun a => mem_inter.2 ⟨(inPair t u i (mem_filter.1 a).1).2 a, (mem_filter.1 a).1⟩⟩)
  · rw [show turn pair tri t ∩ tri = tri \ ranked tri (t % 3) from Finset.ext fun i => ⟨fun a => mem_sdiff.2 ⟨(mem_inter.1 a).2, (inTri t i (mem_inter.1 a).2).1 (mem_inter.1 a).1⟩,
      fun a => mem_inter.2 ⟨(inTri t i (mem_sdiff.1 a).1).2 (mem_sdiff.1 a).2, (mem_sdiff.1 a).1⟩⟩, card_sdiff_of_subset (show ranked tri _ ⊆ tri from filter_subset ..), t3,
      card_ranked (by rw [t3]; omega)]
  · suffices #{t | i ∈ turn pair tri t} ≤ 4 by norm_num; exact_mod_cast this
    rcases c i with a | ⟨u, a⟩
    · have r := t3 ▸ rank_lt a
      simp only [inTri _ i a, ranked, mem_filter, a, true_and]
      generalize #{y ∈ tri | y < i} = ρ at r
      interval_cases ρ <;> decide
    · have r := p2 u ▸ rank_lt a
      simp only [inPair _ u i a, ranked, mem_filter, a, true_and]
      generalize #{y ∈ pair u | y < i} = ρ at r
      interval_cases ρ <;> decide

theorem plane_of {B : Finset (Finset (Fin N))} {m : ℚ} (g : Finset (Fin N) → Fin 5 → Fin N)
    (free : ∀ W ∈ powersetCard 3 univ, W ∉ B → (∀ U ∈ B, ¬ W ⊆ U) ∧ ∀ i ∈ W, length B W i ≤ m)
    (h : ∀ S ∈ powersetCard 5 univ, univ.image (g S) = S ∧ ∀ t, #(windows (g S) t) = 3 ∧ windows (g S) t ∉ B) : Plane B m := by
  refine fun S hS => ⟨?_, fun p e w => ⟨fun t => mem_filter.2 ⟨w t, by simp [windows, ← e, insert_subset_iff]⟩, fun i => ?_,
    least S (k := 3) (by rw [hS]; norm_num) (card_pos.1 (by omega)) fun W a => ?_⟩⟩
  · obtain ⟨a, b⟩ := h S (mem_powersetCard_univ.2 hS)
    exact ⟨_, a, fun t => mem_workers.2 ⟨(b t).1, free _ (mem_powersetCard_univ.2 (b t).1) (b t).2⟩⟩
  · have inj : Function.Injective p := fun a b => card_image_iff.1 (by rw [e, hS]; rfl) (mem_univ a) (mem_univ b)
    suffices #{t | i ∈ windows p t} ≤ 3 by norm_num; exact_mod_cast this
    by_cases x : ∃ s, p s = i
    · obtain ⟨s, rfl⟩ := x
      simp only [windows, mem_insert, mem_singleton, inj.eq_iff]
      revert s; decide
    · rw [filter_false_of_mem fun t _ => by simpa [windows] using ⟨fun e => x ⟨_, e.symm⟩, fun e => x ⟨_, e.symm⟩, fun e => x ⟨_, e.symm⟩⟩]; simp
  · rw [inter_eq_left.2 (mem_filter.1 a).2, (mem_workers.1 (mem_filter.1 a).1).1]
/-- The order that a table lists for the set `S`, by the last five digits of a number. -/
def order {N : ℕ} [NeZero N] (l : List (ℕ × ℕ)) (S : Finset (Fin N)) (t : Fin 5) : Fin N :=
  Fin.ofNat N ((l.lookup (∑ i ∈ S, 2 ^ i.val)).getD 0 / 10 ^ (4 - t.val) % 10)
/-- For each set of five points, as a mask, the first order whose windows are no lines. -/
def fanoOrders : List (ℕ × ℕ) := [(31, 101234), (47, 102135), (79, 101236), (55, 101452), (87, 101264), (103, 101256), (59, 101435), (91, 103416), (107, 101536), (115, 101456), (61, 102435), (93, 103246),
  (109, 102365), (117, 102465), (121, 103456), (62, 112345), (94, 113246), (110, 112563), (118, 112546), (122, 113546), (124, 123456)]
def affineOrders : List (ℕ × ℕ) := [(31, 101234), (47, 102135), (79, 101236), (143, 101237), (271, 101238), (55, 101254), (87, 101264), (151, 101274), (279, 101482), (103, 101526), (167, 101257), (295, 101258),
  (199, 101267), (327, 102168), (391, 101278), (59, 101435), (91, 103416), (155, 101437), (283, 101438), (107, 101536), (171, 101537), (299, 101538), (203, 101637), (331, 101638),
  (395, 103718), (115, 101546), (179, 104157), (307, 101458), (211, 101467), (339, 101468), (403, 101478), (227, 101567), (355, 101568), (419, 101578), (451, 101687), (61, 102345),
  (93, 103246), (157, 102374), (285, 102438), (109, 102563), (173, 102375), (301, 102385), (205, 102376), (333, 102368), (397, 103278), (117, 102546), (181, 104257), (309, 102458),
  (213, 102476), (341, 102468), (405, 102478), (229, 102576), (357, 102568), (421, 102578), (453, 102678), (121, 103546), (185, 104357), (313, 103458), (217, 103476), (345, 103486),
  (409, 103478), (233, 103567), (361, 103568), (425, 103578), (457, 103678), (241, 104567), (369, 104586), (433, 104587), (465, 104687), (481, 105768), (62, 112345), (94, 113246),
  (158, 112347), (286, 112348), (110, 112365), (174, 112375), (302, 112583), (206, 112637), (334, 112368), (398, 113278), (118, 112546), (182, 114527), (310, 112548), (214, 112647),
  (342, 112648), (406, 112748), (230, 112657), (358, 112568), (422, 112578), (454, 112678), (122, 113456), (186, 114357), (314, 113548), (218, 113674), (346, 113486), (410, 113478),
  (234, 113657), (362, 113568), (426, 113578), (458, 113678), (242, 114657), (370, 114568), (434, 114587), (466, 114678), (482, 115687), (124, 123456), (188, 124357), (316, 123458),
  (220, 123476), (348, 123684), (412, 123478), (236, 123657), (364, 123658), (428, 123758), (460, 123678), (244, 124567), (372, 124658), (436, 124587), (468, 124678), (484, 125678),
  (248, 134567), (376, 134568), (440, 134785), (472, 134768), (488, 135768), (496, 145678)]
theorem four_eq : univ.image fourTurns = workers 2 four (5 / 4) := by decide +kernel
theorem fano_plane : Plane fano (29 / 18) := plane_of (order fanoOrders) (by decide +kernel) (by decide +kernel)
theorem affine_plane : Plane affine (7 / 3) := plane_of (order affineOrders) (by decide +kernel) (by decide +kernel)
theorem turns : Turns := by
  refine ⟨⟨four_eq, fun t => ?_, by decide +kernel, least {2, 3, 4} (k := 2) (by decide +kernel) (by decide) ?_⟩, fano_plane, affine_plane⟩
  · rw [← four_eq]; exact mem_image_of_mem _ (mem_univ t)
  · rw [← four_eq]; decide +kernel
end Ml87.Pingo.Lists.Proof
