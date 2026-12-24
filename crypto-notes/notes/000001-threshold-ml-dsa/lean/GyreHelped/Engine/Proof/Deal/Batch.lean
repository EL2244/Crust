import GyreHelped.Engine.Proof.Deal.Points
/-! # Dealing of random sharings and covers: honest dealings fit, moves of the streams, and Absorb

A random sharing is the interpolation through its seeded helpers' stream points, and a cover the interpolation through
the other helpers' stream points and zero at the lanes, so both are fixed by the streams and move linearly with them. To move
the extracted outputs of one dealing number by given amounts, each of `M - h` honest dealers moves its dealing by a
combination of those amounts, with the weights of the inverse of the Vandermonde map on these dealers (the coefficients of
their Lagrange basis). Each dealer's move is a shift of its streams with honest receivers: at the seeded places, at the
covers' places, and, with the opposite sign, at the pads, so that what it sends stays. -/
noncomputable section
namespace GyreHelped.Engine.Deal
open Classical Finset Function Common Polynomial
open scoped BigOperators

variable {g : Geometry}

theorem ok_facts (hg : g.Ok) : 1 ≤ g.κ ∧ g.κ ≤ g.M ∧ g.D₀ + 1 ≤ g.M ∧ g.h < g.M ∧ g.M ≤ 1024 ∧ g.D₀ = g.h + g.κ - 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := hg
  unfold Geometry.D₀ at *
  omega

theorem card_seeded (hg : g.Ok) (i : Fin g.M) : #(seeded g i) = g.D₀ + 1 :=
  card_within (by have := ok_facts hg; omega)

theorem card_solved (hg : g.Ok) (i : Fin g.M) : #(solved g i) = g.κ :=
  card_within (by have := ok_facts hg; omega)

theorem hM (hg : g.Ok) : g.M ≤ 1024 := (ok_facts hg).2.2.2.2.1
theorem hκ (hg : g.Ok) : g.κ ≤ 1024 := by have := ok_facts hg; omega

theorem node_injective (hg : g.Ok) : Injective (node g) := by
  intro a b h
  rcases a with a | a <;> rcases b with b | b <;> simp only [node, Sum.elim_inl, Sum.elim_inr] at h
  · exact congrArg _ (helper_inj (hM hg) h)
  · exact absurd h (helper_ne_lane (hM hg) (hκ hg) a b)
  · exact absurd h.symm (helper_ne_lane (hM hg) (hκ hg) b a)
  · exact congrArg _ (lane_inj (hκ hg) h)

/-- The nodes of a cover. -/
abbrev coverNodes (g : Geometry) (i : Fin g.M) : Finset (Fin g.M ⊕ Fin g.κ) := (univ \ solved g i).disjSum univ

theorem card_coverNodes (hg : g.Ok) (i : Fin g.M) : #(coverNodes g i) = g.M := by
  rw [card_disjSum, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_solved hg, card_univ,
    Fintype.card_fin]
  have := ok_facts hg; omega

/-! ## The polynomials of a dealing -/

theorem randomPoly_eval_seeded (hg : g.Ok) (st : Streams g.M) {i j : Fin g.M} (hj : j ∈ seeded g i) (u : ℕ) :
    (randomPoly g st i u).eval (helperPt j) = st i j (place .random u) :=
  Lagrange.eval_interpolate_at_node _ (helper_inj (hM hg)).injOn hj

theorem natDegree_randomPoly (hg : g.Ok) (st : Streams g.M) (i : Fin g.M) (u : ℕ) :
    (randomPoly g st i u).natDegree ≤ g.D₀ :=
  natDegree_interpolate_le _ _ (helper_inj (hM hg)).injOn _ (by rw [card_seeded hg])

theorem coverPoly_eval_helper (hg : g.Ok) (st : Streams g.M) {i j : Fin g.M} (hj : j ∉ solved g i) (u : ℕ) :
    (coverPoly g st i u).eval (helperPt j) = st i j (place .cover u) :=
  Lagrange.eval_interpolate_at_node (v := node g) (i := Sum.inl j) _ (node_injective hg).injOn
    (by simp [coverNodes, hj])

theorem coverPoly_eval_lane (hg : g.Ok) (st : Streams g.M) (i : Fin g.M) (u : ℕ) (s : Fin g.κ) :
    (coverPoly g st i u).eval (lanePt s) = 0 :=
  Lagrange.eval_interpolate_at_node (v := node g) (i := Sum.inr s) _ (node_injective hg).injOn (by simp)

theorem degree_coverPoly (hg : g.Ok) (st : Streams g.M) (i : Fin g.M) (u : ℕ) : (coverPoly g st i u).degree < g.M := by
  have := Lagrange.degree_interpolate_lt (Sum.elim (fun j => st i j (place .cover u)) 0) (node_injective hg).injOn
    (s := coverNodes g i)
  rwa [card_coverNodes hg] at this

theorem natDegree_coverPoly (hg : g.Ok) (st : Streams g.M) (i : Fin g.M) (u : ℕ) : (coverPoly g st i u).natDegree < g.M := by
  have hd := degree_coverPoly hg st i u
  by_cases h0 : coverPoly g st i u = 0
  · rw [h0]; have := ok_facts hg; simp; omega
  · exact (natDegree_lt_iff_degree_lt h0).2 hd

/-! ## What is sent -/

theorem sent_getD_random (c : Count) (st : Streams g.M) {i j : Fin g.M} (hij : i ≠ j) (hj : j ∉ seeded g i) {u : ℕ}
    (hu : u < dealings g c.random) :
    (sent g c st i j).getD u 0 = (randomPoly g st i u).eval (helperPt j) + st i j (place .pad u) := by
  simp [sent, hij, hj, hu, List.getD_eq_getElem?_getD, List.getElem?_append_left]

theorem sent_getD_cover (c : Count) (st : Streams g.M) {i j : Fin g.M} (hij : i ≠ j) (hj : j ∈ solved g i) {u : ℕ}
    (hu : u < dealings g c.cover) :
    (sent g c st i j).getD ((if j ∈ seeded g i then 0 else dealings g c.random) + u) 0 =
      (coverPoly g st i u).eval (helperPt j) + st i j (place .pad ((if j ∈ seeded g i then 0 else dealings g c.random) + u)) := by
  by_cases hs : j ∈ seeded g i
  · simp [sent, hij, hj, hs, hu, List.getD_eq_getElem?_getD]
  · simp [sent, hij, hj, hs, hu, List.getD_eq_getElem?_getD, List.getElem?_append_right]

/-! ## Honest dealings fit -/

theorem takenRandom_sent (hg : g.Ok) (c : Count) (st : Streams g.M) (i j : Fin g.M) {u : ℕ} (hu : u < dealings g c.random) :
    takenRandom g st i j (sent g c st i j) u = (randomPoly g st i u).eval (helperPt j) := by
  unfold takenRandom
  split_ifs with h1 h2
  · rw [h1]
  · rw [randomPoly_eval_seeded hg st h2]
  · rw [sent_getD_random c st h1 h2 hu]; ring

theorem takenCover_sent (hg : g.Ok) (c : Count) (st : Streams g.M) (i j : Fin g.M) {u : ℕ} (hu : u < dealings g c.cover) :
    takenCover g c st i j (sent g c st i j) u = (coverPoly g st i u).eval (helperPt j) := by
  by_cases h1 : i = j
  · subst h1; simp [takenCover]
  by_cases h2 : j ∈ solved g i
  · simp only [takenCover, h1, h2, if_false, if_true]; rw [sent_getD_cover c st h1 h2 hu]; ring
  · simp only [takenCover, h1, h2, if_false]; rw [coverPoly_eval_helper hg st h2]

theorem toLanes_coverPoly (hg : g.Ok) (st : Streams g.M) (i : Fin g.M) (u : ℕ) : toLanes g.κ (coverPoly g st i u) = 0 := by
  funext s; rw [Maps.toLanes_apply, coverPoly_eval_lane hg]; rfl

/-- **Honest dealings fit.** -/
theorem dealtFits : DealtFits := fun g c st i hg =>
  ⟨fun u hu j => takenRandom_sent hg c st i j hu, fun u hu j => takenCover_sent hg c st i j hu,
    natDegree_randomPoly hg st i, fun u => ⟨natDegree_coverPoly hg st i u, toLanes_coverPoly hg st i u⟩⟩

theorem extract_eq (g : Geometry) (pts : Fin g.M → ℕ → Fq) (x : ℕ) :
    extract g pts x = ∑ i, helperPt i ^ (x % (g.M - g.h)) * pts i (x / (g.M - g.h)) := rfl

theorem div_lt_of_lt_mul {x n d : ℕ} (h : x < n * d) : x / n < d := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at h
  · exact (Nat.div_lt_iff_lt_mul hn).2 (by rw [mul_comm]; exact h)

/-- **Tapes fit.** -/
theorem tapesFit : TapesFit := by
  intro g c st hg
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · refine ⟨∑ i, C (helperPt i ^ (x % (g.M - g.h))) * randomPoly g st i (x / (g.M - g.h)), ?_, fun j _ => ?_⟩
    · refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
      exact (natDegree_C_mul_le _ _).trans (natDegree_randomPoly hg st i _)
    · show (∑ i, C (helperPt i ^ (x % (g.M - g.h))) * randomPoly g st i (x / (g.M - g.h))).eval (helperPt j) =
        extract g (fun i => takenRandom g st i j (sent g c st i j)) x
      rw [extract_eq, eval_finset_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [eval_mul, eval_C, takenRandom_sent hg c st i j (div_lt_of_lt_mul hx)]
  · set P := ∑ i, C (helperPt i ^ (x % (g.M - g.h))) * coverPoly g st i (x / (g.M - g.h)) with hP
    have hnat : P.natDegree ≤ g.M - 1 := by
      refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
      have := natDegree_coverPoly hg st i (x / (g.M - g.h))
      exact (natDegree_C_mul_le _ _).trans (by omega)
    have hdeg : P.degree < #(univ : Finset (Fin g.M)) :=
      degree_lt_of_natDegree_le hnat (by rw [card_univ, Fintype.card_fin]; have := ok_facts hg; omega)
    have hv : (fun j => covers g c st (fun i => sent g c st i j) j x) = toHelpers g.M P := by
      funext j
      rw [toHelpers_apply, hP, eval_finset_sum]
      show extract g (fun i => takenCover g c st i j (sent g c st i j)) x = _
      rw [extract_eq]
      refine sum_congr rfl fun i _ => ?_
      rw [eval_mul, eval_C, takenCover_sent hg c st i j (div_lt_of_lt_mul hx)]
    rw [hv, throughLanes_toHelpers (hM hg) g.κ univ P hdeg]
    funext s
    rw [Maps.toLanes_apply, hP, eval_finset_sum]
    refine (sum_eq_zero fun i _ => ?_)
    rw [eval_mul, coverPoly_eval_lane hg, mul_zero]

/-! ## Absorb -/

theorem lift_eval_helper {M k : ℕ} (hM : M ≤ 1024) (hk : k ≤ 1024) (C' : Finset (Fin M)) (ℓ : Fin k → Fq) {j : Fin M}
    (hj : j ∈ C') : (lift C' ℓ).eval (helperPt j) = 0 := by
  have inj : Injective (Sum.elim (helperPt (M := M)) (lanePt (κ := k))) := by
    intro a b h
    rcases a with a | a <;> rcases b with b | b <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
    · exact congrArg _ (helper_inj hM h)
    · exact absurd h (helper_ne_lane hM hk a b)
    · exact absurd h.symm (helper_ne_lane hM hk b a)
    · exact congrArg _ (lane_inj hk h)
  exact Lagrange.eval_interpolate_at_node (v := Sum.elim helperPt lanePt) (i := Sum.inl j) _ inj.injOn (by simp [hj])

theorem elim_injective {M k : ℕ} (hM : M ≤ 1024) (hk : k ≤ 1024) :
    Injective (Sum.elim (helperPt (M := M)) (lanePt (κ := k))) := by
  intro a b h
  rcases a with a | a <;> rcases b with b | b <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
  · exact congrArg _ (helper_inj hM h)
  · exact absurd h (helper_ne_lane hM hk a b)
  · exact absurd h.symm (helper_ne_lane hM hk b a)
  · exact congrArg _ (lane_inj hk h)

theorem lift_eval_lane {M k : ℕ} (hM : M ≤ 1024) (hk : k ≤ 1024) (C' : Finset (Fin M)) (ℓ : Fin k → Fq) (s : Fin k) :
    (lift C' ℓ).eval (lanePt s) = ℓ s :=
  Lagrange.eval_interpolate_at_node (v := Sum.elim helperPt lanePt) (i := Sum.inr s) _ (elim_injective hM hk).injOn (by simp)

theorem natDegree_lift {M k : ℕ} (hM : M ≤ 1024) (hk : k ≤ 1024) (C' : Finset (Fin M)) (ℓ : Fin k → Fq) :
    (lift C' ℓ).natDegree ≤ #C' + k - 1 :=
  natDegree_interpolate_le _ _ (elim_injective hM hk).injOn _ (by rw [card_disjSum, card_univ, Fintype.card_fin]; omega)

/-- **Absorb.** -/
theorem absorb : Absorb := by
  intro g Ch C' hg hC hcard G hG
  have hM' := hM hg; have hκ' := hκ hg; have hf := ok_facts hg
  set P := lift C' (throughLanes g.κ univ G)
  have hdeg : P.natDegree ≤ g.D₀ := (natDegree_lift hM' hκ' C' _).trans (by omega)
  have hlanes : toLanes g.κ P = throughLanes g.κ univ G := funext fun s => by rw [Maps.toLanes_apply, lift_eval_lane hM' hκ']
  refine ⟨hdeg, fun j hj => lift_eval_helper hM' hκ' C' _ hj, hlanes, fun j hj => ?_, ?_⟩
  · rw [Pi.sub_apply, toHelpers_apply, hG j hj, lift_eval_helper hM' hκ' C' _ (hC hj), sub_zero]
  · rw [map_sub, throughLanes_toHelpers hM' g.κ univ P (degree_lt_of_natDegree_le hdeg (by rw [card_univ, Fintype.card_fin]; omega)),
      hlanes, sub_self]

end GyreHelped.Engine.Deal
