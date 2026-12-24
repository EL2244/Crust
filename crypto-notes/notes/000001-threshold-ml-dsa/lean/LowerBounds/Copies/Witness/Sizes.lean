import LowerBounds.Copies.Proof.Sizes
import LowerBounds.Copies.Proof.Uniform
import LowerBounds.Copies.Witness.Draws
/-! # Witnesses and controls for rules that read sizes

At 17 of 25 there are 9 honest parties. Let 21 parties be live, so a session has 5 honest signers and weighs 21/85. Each
party counts its sessions and stops at a cap `X`. This rule reads sizes, each group gets `X` sessions alone, and the key
falls at `X = 150,906,177`, about 2.25 times `2^26`. No plan gets more than `m X / h` sessions from such counters, so the
attack is the best one against them. A rule that reads a mark escapes the count. -/
noncomputable section
namespace LowerBounds.Copies.SizeWitness
open Classical Common LowerBounds.Leak Function Finset
open scoped ENNReal NNReal
attribute [local irreducible] LowerBounds.Leak.Ball

/-- A party answers while it has answered fewer than `X` sessions. -/
def counter (m X : ℕ) : SizeRule m := fun _ l _ => l.length < X

theorem counter_lone {m : ℕ} (X s : ℕ) (G : Finset (Fin m)) : ∀ (k : ℕ) (seen : Sizes m),
    (∀ i ∈ G, (seen i).length + k ≤ X) → completed (counter m X) s (List.replicate k G) seen = k
  | 0, _, _ => rfl
  | k + 1, seen, h => by
    have hall : ∀ i ∈ G, counter m X i (seen i) s := fun i hi => by have := h i hi; unfold counter; omega
    simp only [List.replicate_succ, completed]
    rw [if_pos hall, counter_lone X s G k _ fun i hi => by
      have := h i hi
      rw [noted, if_pos ⟨hi, hall i hi⟩, List.length_append, List.length_singleton]; omega]
    omega

/-- **The windows are the best plan against counters.** No list of sessions with `h` honest signers completes more than
`m X / h` of them. -/
theorem counter_tight {m : ℕ} (X s h : ℕ) : ∀ (L : List (Finset (Fin m))) (seen : Sizes m), (∀ G ∈ L, #G = h) →
    (∀ i, (seen i).length ≤ X) → completed (counter m X) s L seen * h + ∑ i, (seen i).length ≤ m * X
  | [], seen, _, hs => by
    simpa [completed] using sum_le_card_nsmul univ (fun i => (seen i).length) X fun i _ => hs i
  | G :: rest, seen, hL, hs => by
    have ih := counter_tight X s h rest (noted (counter m X) s G seen) (fun G' hG' => hL G' (List.mem_cons_of_mem _ hG'))
      fun i => by
        unfold noted; split_ifs with hc
        · have := hc.2; unfold counter at this; simp; omega
        · exact hs i
    have hsum : ∑ i, (noted (counter m X) s G seen i).length =
        ∑ i, (seen i).length + #{i | i ∈ G ∧ counter m X i (seen i) s} := by
      rw [card_filter, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by unfold noted; split_ifs <;> simp
    simp only [completed]
    split_ifs with hall
    · have : #{i | i ∈ G ∧ counter m X i (seen i) s} = h := by
        rw [← hL G List.mem_cons_self]; congr 1; ext i; simpa using hall i
      rw [hsum, this] at ih; nlinarith
    · rw [hsum] at ih; simp only [zero_add]; omega

variable (X : ℕ) (s : Vec 6 ℤ) (d : PMF (Vec 6 ℤ))

/-- Nine honest parties with counters. A session of five of them shows a response if all five accept. -/
def key : Capped Unit Unit Unit (Sizes 9) (Finset (Fin 9)) Unit 6 where
  start := PMF.pure ()
  key _ := s
  first _ _ := fun _ => []
  record _ := ()
  who _ := ()
  code := ⟨fun _ st G => if #G = 5 ∧ ∀ i ∈ G, counter 9 X i (st i) 21
    then d.map fun y => (noted (counter 9 X) 21 G st, (), some y) else PMF.pure (noted (counter 9 X) 21 G st, (), none), fun st _ => st⟩
  chal := Witness.uniform

theorem reads : (key X s d).ReadsSizes (fun _ => 21 / 85) (counter 9 X) id 17 5 := by
  refine ⟨fun _ => rfl, fun t st G _ r hr => ?_, fun _ _ => rfl, fun t st G hG hall r hr => ?_⟩
  · simp only [key] at hr
    split_ifs at hr
    · obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; rfl
    · rw [(PMF.mem_support_pure_iff _ _).1 hr]; rfl
  · simp only [key] at hr
    rw [if_pos ⟨hG, hall⟩] at hr
    obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact ⟨rfl, by norm_num⟩

theorem weighted (hs : size s ≤ 68) (hd : Draws d (12000 ^ 2) 96000) :
    (key X s d).Weighted (fun _ => 21 / 85) 49 (6000 ^ 2) 68 48000 := by
  refine ⟨by norm_num, ⟨Witness.uniform_fair, Witness.uniform_ball⟩, fun _ => hs,
    fun _ => by rw [← NNReal.coe_le_coe]; norm_num, fun t st m r hr y hy => ?_, fun t st m k a => ?_⟩
  · have : size y ≤ 96000 := by
      simp only [key] at hr
      split_ifs at hr
      · obtain ⟨y', h, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
        exact Option.some.inj hy ▸ hd.size y' h
      · rw [(PMF.mem_support_pure_iff _ _).1 hr] at hy; simp at hy
    have : (size y : ℝ) ≤ 96000 := by exact_mod_cast this
    rw [← NNReal.coe_le_coe]; push_cast; linarith
  · by_cases hc : #m = 5 ∧ ∀ i ∈ m, counter 9 X i (st i) 21
    · simp only [key, if_pos hc]
      exact hd.weighed (by rw [← NNReal.coe_le_coe]; norm_num) _ k a
    · simp [key, if_neg hc, Copies.mean_pure]

theorem falls_of (hs : size s ≤ 68) (hd : Draws d (12000 ^ 2) 96000)
    (hX : ((2 ^ 26 : ℕ) : ℝ) * ((17 : ℕ) / (17 - 1 + 5 : ℕ)) * (5 : ℕ) ^ 2 / (9 : ℕ) + 1 ≤ X) :
    ∃ plan : ℕ → Finset (Fin 9), ((key X s d).play (fun _ seen => plan seen.length) (9 * X / 5)).toOuterMeasure
      {z | weightedMean 49 (weighed (fun _ => 21 / 85) z.2) ≠ z.1} ≤ .ofReal (1 / 16) := by
  obtain ⟨plan, h⟩ := sizeRules _ _ _ _ 6 49 (2 ^ 26) 68 48000 9 17 5 X _ _ _ _ _ (weighted X s d hs hd)
    (reads X s d) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun G _ => counter_lone _ _ G _ _ fun _ _ => by simp) hX
  exact ⟨plan, h.trans (ENNReal.ofReal_le_ofReal bound_17_25)⟩

/-- **Witness.** At 17 of 25 with 21 live parties, counters with the cap 150,906,177 meet every premise, and a fixed plan
gives the block `s₂` but for a chance of 1/16, under the uniform challenges of ML-DSA-65. -/
theorem falls (hs : size s ≤ 68) (hd : Draws d (12000 ^ 2) 96000) :
    ∃ plan : ℕ → Finset (Fin 9), ((key 150906177 s d).play (fun _ seen => plan seen.length) (9 * 150906177 / 5)).toOuterMeasure
      {z | weightedMean 49 (weighed (fun _ => 21 / 85) z.2) ≠ z.1} ≤ .ofReal (1 / 16) :=
  falls_of 150906177 s d hs hd (by norm_num)

/-- **Control.** Let each request name a slot below `X`, and let a party answer only slots above its last one. Then groups of
five among nine complete at most `X` sessions in all, while each group alone completes `X` and the windows would give
`9 X / 5`. -/
theorem marks_escape (X n : ℕ) (group : Fin n → Finset (Fin 9)) (slot : Fin n → ℕ) (hg : ∀ r, #(group r) = 5 ∧ slot r < X)
    (rising : ∀ r r', r < r' → ¬ Disjoint (group r) (group r') → slot r < slot r') : n ≤ X := by
  have mono : StrictMono slot := fun r r' h => rising r r' h fun hd => by
    have := card_le_univ (group r ∪ group r')
    rw [card_union_of_disjoint hd, (hg r).1, (hg r').1] at this
    simp at this
  simpa using card_le_card_of_injOn (s := univ) (t := range X) slot (fun r _ => by simpa using (hg r).2) mono.injective.injOn

theorem meanShare_size {N c h : ℕ} (φ : ℕ → ℝ) (hc : c ≤ N) (hh : h ≤ N - c) :
    meanShare N c (fun _ G => φ #G) h = φ h := by
  have hp : (0 : ℝ) < N.choose c * (N - c).choose h := by
    have := Nat.choose_pos hc; have := Nat.choose_pos hh; positivity
  rw [meanShare, div_eq_iff hp.ne', ← sum_pairsOf N c h fun _ G => φ #G, ← card_pairsOf, mul_comm, ← nsmul_eq_mul,
    ← sum_const]
  exact sum_congr rfl fun p hp => by rw [(mem_powersetCard.1 (mem_filter.1 hp).2.2).2]

theorem sum_groups_le {N c k : ℕ} {C : Finset (Fin N)} {G : Fin k → Finset (Fin N)} (hC : #C = c)
    (hG : ∀ j, (G j).Nonempty ∧ Disjoint C (G j)) (hp : Pairwise fun i j => Disjoint (G i) (G j)) :
    ∑ j, #(G j) ≤ N - c := by
  rw [← card_biUnion fun i _ j _ h => hp h, ← hC]
  refine (card_le_card (t := univ \ C) fun x hx => ?_).trans (by simp [card_univ_sdiff])
  obtain ⟨j, -, hj⟩ := mem_biUnion.1 hx
  exact mem_sdiff.2 ⟨mem_univ _, fun hxC => disjoint_left.1 (hG j).2 hxC hj⟩

/-- **Witness.** A split budget, in which each of the nine honest parties at 17 of 25 spends a tenth, is shared, and it
brings `χ(5) + 4 χ(1)` to 9/10. -/
theorem split_shared : SharedBudget 25 16 (fun _ G => (#G : ℝ) / 10) ∧
    meanShare 25 16 (fun _ G => (#G : ℝ) / 10) 5 + 4 * meanShare 25 16 (fun _ G => (#G : ℝ) / 10) 1 = 9 / 10 := by
  refine ⟨fun k C G hC hG hp => ?_, ?_⟩
  · have : ((∑ j, #(G j) : ℕ) : ℝ) ≤ 9 := by exact_mod_cast sum_groups_le hC hG hp
    rw [← sum_div, ← Nat.cast_sum]; linarith
  · rw [meanShare_size (fun n => (n : ℝ) / 10) (by norm_num) (by norm_num),
      meanShare_size (fun n => (n : ℝ) / 10) (by norm_num) (by norm_num)]
    norm_num

/-- **Control.** A budget that only groups of five or more may spend is shared too, since two such groups meet. Two sizes
of five pass the nine honest parties, and their means add up to more than 1. -/
theorem sizes_must_fit : SharedBudget 25 16 (fun _ G => if 5 ≤ #G then (9 / 10 : ℝ) else 0) ∧
    1 < 2 * meanShare 25 16 (fun _ G => if 5 ≤ #G then (9 / 10 : ℝ) else 0) 5 := by
  refine ⟨fun k C G hC hG hp => ?_, ?_⟩
  · have h1 := sum_groups_le hC hG hp
    have h2 : #{j | 5 ≤ #(G j)} * 5 ≤ ∑ j, #(G j) :=
      (card_nsmul_le_sum _ (fun j => #(G j)) 5 fun j hj => (mem_filter.1 hj).2).trans
        (sum_le_sum_of_subset (filter_subset _ _))
    have h3 : (#{j | 5 ≤ #(G j)} : ℝ) ≤ 1 := by exact_mod_cast (show #{j | 5 ≤ #(G j)} ≤ 1 by omega)
    rw [← sum_filter, sum_const, nsmul_eq_mul]; linarith
  · rw [meanShare_size (fun n => if 5 ≤ n then (9 / 10 : ℝ) else 0) (by norm_num) (by norm_num)]
    norm_num
end LowerBounds.Copies.SizeWitness
