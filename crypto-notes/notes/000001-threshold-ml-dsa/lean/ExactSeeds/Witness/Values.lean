import ExactSeeds.Proof.ValuesCounts
import ExactSeeds.Proof.ValuesExact
/-! # Witnesses and controls for the tests on values

The premises of exactness can be met with a signature as the outcome, and each control drops one premise or rule and
shows a value at which the claim then fails. -/
noncomputable section
namespace ExactSeeds.Witness
open Classical Finset Common ExactSeeds.Proof
open LowerBounds.Exact (fixedHash)

/-! ## The zone under a false reply -/

/-- The number of distances in `[lo, hi]` that the table refuses after the shift `e` and the error `d` of a false reply. -/
def refusals (lo hi e d : ℤ) : ℕ := #{a ∈ Icc lo hi | Table ((a + e + d : ℤ) : Fp)}
theorem refusals_eq (lo hi e d : ℤ) : refusals lo hi e d = #{a ∈ Icc lo hi | (a + e + d + 196) % 1021 < 393} :=
  congrArg card (filter_congr fun _ _ => table_iff _)
/-- On 1,021 consecutive distances the table refuses 393, for every shift and every false reply. -/
theorem refusals_zone (lo e d : ℤ) : refusals lo (lo + 1020) e d = 393 := by
  have c : #(Icc (-196 : ℤ) 196) = 393 := by rw [Int.card_Icc]; rfl
  rw [refusals_eq, ← c]
  refine card_bij (fun a _ => (a + e + d + 196) % 1021 - 196) (fun a ha => ?_) (fun a ha b hb h => ?_) fun x hx => ?_
  · rw [mem_filter] at ha; rw [mem_Icc]; omega
  · rw [mem_filter, mem_Icc] at ha hb; omega
  · rw [mem_Icc] at hx
    exact ⟨lo + (x - e - d - lo) % 1021, by rw [mem_filter, mem_Icc]; omega, by omega⟩
/-- Control: with all 1,024 near distances live, the number refused under a false reply moves with the shift. -/
theorem all_near_moves : refusals (-512) 511 (-196) 700 = 396 ∧ refusals (-512) 511 196 700 = 393 := by
  simp only [refusals_eq]; decide +kernel
/-- Control: on the shorter zone `[-392, 392]`, which holds all values that can fail, the number refused under a false reply moves
with the shift by 236. -/
theorem short_zone_moves : refusals (-392) 392 (-196) 392 = 393 ∧ refusals (-392) 392 196 392 = 157 := by
  simp only [refusals_eq]; decide +kernel
/-- Control: if the lone point counts as a value of the zone, cell 15 holds two values in one class modulo the prime. -/
theorem lone_breaks_zone :
    ¬ ∀ (α : ZMod 16) (x : Fp), ∃! w : Fq, top w = α ∧ (kindW w = .live ∨ kindW w = .lone) ∧ (distW w : Fp) = x := by
  intro h
  have v : Valid 15 (-1) := .inr ⟨rfl, rfl⟩
  have v' : Valid 15 523775 := .inl (by omega)
  have k := kappa_point v
  have k' := kappa_point v'
  have d := distW_cases (point 15 (-1))
  have d' := distW_cases (point 15 523775)
  have := (h 15 ((-1 : ℤ) : Fp)).unique ⟨top_point v, .inr (kindW_lone.2 k), congrArg _ (by omega)⟩
    ⟨top_point v', .inl (kindW_live.2 (by omega)), congrArg _ (by omega)⟩
  rw [this] at k; omega

/-! ## The tests on one coefficient -/

/-- The lone point has the high bits 15 where the standard has 0, and it is refused for every shift. -/
theorem lone_point : ∃ w : Fq, top w = 15 ∧ useHint false w = 0 ∧ ∀ e, Refused (leakAt (kindW w) (distW w) e) := by
  have v : Valid 15 (-1) := .inr ⟨rfl, rfl⟩
  refine ⟨point 15 (-1), top_point v, ?_, fun e => (refused_leakAt ..).2 (.inl (kindW_lone.2 (kappa_point v)))⟩
  refine (Regularity.in_cell (a := 0) (j := -261888) ?_ (by omega) (by omega)).2 (by decide)
  rw [point, show ((15 : ZMod 16).val : ℤ) = 15 from rfl, ZMod.val_zero]; push_cast
  linear_combination q_zero
/-- Control: modulo 701 the table refuses a live value that passes the standard's test. -/
theorem table_701 : ∃ (w : Fq) (e : ℤ), |e| ≤ 196 ∧ kindW w = .live ∧ (((distW w + e : ℤ) : ZMod 701) + 196).val < 393 ∧
    |(decompose (w - e)).2| < 261888 - 196 := by
  have k := kappa_point (α := 0) (k := 511) (.inl (by omega))
  have d := distW_cases (point 0 511)
  refine ⟨point 0 511, 0, by decide, kindW_live.2 (by omega), ?_, (low_passes_iff _ (by decide)).2 (by omega)⟩
  rw [show distW (point 0 511) = 511 by omega]; decide
/-- Control: under a shift of size 400 a far value of the low part fails the standard's test, and no slot refuses it. -/
theorem low_long_shift : ∃ w : Fq, ¬ Refused (leakAt (kindW w) (distW w) (-400)) ∧
    ¬ |(decompose (w - ((-400 : ℤ) : Fq))).2| < 261888 - 196 := by
  have k := kappa_point (α := 0) (k := 512) (.inl (by omega))
  refine ⟨point 0 512, ?_, ?_⟩
  · rw [refused_leakAt, kindW_lone, kindW_live]; omega
  · rw [point_sub, low_point _ (by omega) (by omega)]; decide
/-- Control: the same for the nonce. -/
theorem nonce_long_shift : ¬ Refused (leakAt (kindY 523776) (distY 523776) 400) ∧ ¬ |(523776 + 400 : ℤ)| < 524288 - 196 := by
  refine ⟨?_, by decide⟩
  rw [refused_leakAt, (kindY_far (by omega) (by omega)).2 (by omega)]; simp
/-- Control: cell 0 has one more value than the others. A rule for hints that ignores this marks a value that keeps its
high bits. -/
theorem cell_zero : ∃ (r : Fq) (e' : ℤ), |(decompose r).2| < 261888 - 196 ∧ |e'| ≤ 200704 ∧
    G + e' ≤ 261888 - (decompose r).2 ∧ useHint false (r + e') = useHint false r := by
  have l := low_point 0 (k := 522888) (by omega) (by omega)
  have h := high_point 0 (k := 522888) (by omega) (by omega)
  have p : |(decompose (point 0 522888)).2| < 261888 - 196 := by rw [l]; decide
  refine ⟨point 0 522888, -888, p, by decide, by rw [l]; decide, not_not.1 (mt (hintRule _ _ p (by decide)).2 ?_)⟩
  rw [l, h, Hints]; decide

/-! ## The count -/

/-- Control: a count that reads the sure places only lets 56 hints pass. The premises of the rule for the count hold, the party does
not close, no place is sure, 56 places hint, and the full rule refuses. -/
theorem doubt_needed : ∃ (R : ℤ) (w1 : Vec 6 (ZMod 16)) (e' u m : Vec 6 ℤ), (∀ k, 197 ≤ u k ∧ u k ≤ G - 197) ∧
    (∀ k, 0 ≤ m k ∧ m k ≤ R) ∧ (∀ k, |e' k| ≤ 200704) ∧ ¬ Shut R w1 e' (u + m) ∧ sure R w1 e' (u + m) = ∅ ∧
    #{k | Hints (w1 k) (e' k) (u k)} = 56 ∧ ¬ Releases R w1 e' (u + m) m := by
  have hu : ∀ k : Fin (6 * 256), 197 ≤ (fun _ => 999 : Vec 6 ℤ) k ∧ (fun _ => 999 : Vec 6 ℤ) k ≤ G - 197 := fun _ => by
    simp only [G]; omega
  have hm : ∀ k : Fin (6 * 256), 0 ≤ (fun _ => 10 : Vec 6 ℤ) k ∧ (fun _ => 10 : Vec 6 ℤ) k ≤ 1023 := fun _ => by
    simp only; omega
  have he : ∀ k : Fin (6 * 256), |(fun k => if k.val < 56 then 1000 else 0 : Vec 6 ℤ) k| ≤ 200704 := fun _ => by
    simp only; split_ifs <;> decide
  have s : sure 1023 0 (fun k => if k.val < 56 then 1000 else 0) ((fun _ => 999) + fun _ => 10) = ∅ :=
    eq_empty_of_forall_notMem fun k hk => by
      have := (mem_sure.1 hk).2
      simp only [Hints, highEnd, G, Pi.add_apply] at this
      split_ifs at this <;> omega
  have c : #{k : Fin (6 * 256) | Hints ((0 : Vec 6 (ZMod 16)) k) (if k.val < 56 then 1000 else 0) 999} = 56 := by
    rw [filter_congr (q := fun k => k.val < 56) fun k _ => by simp only [Hints, G]; split_ifs <;> omega,
      Fin.card_filter_val_lt]
    rfl
  refine ⟨1023, 0, _, _, _, hu, hm, he, ?_, s, c, ?_⟩
  · rw [Shut, s, card_empty]
    rintro (⟨k, hk⟩ | h)
    · exact hk (by simp only [Pi.add_apply, G]; omega)
    · omega
  · rw [countRule _ _ _ _ _ hu hm he, c]; omega

/-! ## One attempt -/

theorem kappa_at_zero : kappa 0 = 261888 := by
  have := kappa_point (α := 0) (k := 261888) (.inl (by omega))
  rwa [point, ZMod.val_zero, show (523776 * ((0 : ℕ) : ℤ) + 261888 - 261888 : ℤ) = 0 from rfl, Int.cast_zero] at this
theorem zero_short : size (0 : Pair).1 ≤ 4 ∧ size (0 : Pair).2 ≤ 4 := by
  simp only [Prod.fst_zero, Prod.snd_zero, size_zero, Nat.zero_le, and_self]
theorem not_over_empty (n J : ℕ) (pos : 0 < J) (nodes starts : List (ℕ × ℕ)) : ¬ (tree n J pos nodes starts).Over ∅ := by
  simp [tree]
/-- Under the zero key, a nonce `y` with `A y = 0` that passes the test on the response gives a signature in the standard's pass. -/
theorem pass_signs (H : Bytes → Out) (A : Mat) (mu : Bytes) {y : Vec 5 ℤ} (hA : A.app (modq y) = 0)
    (hy : ∀ i, -524091 ≤ y i ∧ y i ≤ 524091) : ∃ sg, pass (fixedHash H) A 0 mu y = pure (some sg) := by
  have l : low (Common.image A 0) = 0 := by
    rw [image_zero]; funext k; simp [low_form, modpm]
  refine ⟨_, (pass_fixed H A mu zero_short.1 zero_short.2 (fun i => by have := hy i; omega) hA.symm rfl rfl).trans (congrArg pure (if_pos ?_))⟩
  simp only [Prod.fst_zero, Prod.snd_zero, l, scale_zero]
  have e : |(0 : ℤ)| ≤ 196 := by decide
  refine ⟨fun k => (passW_iff (0 : Fq) e).2 ?_, fun i => (passY_iff ?_ ?_ e).2 ?_, ?_⟩
  · rw [kappa_at_zero]; omega
  · have := hy i; omega
  · have := hy i; omega
  · have := hy i; omega
  · rw [filter_false_of_mem fun k _ => ?_, card_empty]
    · omega
    · simp only [Hints, G, Pi.zero_apply, kappa_at_zero]; split_ifs <;> omega
/-- The premises of exactness can be met at the design's slots, with a signature as the outcome. -/
theorem honest_signs (H : Bytes → Out) (A : Mat) (mu : Bytes) :
    ∃ sg, honest (fixedHash H) design 2046 A 0 mu 0 (fun _ => 1023) = pure (some sg) := by
  have hA : A.app (modq 0) = 0 := by rw [modq_zero, app_zero]
  obtain ⟨sg, h⟩ := pass_signs H A mu hA fun _ => by simp
  have fw : near (leakW 0 0) = ∅ := eq_empty_of_forall_notMem fun k hk =>
    (mem_near _ k).1 hk (by simp only [leakW, leakAt, Pi.zero_apply, kindW_far, kappa_at_zero]; omega)
  have fy {n : ℕ} : near (leakY (0 : Vec n ℤ) 0) = ∅ := eq_empty_of_forall_notMem fun k hk =>
    (mem_near _ k).1 hk ((kindY_far (y := 0) (by omega) (by omega)).2 (by omega))
  refine ⟨sg, (exact H design 2046 A 0 mu 0 _ zero_short.1 zero_short.2 (fun _ => by simp) fun _ => by omega).trans ((if_neg ?_).trans h)⟩
  rw [hA, Slots.Over, fw, keptOf_leakY, freshOf_leakY, show keptOf (0 : Vec 5 ℤ) = 0 from rfl,
    show freshOf (0 : Vec 5 ℤ) = 0 from rfl, fy, fy]
  rintro (h | h | h) <;> exact not_over_empty _ _ _ _ _ h
/-- Control: an overflow matters. On a nonce whose values are all near and all pass, the standard's pass signs and the steps after
the message release nothing. -/
theorem overflow_refuses (H : Bytes → Out) (mu : Bytes) : (∃ sg, pass (fixedHash H) 0 0 mu (fun _ => 523800) = pure (some sg)) ∧
    honest (fixedHash H) design 2046 0 0 mu (fun _ => 523800) (fun _ => 1023) = pure none := by
  refine ⟨pass_signs H 0 mu (funext fun k => by simp [Mat.app, ringMul]) fun _ => by omega,
    (exact H design 2046 0 0 mu _ _ zero_short.1 zero_short.2 (fun _ => by omega) fun _ => by omega).trans (if_pos (.inr (.inr ?_)))⟩
  have u : near (freshOf (leakY (fun _ => 523800) 0)) = univ := eq_univ_of_forall fun k =>
    (mem_near _ k).2 (mt (kindY_far (y := 523800) (by omega) (by omega)).1 (by omega))
  rw [u]
  exact design.fresh.full _ (by rw [card_univ, Fintype.card_fin]; decide)
end ExactSeeds.Witness
