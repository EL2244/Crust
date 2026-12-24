import Selection.Spec.MqomOne.Share
import Selection.Proof.MqomOne.ShareParts1
import Selection.Proof.MqomOne.ShareParts2
import Selection.Proof.MqomOne.ShareParts3
import Selection.Proof.MqomOne.ShareParts4
import Selection.Proof.MqomOne.Correct
import Selection.Proof.MqomOne.ShareTree
/-! The share of admissible index vectors and the failure of `sel`. -/
namespace Selection.MqomOne
open Faest Faest.Enum Ratio Count Selection.Mqom
open Faest.Prog hiding pure bind

theorem fast_sum : sum 65 (fun i => fastPart i) = 1442326735850157292500098600214878255139742201237522528 := by
  simp only [sum, fastPart0, fastPart1, fastPart2, fastPart3, fastPart4, fastPart5, fastPart6, fastPart7, fastPart8, fastPart9,
    fastPart10, fastPart11, fastPart12, fastPart13, fastPart14, fastPart15, fastPart16, fastPart17, fastPart18,
    fastPart19, fastPart20, fastPart21, fastPart22, fastPart23, fastPart24, fastPart25, fastPart26, fastPart27,
    fastPart28, fastPart29, fastPart30, fastPart31, fastPart32, fastPart33, fastPart34, fastPart35, fastPart36,
    fastPart37, fastPart38, fastPart39, fastPart40, fastPart41, fastPart42, fastPart43, fastPart44, fastPart45,
    fastPart46, fastPart47, fastPart48, fastPart49, fastPart50, fastPart51, fastPart52, fastPart53, fastPart54,
    fastPart55, fastPart56, fastPart57, fastPart58, fastPart59, fastPart60, fastPart61, fastPart62, fastPart63,
    fastPart64]
  decide +kernel

theorem short_sum : sum 9 (fun i => shortPart i) = 31422285247032279343078053737345279086186155671896 := by
  simp only [sum, shortPart0, shortPart1, shortPart2, shortPart3, shortPart4, shortPart5, shortPart6, shortPart7,
    shortPart8]
  decide +kernel

theorem shorter_sum : sum 5 (fun i => shorterPart i) = 9499760656131183882038733995198561497137363047528 := by
  simp only [sum, shorterPart0, shorterPart1, shorterPart2, shorterPart3, shorterPart4]
  decide +kernel

theorem fast_count : count 17 274 (shapes 4352 24 0 1) ≤ 7 * 2 ^ 136 / 10 := by
  have := count_le (s := 1035820583246112503832868701695493225359938) (c := 2 ^ 163) fast_fits.1 fast_fits.2 (by decide)
    (by decide) (by decide) (by decide) fast_sum (by decide +kernel) (by decide +kernel) (by decide)
    (by exact_mod_cast fast_crude) (by decide +kernel)
  simp only [Nat.reduceAdd] at this
  omega

theorem short_count : count 12 158 (shapes 24576 24 0 1) ≤ 68 * 2 ^ 132 / 100 := by
  have := count_le (s := 44417866601698829833945194163583605997568) (c := 2 ^ 153) short_fits.1 short_fits.2 (by decide)
    (by decide) (by decide) (by decide) short_sum (by decide +kernel) (by decide +kernel) (by decide)
    (by exact_mod_cast short_crude) (by decide +kernel)
  simp only [Nat.reduceAdd] at this
  omega

theorem shorter_count : count 10 202 (shapes 81920 32 0 1) ≤ 9904 * 2 ^ 130 / 10000 := by
  have := count_le (s := 13480314913714782582542721869373801518080) (c := 2 ^ 153) shorter_fits.1 shorter_fits.2 (by decide)
    (by decide) (by decide) (by decide) shorter_sum (by decide +kernel) (by decide +kernel) (by decide)
    (by exact_mod_cast shorter_crude) (by decide +kernel)
  simp only [Nat.reduceAdd] at this
  omega

theorem shareBound : ShareBound := by
  have h {s t u : Rat} (hs : 1 - s ≤ t) (ht : t ≤ 1 - u) : u ≤ s := by grind
  exact ⟨h (long_le (P := .fast) (by decide) (by decide) fast_count) (by decide +kernel),
    h (long_le (P := .short) (by decide) (by decide) short_count) (by decide +kernel),
    h (long_le (P := .shorterOt) (by decide) (by decide) shorter_count) (by decide +kernel)⟩

theorem randomIndicesUniform : RandomIndicesUniform := by
  intro P H
  rw [randomIndices]
  have hM : ∀ x : BitVec 544, x.toNat < 2 ^ 544 := fun x => x.isLt
  generalize 2 ^ 544 = M at hM ⊢
  have hv {l} (m) (g : Vector (BitVec l) m → Rat) : (vec (bits _) m).expect g = avg g := (isUnif_bits _).vec m g
  refine ⟨fun n xs hx g => ?_, Seeds.always_iff.2 (all_bind.2 (all_of_forall (fun T t x h => ?_) _))⟩
  · simp only [bind_eq, pure_eq, expect_bind, expect_pure, hv, toBits_length, ite_true, ofBits_toBits]
    exact Scheme.reg_entries hM hx g
  · cases t <;> first | rfl | exact ite_eq_right (h.resolve_left fun e => e rfl)

theorem signs : Signs := fun P hP H => by
  have of {s : Rat} (h : s ≤ share P) (h' : 1 / 2 ^ 20 ≤ s / 2 ^ P.w) : 1 / 2 ^ 20 ≤ share P / 2 ^ P.w :=
    Rat.le_trans h' (div_le_div_right' (Rat.pow_nonneg (by decide)) h)
  have h0 : 1 / 2 ^ 20 ≤ share P / 2 ^ P.w := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl
    · exact of shareBound.1 (by decide +kernel)
    · exact of shareBound.2.1 (by decide +kernel)
    · exact of shareBound.2.2 (by decide +kernel)
  have h1 : share P / 2 ^ P.w ≤ 1 :=
    Rat.le_trans (div_le_div_right' (Rat.pow_nonneg (by decide)) share_le_one) (by cases P <;> decide +kernel)
  refine Scheme.rarelyFails (correct P) (fun R => Rat.le_trans ?_ (Scheme.all_miss h0 h1)) (by cases P <;> decide +kernel)
  simpa only [Scheme.all_iff_none, bind_eq, pure_eq, expect_bind, expect_pure, icm] using selWork P H R _ (Nat.le_refl _)

end Selection.MqomOne
