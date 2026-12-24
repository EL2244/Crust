import Selection.Proof.Seeds.Both
import Selection.Proof.Sdith.Bound
import Selection.Proof.Sdith.Games
import Selection.Proof.Sdith.Zero
import Selection.Spec.Sdith.Meaning
/-! The reductions to one key: their calls, and their advantages for an ideal cipher. -/
namespace Selection.Sdith
open Faest Seeds Ratio
open Faest.Prog hiding pure bind
variable {P : Params}

theorem place_mean {H : Hashes P} {qp q : Nat} {D : (scheme P).Distinguisher} (hD : Spends H qp D q) (i p : Nat) :
    let B := (tree P).treeAdv qp D
    let inMean := q + meanCalls (cipherIn H) gen + qp * (selCalls H + P.sessionCalls)
    (∀ j, meanCalls (cipherIn H)
      ((placeAdv children (levelAdv children leafValues B j) i p).play (prfWorld .uniform)) ≤ inMean) ∧
    meanCalls (cipherIn H) ((placeAdv leafValues (leafAdv B) i p).play (prfWorld .uniform)) ≤ inMean := by
  intro B inMean
  have hs := shape P
  have up {n : Nat} (h : n ≤ P.sessionCalls) :
      q + meanCalls (cipherIn H) gen + qp * (selCalls H + n) ≤ inMean :=
    Rat.add_le_add_left.2 (Rat.mul_le_mul_of_nonneg_left (Rat.add_le_add_left.2 (by exact_mod_cast h)) Rat.natCast_nonneg)
  refine ⟨fun j => Rat.le_trans (mean_place (b := 2) (c := P.tau * P.depth * 2 + P.tau * 11) qp hD
      (fun _ _ _ => encAll_calls _ _) (fun i => (hs i).2.1 j) ?_ i p) (up (by cases P <;> decide)),
    Rat.le_trans (mean_place (b := 11) (c := 0) qp hD (fun _ _ _ => encAll_calls _ _) (fun i => (hs i).2.2.1) ?_ i p)
      (up (by cases P <;> decide))⟩
  · rintro i ⟨salt, cs⟩ -
    refine ⟨((resume_calls (a := 2) (b := 11) (fun _ _ _ => encAll_calls _ _) (fun _ _ _ => encAll_calls _ _)
      salt j _ cs).map _).mono ?_, (resume_format salt j _ cs).bind fun _ h => h⟩
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (inner_le (hs i).1 (hs i).2.1)) (Nat.mul_le_mul_right _ (hs i).2.2.1)
  · rintro i ⟨salt, outs⟩ hf
    refine ⟨((atMost_mapList (n := 0) fun _ _ => (atMost_bits _ 0).map _).map _).mono (by omega),
      (all_tags _).bind fun _ h => ⟨h, List.map_fst_zip (Nat.le_of_eq (Eq.symm hf))⟩⟩

theorem oneKeyReductions : OneKeyReductions := fun _ _ _ _ hD _ i p => place_mean (spends_of hD) i p

theorem bound_one {m : Nat} (hm : m = 2 ∨ m = 11) {y z : Rat} (h0 : 0 ≤ z) (h : y ≤ z) :
    bound 128 P.saltBits 1 0 m 1 1 1 y ≤ 3 * z / 2 ^ 128 + 1 / 2 ^ 95 := by
  have hb : bound 128 P.saltBits 1 0 m 1 1 1 y = (bound 128 P.saltBits 1 0 m 1 1 1 1 - bound 128 P.saltBits 1 0 m 1 1 1 0) * y +
      bound 128 P.saltBits 1 0 m 1 1 1 0 := by
    simp only [bound, Rat.div_def]; grind
  have ⟨h1, h2, h3⟩ : 0 ≤ bound 128 P.saltBits 1 0 m 1 1 1 1 - bound 128 P.saltBits 1 0 m 1 1 1 0 ∧
      bound 128 P.saltBits 1 0 m 1 1 1 1 - bound 128 P.saltBits 1 0 m 1 1 1 0 ≤ 3 * ((2 : Rat) ^ 128)⁻¹ ∧
      bound 128 P.saltBits 1 0 m 1 1 1 0 ≤ 1 / 2 ^ 95 := by
    rcases hm with rfl | rfl <;> cases P <;> decide +kernel
  have h4 := Rat.mul_le_mul_of_nonneg_left h h1
  have h5 := Rat.mul_le_mul_of_nonneg_right h2 h0
  rw [hb, Rat.div_def (3 * z)]
  generalize bound 128 P.saltBits 1 0 m 1 1 1 1 - bound 128 P.saltBits 1 0 m 1 1 1 0 = a at *
  generalize ((2 : Rat) ^ 128)⁻¹ = t at *
  grind

theorem averaged_one {hashes qp D q'} (h : Budget (P := P) hashes qp D q') {m : Nat} (hm : m = 2 ∨ m = 11)
    {x e : Hashes P → Rat} (hx : ∀ H, Within (x H) (bound 128 P.saltBits 1 0 m 1 1 1 (e H)))
    (he : ∀ (q : Nat) H, Spends H qp D q → e H ≤ q + meanCalls (cipherIn H) gen + qp * (selCalls H + P.sessionCalls)) :
    Within (hashes.expect x) (oneKeyError P qp q') := by
  obtain ⟨-, ⟨q, hD, hq⟩, hs⟩ := h.spent
  have h0 (H : Hashes P) {α : Type} (p : Prog (O P) α) : 0 ≤ meanCalls (cipherIn H) p :=
    expect_nonneg _ fun _ => expect_nonneg _ fun _ => Rat.natCast_nonneg
  have h1 : hashes.expect selCalls ≤ selBudget P := by
    unfold selBudget; split
    · exact_mod_cast hs (by assumption)
    · exact expect_le _ fun _ => selCalls_hash (Bool.eq_false_iff.2 (by assumption))
  have h2 (H) : bound 128 P.saltBits 1 0 m 1 1 1 (e H) ≤
      3 * ((2 : Rat) ^ 128)⁻¹ * (q + meanCalls (cipherIn H) gen + qp * (selCalls H + P.sessionCalls)) + 1 / 2 ^ 95 := by
    refine Rat.le_trans (bound_one hm ?_ (he q H (hD H))) (le_of_eq' (by rw [Rat.div_def (3 * _), Rat.mul_assoc, Rat.mul_comm _ (_⁻¹), Rat.mul_assoc]))
    exact Rat.add_nonneg (Rat.add_nonneg Rat.natCast_nonneg (h0 _ _))
      (Rat.mul_nonneg Rat.natCast_nonneg (Rat.add_nonneg (h0 _ _) Rat.natCast_nonneg))
  have h4 : (hashes.expect fun H => bound 128 P.saltBits 1 0 m 1 1 1 (e H)) ≤ oneKeyError P qp q' := by
    refine Rat.le_trans (expect_mono _ h2) ?_
    rw [show oneKeyError P qp q' = 3 * (q' + qp * (selBudget P + P.sessionCalls : Nat)) / 2 ^ 128 + 1 / 2 ^ 95 from rfl]
    simp only [expect_add, expect_mul_left, expect_const, Rat.div_def (3 * _), Rat.natCast_add]
    have h5 := Rat.mul_le_mul_of_nonneg_left h1 (Rat.natCast_nonneg (a := qp))
    have ht : 0 ≤ ((2 : Rat) ^ 128)⁻¹ := by decide +kernel
    have h6 := Rat.mul_le_mul_of_nonneg_right hq ht
    have h7 := Rat.mul_le_mul_of_nonneg_right h5 ht
    clear hs h1 h5 hq
    unfold genCalls at h6
    generalize ((2 : Rat) ^ 128)⁻¹ = t at *
    grind
  refine ⟨Rat.le_trans (expect_mono _ fun H => (hx H).1) h4, Rat.le_trans (le_of_eq' ?_)
    (Rat.le_trans (expect_mono _ fun H => (hx H).2) h4)⟩
  have := expect_mul_left hashes (-1) x
  simp only [Rat.neg_mul, Rat.one_mul] at this
  exact this.symm

theorem place_ideal {hashes qp D q'} (h : Budget (P := P) hashes qp D q') (i p : Nat) :
    let B := (tree P).treeAdv qp D
    (∀ j, Within (mean hashes fun f => advPrf f children (placeAdv children (levelAdv children leafValues B j) i p))
      (oneKeyError P qp q')) ∧
    Within (mean hashes fun f => advPrf f leafValues (placeAdv leafValues (leafAdv B) i p)) (oneKeyError P qp q') := by
  intro B
  obtain ⟨h1, h2, -⟩ := zkFromOneKey _ _ _ _ (tree P) (zeroFns P) sim P.tau P.depth qp D ((treeFits P).1 _) (shape P)
  have e := (labelsFit P fun _ _ => 0).2.2.2.2
  have hl : P.saltBits ≤ 128 := by cases P <;> decide
  refine ⟨fun j => averaged_one h (.inl rfl) (fun H => prfIdeal _ _ _ _ _ _ _ _ 1 1 1 1 _ (labelsFit P H).1
      (labelsFit P H).2.2.1 hl (by omega) (by omega) (names_mono (h1 j i p) ?_)) fun _ _ hD => (place_mean hD i p).1 j,
    averaged_one h (.inr rfl) (fun H => prfIdeal _ _ _ _ _ _ _ _ 1 1 1 1 _ (labelsFit P H).2.1
      (labelsFit P H).2.2.2.1 hl (by omega) (by omega) (names_mono (h2 i p) ?_)) fun _ _ hD => (place_mean hD i p).2⟩
  · rintro l ⟨h1, h2, i, h3⟩
    exact ⟨h2, fun salt => apart_of_subset (rest₁ := []) (e i salt) h1 h3⟩
  · rintro l ⟨h1, h2, i, h3⟩
    exact ⟨h2, fun salt => apart_of_subset (rest₂ := []) (by rw [List.append_nil]; exact e i salt) h1 h3⟩

theorem mean_add (h) (x y : (scheme P).Others → Rat) : mean h (fun f => x f + y f) = mean h x + mean h y := by
  simp only [mean, icm, expect_add]

theorem mean_sum_le (h) (n : Nat) {g : Nat → (scheme P).Others → Rat} {a : Rat} (hg : ∀ j, mean h (g j) ≤ a) :
    mean h (fun f => sumTo n fun j => g j f) ≤ n * a := by
  induction n with
  | zero => simp [mean, icm, sumTo]
  | succ n ih =>
    simp only [sumTo_succ]
    rw [mean_add h (fun f => sumTo n fun j => g j f) (g n), Rat.natCast_add]
    have := hg n
    grind

theorem oneKeyOfIdeal : OneKeyOfIdeal := by
  intro P hashes qp D q' h B
  have key := place_ideal h
  refine ⟨key, ?_⟩
  have N f := zkFromPrf _ _ _ _ (tree P) f sim P.tau P.depth qp D ((treeFits P).1 f) (shape P)
  have e f : (scheme P).advZk f sim qp D =
      sumTo P.depth (fun j => sumTo qp fun i => sumTo P.tau fun p =>
        advPrf f children (placeAdv children (levelAdv children leafValues B j) i p)) +
      sumTo qp fun i => sumTo P.tau fun p => advPrf f leafValues (placeAdv leafValues (leafAdv B) i p) := by
    rw [zkIsTree _ _ _ _ (tree P) f sim qp D ((treeFits P).1 f),
      treeHybrids _ _ _ _ f _ _ _ qp P.depth (treeAdv_names (tree P) qp D fun i => (shape P i).1)]
    congr 1
    · exact sumTo_congr fun j _ => (prfFromOneKey _ _ _ _ f _ _ qp P.tau (names_mono ((N f).1 j) fun _ h => h.2.1)).2
    · exact (prfFromOneKey _ _ _ _ f _ _ qp P.tau (names_mono (N f).2.1 fun _ h => h.2.1)).2
  simp only [e, oneKeyBound]
  rw [mean_add]
  have a := mean_sum_le hashes P.depth fun j => mean_sum_le hashes qp fun i => mean_sum_le hashes P.tau fun p =>
    ((key i p).1 j).1
  have b := mean_sum_le hashes qp fun i => mean_sum_le hashes P.tau fun p => (key i p).2.1
  grind

theorem oneKeyLevel : OneKeyLevel := fun P => by cases P <;> decide +kernel

end Selection.Sdith
