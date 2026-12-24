import LowerBounds.Copies.Proof.OracleRecovery
import LowerBounds.Copies.Proof.Net
/-! # Proof of the shared budget with a random oracle

Given the oracle, the processes share nothing but the network, so the merging lemma applies. -/
noncomputable section
namespace LowerBounds.Copies
open Classical Common LowerBounds.Leak Function Finset
open scoped ENNReal NNReal
variable {Ω K ι W St In Out : Type} {ℓ P : ℕ} (S : Hashed Ω K ι St In Out ℓ P) (π : Worlds ι W)
  (A : K → W → List (Option (Seen Out ℓ)) → In) (quiet : In) (n : ℕ)

theorem Worlds.heard_map {α β : Type} (who : ℕ → ι) (f : α → β) (i : ι) (h : List α) :
    π.heard who i (h.map f) = (π.heard who i h).map (Option.map f) := by
  unfold Worlds.heard
  apply List.ext_getElem (by simp)
  intro t h1 h2
  simp only [List.getElem_mapIdx, List.getElem_map]
  split_ifs <;> rfl

namespace Hashed
/-- The count of a process, read from what its world has heard. -/
def answersOf (i : ι) (l : List (Option (Entry Out ℓ P))) : ℕ :=
  (l.mapIdx fun t o => if S.who t = i ∧ (o.bind fun e => e.1.2).isSome then 1 else 0).sum

theorem answers_heard (i : ι) (h : List (Entry Out ℓ P)) : S.answersOf i (π.heard S.who i h) = S.answers i h := by
  unfold answersOf answers Worlds.heard
  congr 1
  apply List.ext_getElem (by simp)
  intro t h1 h2
  by_cases hw : S.who t = i <;> simp [hw]

theorem together_answers (i : ι) :
    (S.together π A n).map (fun z => S.answers i z.2) = S.lone π A quiet n i := by
  simp only [together, lone, play, PMF.map_bind, PMF.map_comp]
  congr 1; funext ω; congr 1; funext H
  have := congrArg (PMF.map fun v => S.answersOf i v.2) (merging _ _ _ _ _ (S.net (S.key ω) H) π
    (fun w l => A (S.record ω) w (l.map (Option.map Prod.fst))) quiet (S.first ω) n i)
  simp only [PMF.map_comp] at this
  have e : ((fun v : (ι → Option St) × List (Option (Entry Out ℓ P)) => S.answersOf i v.2) ∘
      π.view (S.net (S.key ω) H).who i) = fun x : Config ι St (Entry Out ℓ P) => S.answers i x.2 :=
    funext fun x => S.answers_heard π i x.2
  have e1 : (fun h : List (Entry Out ℓ P) => π.merged S.who (A (S.record ω)) (h.map Prod.fst)) =
      π.merged S.who fun w l => A (S.record ω) w (l.map (Option.map Prod.fst)) := by
    funext h; simp only [Worlds.merged, List.length_map, Worlds.heard_map]
  have e2 : (fun h : List (Entry Out ℓ P) => π.alone S.who (A (S.record ω)) quiet i (h.map Prod.fst)) =
      π.alone S.who (fun w l => A (S.record ω) w (l.map (Option.map Prod.fst))) quiet i := by
    funext h; simp only [Worlds.alone, List.length_map, Worlds.heard_map]
  rw [e] at this
  rw [e1, e2]
  exact this

theorem sum_answers [Fintype ι] (h : List (Entry Out ℓ P)) : ∑ i, S.answers i h = (responses h).length := by
  induction h using List.reverseRecOn with
  | nil => simp [answers, responses, samples]
  | append_singleton h o ih =>
    have : ∀ i, S.answers i (h ++ [o]) = S.answers i h + if S.who h.length = i ∧ o.1.2.isSome then 1 else 0 := by
      intro i; simp [answers, List.mapIdx_append]
    simp only [this, sum_add_distrib, ih]
    rcases o with ⟨⟨o, _ | a⟩, l⟩ <;> simp [responses, samples, List.filterMap_append]

theorem many_le {Q η B : ℕ} {v : ℝ≥0} {ε : ℝ≥0∞} {est : Estimate ℓ} (h : S.Short v η B)
    (hC : Ceiling S.chal v η B est Q ε) : (S.together π A n).toOuterMeasure {z | Q ≤ (responses z.2).length} ≤
      S.win π A n est Q + ε + S.stale π A n Q := by
  refine le_trans ?_ (add_le_add_left (add_le_add_right
    (oracleRecovery _ _ _ _ _ _ ℓ P Q n η B v ε est S (fun k => π.merged S.who (A k)) h hC) _) _)
  refine le_trans (MeasureTheory.measure_mono fun z hz => ?_) ((MeasureTheory.measure_union_le _ _).trans
    (add_le_add_left (MeasureTheory.measure_union_le _ _) _))
  by_cases hf : Fresh Q z.2
  · by_cases hg : est ((responses z.2).take Q) = z.1
    · exact Or.inl (Or.inl hg)
    · exact Or.inl (Or.inr ⟨hz, hf, hg⟩)
  · exact Or.inr hf
end Hashed

theorem oracleSure : OracleSure := by
  intro Ω K ι W St In Out _ ℓ P Q n η B v ε est S π A quiet X h hC hQ
  have h1 : (S.together π A n).toOuterMeasure {z | Q ≤ (responses z.2).length}ᶜ ≤
      ∑ i, (S.lone π A quiet n i).toOuterMeasure {x | x < X i} := by
    simp only [← S.together_answers π A quiet n, PMF.toOuterMeasure_map_apply]
    refine le_trans (MeasureTheory.measure_mono fun z hz => ?_) (MeasureTheory.measure_iUnion_fintype_le _ _)
    by_contra hc
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_ofPred_eq, not_exists, not_lt] at hc
    exact hz (hQ.trans ((sum_le_sum fun i _ => hc i).trans (S.sum_answers z.2).le))
  calc 1 = _ := (prob_compl (S.together π A n) {z | Q ≤ (responses z.2).length}).symm
    _ ≤ _ := add_le_add (S.many_le π A n h hC) h1
    _ = _ := by ring

theorem oracleMean : OracleMean := by
  intro Ω K ι W St In Out _ ℓ P Q n η B c v ε est S π A quiet h hC
  refine le_trans ?_ (add_le_add_right (mul_le_mul_right (S.many_le π A n h hC) _) _)
  simp only [← S.together_answers π A quiet n, mean_map]
  rw [← mean_sum, prob_eq, ← mean_mul, ← mean_const (S.together π A n) Q, ← mean_add]
  refine mean_mono fun z _ => ?_
  by_cases hz : Q ≤ (responses z.2).length
  · have : ∑ i, min (S.answers i z.2) c ≤ Fintype.card ι * c := by
      simpa using sum_le_card_nsmul univ (fun i => min (S.answers i z.2) c) c fun i _ => min_le_right _ _
    simp only [ind, Set.mem_ofPred_eq, hz, if_true, mul_one]
    refine le_add_left ?_
    exact_mod_cast this
  · have : ∑ i, min (S.answers i z.2) c ≤ Q :=
      (sum_le_sum fun i _ => min_le_left _ _).trans (by rw [S.sum_answers]; omega)
    refine le_add_right ?_
    exact_mod_cast this
end LowerBounds.Copies
