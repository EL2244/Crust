import Ml87.Glaze.Moulin.Proof.Engine.EndRuns
-- A copy of `Moulin.Proof.Engine.EndThrough`, cut to what is used here, with no constant changed.
noncomputable section
namespace Moulin.Engine.End
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G} {κ : Dist → ℝ≥0∞} {m : Bool} {b B : ℝ≥0∞} {paid : Finset ℕ}
variable {ρ : Rules G} {s : Crs G} {μ : Mode F} {exact : ℕ → Bool} {w : World G}

theorem start_rel (hf : Flags m paid ρ μ exact)
    (hB : ∀ c t j, cost κ (drawn j) + ⨆ x, cost κ (μ.code c (scene ρ s t) j x).run ≤ B) (hw : Funded κ paid B ρ w b)
    (j : Party G) (t : Task G) : Rel κ m (fun r b' => Funded κ paid B ρ r.2 b') b (answer ρ s μ (.start j t) w)
      (answer ρ s { μ with exact := exact } (.start j t) w) := by
  simp only [answer]
  split
  swap; · exact .ret hw
  rename_i hc
  replace hc : w.runs.length < ρ.nb := hc.2.2.1
  set c := w.runs.length
  set h := (honest t.old).head? = some j
  have ho := hw.2
  rw [owed_split _ c, List.getElem?_eq_none le_rfl] at ho
  refine (hf.advance hc h (drawn j) ((if c ∈ paid ∧ h then ⨆ x, cost κ (μ.code c (scene ρ s t) j x).run else 0) +
    owed κ (paid.erase c) B w.runs) (le_trans ?_ ho)).bind ?_
  · rw [← add_assoc]; gcongr
    by_cases hp : c ∈ paid ∧ h
    · simpa only [hp, and_self, if_true, Option.elim] using hB c t j
    · simp only [hp, if_false, add_zero, zero_le]
  rintro (x | y) b' ⟨h1, h2, h3⟩
  · refine hf.settle (by simpa using hc) (by simp [c]) _ _ (le_trans ?_ (le_add_self.trans h1))
    rw [owed_append]; gcongr
    by_cases hp : c ∈ paid ∧ h
    · refine (if_pos hp).trans_le (le_of_le_of_eq ?_ (if_pos hp).symm)
      rw [if_pos (show _ = some j from hp.2)]; exact le_iSup (fun x => cost κ (μ.code c (scene ρ s t) j x).run) x
    · exact (if_neg hp).trans_le zero_le
  · by_cases hp : c ∈ paid ∧ h
    · exact absurd (h2 hp (.drawn j)) (by simp)
    · exact .ret (h3 hp ▸ hw)
theorem reply_rel (hf : Flags m paid ρ μ exact) (hw : Funded κ paid B ρ w b) (c r held off) :
    Rel κ m (fun r b' => Funded κ paid B ρ r.2 b') b (answer ρ s μ (.reply c r held off) w)
      (answer ρ s { μ with exact := exact } (.reply c r held off) w) := by
  simp only [answer]
  split
  swap; · exact .ret hw
  rename_i a ha
  have hc : c < w.runs.length := (List.getElem?_eq_some_iff.1 ha).1
  split
  swap; · exact .ret hw
  rename_i e k hk
  split
  swap; · exact .ret ⟨by simpa using hw.1, (owed_drop hc a).trans hw.2⟩
  have go (w' : World G) (h : w'.runs = w.runs) (a' : Run G) (ha' : a'.Leads ↔ a.Leads) (g) :
      Rel κ m (fun r b' => Funded κ paid B ρ r.2 b') b (w'.settle μ c a' (k g))
        (w'.settle { μ with exact := exact } c a' (k g)) := by
    refine hf.settle (h ▸ hw.1) (h ▸ hc) _ _ (le_trans ?_ hw.2)
    rw [h, owed_split (paid := paid) _ c, ha]; gcongr
    by_cases hp : c ∈ paid ∧ a'.Leads
    · simp only [hp, and_self, if_true, Option.elim, left, ha'.1 hp.2, hk]
      exact le_iSup (fun r => cost κ (k r).run) g
    · exact (if_neg hp).trans_le zero_le
  split
  · exact (four_rel w _).bind fun y b' ⟨h1, h2⟩ => h1 ▸ go _ h2 _ (by exact .rfl) _
  · exact go _ rfl _ (by exact .rfl) _
theorem through : Through := by
  intro κ m G F α ρ s μ exact paid B 𝒜 i hf hg hB
  refine Rel.serve (Funded κ paid B ρ) (fun x w b hw => ?_) _ ⟨zero_le, by simp [owed]⟩
  cases x with
  | start j t => exact start_rel hf hB hw j t
  | reply c r held off => exact reply_rel hf hw c r held off
  | look => exact .ret hw
  | base x =>
    simp only [answer]; split
    · exact (Quiet.call (x := .base x) trivial b).map fun _ _ h => h ▸ hw
    · exact .ret hw
  | audit c =>
    refine .ret ?_
    rcases h : w.runs[c]?.filter (·.kept.isNone) with _ | a <;> simp only [h, Option.elim]
    · exact hw
    · exact ⟨by simpa using hw.1,
        (owed_drop (List.getElem?_eq_some_iff.1 (Option.filter_eq_some_iff.1 h).1).1 a).trans hw.2⟩
  | coin e d =>
    simp only [answer]; split
    · split
      · exact (four_rel w d).map fun y b' ⟨h1, h2⟩ => by unfold Funded; rw [h1, h2]; exact hw
      · exact .ret hw
    · exact .ret hw
  | pass c v =>
    simp only [answer]; split
    swap; · exact .ret hw
    rename_i a ha
    split
    swap; · exact .ret hw
    refine (hg w c a v ((List.getElem?_eq_some_iff.1 ha).1.trans_le hw.1) b).map fun r b' h => ?_
    dsimp only; split <;> exact h ▸ hw
end Moulin.Engine.End
