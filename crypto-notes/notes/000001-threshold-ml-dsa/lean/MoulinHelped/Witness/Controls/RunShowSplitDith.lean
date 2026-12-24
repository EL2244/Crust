import MoulinHelped.Witness.Controls.RunShowSplitTable
open Common.Hop
noncomputable section
namespace MoulinHelped.Ablation.Game
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinMajority.Check.Early (Mix)
open scoped ENNReal
variable {G : Setup} {U : Above G}

def DrewSeat (j : Party G) (w : World G) : Prop :=
  ∃ b ∈ w.runs, b.party = j ∧ 2 ≤ b.transcript.past.length ∧ b.party ∈ b.transcript.task.rounders ∧ b.transcript.task.attempts ≠ 0
def fixDith (μ : Mode G (Laws U)) (j : Party G) (v : ℕ → Pair) : Mode G (Laws U) :=
  { μ with dither := fun w a => if a.party = j ∧ ¬ DrewSeat j w then pure v else μ.dither w a }

def RunsGrow (w w' : World G) : Prop :=
  ∀ b ∈ w.runs, ∃ b' ∈ w'.runs, b'.party = b.party ∧ b'.transcript.task = b.transcript.task ∧ b.transcript.past.length ≤ b'.transcript.past.length

theorem runsGrow_refl (w : World G) : RunsGrow w w := fun b hb => ⟨b, hb, rfl, rfl, le_rfl⟩
theorem runsGrow_trans {w w' w'' : World G} (h : RunsGrow w w') (h' : RunsGrow w' w'') : RunsGrow w w'' := by
  intro b hb
  obtain ⟨b', hb', e1, e2, e3⟩ := h b hb
  obtain ⟨b'', hb'', f1, f2, f3⟩ := h' b' hb'
  exact ⟨b'', hb'', f1.trans e1, f2.trans e2, e3.trans f3⟩
theorem runsGrow_of_runs {w w' : World G} (h : w'.runs = w.runs) : RunsGrow w w' := fun b hb => ⟨b, h ▸ hb, rfl, rfl, le_rfl⟩
theorem runsGrow_set {w w' : World G} {c : ℕ} {a b : PrepRun G} (h : w'.runs = w.runs.set c b) (ha : w.runs[c]? = some a)
    (hs : b.party = a.party) (ht : b.transcript.task = a.transcript.task) (hl : a.transcript.past.length ≤ b.transcript.past.length) : RunsGrow w w' := by
  intro b₀ hb₀
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb₀
  obtain ⟨hc, hac⟩ := List.getElem?_eq_some_iff.1 ha
  by_cases hic : c = i
  · subst hic
    refine ⟨b, ?_, by rw [hs, hac], by rw [ht, hac], by rw [hac]; exact hl⟩
    rw [h]
    have h' : c < (w.runs.set c b).length := by rw [List.length_set]; exact hc
    have := List.getElem_mem h'
    rwa [List.getElem_set_self] at this
  · refine ⟨w.runs[i], ?_, rfl, rfl, le_rfl⟩
    rw [h]
    have h' : i < (w.runs.set c b).length := by rw [List.length_set]; exact hi
    have := List.getElem_mem h'
    rwa [List.getElem_set_ne hic] at this
theorem drewSeat_grows {j : Party G} {w w' : World G} (h : RunsGrow w w') (d : DrewSeat j w) : DrewSeat j w' := by
  obtain ⟨b, hb, e1, e2, e3, e4⟩ := d
  obtain ⟨b', hb', f1, f2, f3⟩ := h b hb
  exact ⟨b', hb', f1.trans e1, e2.trans f3, by rw [f1, f2]; exact e3, by rw [f2]; exact e4⟩

theorem pass_runs (μ : Mode G (Laws U)) (w : World G) (a : PrepRun G) (κ : PrepResult G) (s : U.σ) :
    ∀ y ∈ (w.commit μ a κ s).support, y.1.2.runs = w.runs := by
  intro y hy
  cases h : a.transcript.sid with
  | none => rw [pass_none (μ := μ) (w := w) h, early_run_pure] at hy; rw [mem_pure hy]
  | some I =>
    rw [pass_eq (μ := μ) (w := w) h, early_run_bind] at hy
    obtain ⟨z, hz, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
    rw [early_run_map] at hy
    obtain ⟨u, -, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
    rw [mem_pure hy]
    unfold World.firstAt at hz
    split_ifs at hz
    · rw [early_run_pure] at hz; rw [mem_pure hz]
    · rw [early_run_map] at hz
      obtain ⟨v, -, hz⟩ := (PMF.mem_support_bind_iff _ _ _).1 hz
      rw [mem_pure hz]

theorem settle_grows (μ : Mode G (Laws U)) (w₀ : World G) (c : ℕ) (b : PrepRun G) (p : PreCommit G (PrepResult G)) (s : U.σ)
    (a : PrepRun G) (ha : w₀.runs[c]? = some a) (hs : b.party = a.party) (ht : b.transcript.task = a.transcript.task)
    (hl : a.transcript.past.length ≤ b.transcript.past.length) : ∀ y ∈ (w₀.settle μ c b p s).support, RunsGrow w₀ y.1.2 := by
  intro y hy
  cases p with
  | send m k => rw [settle_fly, early_run_pure] at hy; rw [mem_pure hy]; exact runsGrow_set rfl ha hs ht hl
  | fail => rw [settle_fail, early_run_pure] at hy; rw [mem_pure hy]; exact runsGrow_set rfl ha hs ht hl
  | done κ => rw [settle_done] at hy; exact runsGrow_set (pass_runs μ _ _ κ s y hy) ha hs ht hl
  | ask x k => exact x.elim

theorem settle_mark (μ : Mode G (Laws U)) (w₀ : World G) (c : ℕ) (b : PrepRun G) (p : PreCommit G (PrepResult G)) (s : U.σ)
    (hc : c < w₀.runs.length) : ∀ y ∈ (w₀.settle μ c b p s).support, ∃ b' ∈ y.1.2.runs, b'.party = b.party ∧ b'.transcript = b.transcript := by
  intro y hy
  have hmem (b' : PrepRun G) : b' ∈ w₀.runs.set c b' := by
    have h' : c < (w₀.runs.set c b').length := by rw [List.length_set]; exact hc
    have := List.getElem_mem h'
    rwa [List.getElem_set_self] at this
  cases p with
  | send m k => rw [settle_fly, early_run_pure] at hy; rw [mem_pure hy]; exact ⟨_, hmem _, rfl, rfl⟩
  | fail => rw [settle_fail, early_run_pure] at hy; rw [mem_pure hy]; exact ⟨_, hmem _, rfl, rfl⟩
  | done κ => rw [settle_done] at hy; rw [pass_runs μ _ _ κ s y hy]; exact ⟨_, hmem _, rfl, rfl⟩
  | ask x k => exact x.elim

theorem drawn_runs (μ : Mode G (Laws U)) (w : World G) (d : Transcript G) (s : U.σ) :
    ∀ y ∈ (w.drawn μ d s).support, y.1.runs = w.runs := by
  intro y hy
  unfold World.drawn at hy
  rcases hI : d.sid with _ | I
  · simp only [hI, early_run_pure] at hy; rw [mem_pure hy]
  · simp only [hI] at hy
    split_ifs at hy
    · rw [early_run_pure] at hy; rw [mem_pure hy]
    · rw [early_run_map] at hy
      obtain ⟨u, -, hu⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
      rw [mem_pure hu]

theorem answerC_grows (mem : Member) (lock : Bool) (ρ : Task G → Plan) (μ : Mode G (Laws U)) (x : Move G)
    (w : World G) (s : U.σ) : ∀ y ∈ (answerC mem lock ρ μ x w s).support, RunsGrow w y.1.2 := by
  intro y hy
  cases x with
  | reply c r p =>
    rw [answerC_reply] at hy
    rcases hh : w.hears c r p with _ | (z | f)
    · rw [answer_reply_none ρ μ w hh, early_run_pure] at hy; rw [mem_pure hy]; exact runsGrow_refl _
    · obtain ⟨a, ha⟩ := hears_run hh
      rw [answer_reply_word ρ μ w ha hh, early_run_pure] at hy; rw [mem_pure hy]
      exact runsGrow_set rfl ha rfl rfl le_rfl
    · obtain ⟨a, ha⟩ := hears_run hh
      have e : answer ρ μ (.reply c r p) w = w.drawn μ ⟨a.transcript.task, r :: a.transcript.past⟩ >>= replyRest μ c a r p f :=
        answer_reply ρ μ w ha hh
      rw [e, early_run_bind] at hy
      obtain ⟨w₁, hw₁, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
      have hr₁ : w₁.1.runs = w.runs := drawn_runs μ w _ s w₁ hw₁
      rw [replyRest, early_run_bind] at hy
      obtain ⟨v, -, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
      have ha₁ : w₁.1.runs[c]? = some a := by rw [hr₁]; exact ha
      exact runsGrow_trans (runsGrow_of_runs hr₁)
        (settle_grows μ w₁.1 c (heard a r p v.1) f v.2 a ha₁ rfl rfl (by simp [heard]) y hy)
  | start j t =>
    simp only [answerC, early_run_bind] at hy
    obtain ⟨bb, -, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
    split_ifs at hy
    · refine runsGrow_trans ?_ (settle_grows μ _ _ _ _ _ _ ?_ rfl rfl le_rfl y hy)
      · intro b hb; exact ⟨b, List.mem_append_left _ hb, rfl, rfl, le_rfl⟩
      · simp
    · rw [early_run_pure] at hy; rw [mem_pure hy]; exact runsGrow_refl _
  | abort c =>
    simp only [answerC] at hy
    rcases h : w.runs[c]? with _ | a <;> simp only [h, early_run_pure] at hy <;> rw [mem_pure hy]
    · exact runsGrow_refl _
    · exact runsGrow_set rfl h rfl rfl le_rfl
  | look => simp only [answerC, early_run_pure] at hy; rw [mem_pure hy]; exact runsGrow_refl _
  | online x =>
    simp only [answerC, early_run_map] at hy
    obtain ⟨u, -, hu⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
    rw [mem_pure hu]; exact runsGrow_refl _

theorem mixC_dith (mem : Member) (lock : Bool) (ρ : Task G → Plan) (μ : Mode G (Laws U)) (j : Party G) (D : PMF (ℕ → Pair))
    (hμ : ∀ w a, a.party = j → μ.dither w a = U.pick D) (x : Move G) (w : World G) (s : U.σ) :
    Mix D (fun y : (x.Reply × World G) × U.σ => ¬ DrewSeat j w ∧ DrewSeat j y.1.2)
      (answerC mem lock ρ μ x w s) fun v => answerC mem lock ρ (fixDith μ j v) x w s := by
  cases x with
  | reply c r p =>
    simp only [answerC_reply]
    rcases hh : w.hears c r p with _ | (z | f)
    · have e (μ : Mode G (Laws U)) := answer_reply_none ρ μ w hh
      simp only [e]; exact .same _
    · obtain ⟨a, ha⟩ := hears_run hh
      have e (μ : Mode G (Laws U)) := answer_reply_word ρ μ w ha hh
      simp only [e]; exact .same _
    · obtain ⟨a, ha⟩ := hears_run hh
      have e (μ : Mode G (Laws U)) : answer ρ μ (.reply c r p) w =
          w.drawn μ ⟨a.transcript.task, r :: a.transcript.past⟩ >>= replyRest μ c a r p f := answer_reply ρ μ w ha hh
      simp only [e]
      have hdr (v : ℕ → Pair) : w.drawn (fixDith μ j v) ⟨a.transcript.task, r :: a.transcript.past⟩ = w.drawn μ ⟨a.transcript.task, r :: a.transcript.past⟩ := rfl
      simp only [hdr, early_run_bind]
      refine Mix.bind _ fun w₁ hw₁ => ?_
      have hr₁ : w₁.1.runs = w.runs := drawn_runs μ w _ s w₁ hw₁
      have hD : DrewSeat j w₁.1 ↔ DrewSeat j w := by unfold DrewSeat; rw [hr₁]
      have hc : c < w₁.1.runs.length := by rw [hr₁]; exact (List.getElem?_eq_some_iff.1 ha).1
      by_cases hd : Draws a ∧ a.party = j ∧ ¬ DrewSeat j w₁.1
      · obtain ⟨hd1, hd2, hd3⟩ := hd
        have hμ' : μ.dither w₁.1 (took a r) = U.pick D := hμ w₁.1 (took a r) hd2
        have hf (v : ℕ → Pair) : replyRest (fixDith μ j v) c a r p f w₁.1 w₁.2 = w₁.1.settle μ c (heard a r p v) f w₁.2 := by
          unfold replyRest
          simp only [if_pos hd1, fixDith]
          rw [if_pos (show (took a r).party = j ∧ ¬ DrewSeat j w₁.1 from ⟨hd2, hd3⟩), pure_bind]
          rfl
        have hg : replyRest μ c a r p f w₁.1 w₁.2 = D.bind fun v => w₁.1.settle μ c (heard a r p v) f w₁.2 := by
          unfold replyRest
          simp only [if_pos hd1]
          rw [hμ', pick_bind]
        simp only [hf, hg]
        refine Mix.all fun v y hy => ⟨fun h => hd3 (hD.2 h), ?_⟩
        obtain ⟨b', hb', e1, e2⟩ := settle_mark μ w₁.1 c (heard a r p v) f w₁.2 hc y hy
        refine ⟨b', hb', e1.trans hd2, ?_, ?_, ?_⟩
        · rw [e2]; show 2 ≤ (r :: a.transcript.past).length; rw [List.length_cons, hd1.1]
        · rw [e1, e2]; exact hd1.2.1
        · rw [e2]; exact hd1.2.2
      · have hf (v : ℕ → Pair) : replyRest (fixDith μ j v) c a r p f w₁.1 w₁.2 = replyRest μ c a r p f w₁.1 w₁.2 := by
          unfold replyRest
          by_cases hda : Draws a
          · simp only [if_pos hda, fixDith]
            rw [if_neg (show ¬ ((took a r).party = j ∧ ¬ DrewSeat j w₁.1) from fun h => hd ⟨hda, h⟩)]
            rfl
          · simp only [if_neg hda]
            rfl
        simp only [hf]
        exact .same _
  | _ => exact .same _

theorem dith_split' (mem : Member) (lock : Bool) (ρ : Task G → Plan) (μ : Mode G (Laws U)) (j : Party G) (D : PMF (ℕ → Pair))
    (hμ : ∀ w a, a.party = j → μ.dither w a = U.pick D) {α : Type} (fin : α → World G × U.σ → ℝ≥0∞)
    (A : Prog (Move G) Move.Reply α) (z : World G × U.σ) :
    Hop.val (stepC mem lock ρ μ) fin A z = avg D fun v => Hop.val (stepC mem lock ρ (fixDith μ j v)) fin A z := by
  have mixS (x : Move G) (z : World G × U.σ) : Mix D
      (fun r : x.Reply × World G × U.σ => ¬ DrewSeat j z.1 ∧ DrewSeat j r.2.1)
      (stepC mem lock ρ μ x z) fun v => stepC mem lock ρ (fixDith μ j v) x z :=
    (mixC_dith mem lock ρ μ j D hμ x z.1 z.2).map _ fun _ h => h
  refine MoulinMajority.Check.val_mix D fin (fun _ => True) (fun z => DrewSeat j z.1)
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial) ?_ ?_ ?_ ?_ A z trivial
  · intro x z _ m r hr
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact drewSeat_grows (answerC_grows mem lock ρ μ x z.1 z.2 y hy) m
  · intro v x z _ m
    exact (mixS x z).eq (fun r h => h.1 m) v
  · intro x z _ _
    exact (mixS x z).1
  · intro x z _ _ v v' r nr
    exact (mixS x z).2 v v' r fun h => nr h.2
end MoulinHelped.Ablation.Game
