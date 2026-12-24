import MoulinHelped.Witness.Controls.RunShowBlindMove
import MoulinHelped.Witness.Controls.RunShowBlindSettle
open Moulin
noncomputable section
namespace MoulinHelped.Ablation.Game
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal

theorem after_keeps (T : Table G3) (δ : Party G3 → ℕ → Pair) (x : OnlineMove G3) (s : (U1 G3).σ) :
    ∀ y ∈ ((redrawnMode T δ).online x s).support, y.2 = s := by
  cases x with
  | ora z => exact pick_keeps _ s
  | look => exact pure_keeps _ s
  | next _ _ _ => exact pure_keeps _ s
  | sign _ _ _ => exact pure_keeps _ s
  | fastSign _ _ _ _ => exact pure_keeps _ s
  | fastNext _ _ _ => exact pure_keeps _ s
  | peek _ _ => exact pure_keeps _ s

theorem answer_pre_simple (mem : Member) (lock : Bool) (T : Table G3) (δ : Party G3 → ℕ → Pair) (w : World G3)
    (hW : PreW w) (x : Move G3) (hx : ∀ j t, x ≠ .start j t) (hx' : ∀ c r q, x ≠ .reply c r q)
    (F : (x.Reply × World G3) × (U1 G3).σ → ℝ≥0∞) (hF : ContOk F) :
    avg ((answerC mem lock Task.plan (redrawnMode T δ) x w) s1) F ≤ (Fintype.card Fp : ℝ≥0∞)⁻¹ := by
  cases x with
  | start j t => exact absurd rfl (hx j t)
  | reply c r q => exact absurd rfl (hx' c r q)
  | look =>
    erw [avg_pmf_pure]
    exact hF.none_ok _ _ hW
  | online y =>
    simp only [answerC]
    rw [← bind_pure_comp]
    refine bind_le _ _ s1 F _ (after_keeps T δ y s1) fun z _ => ?_
    erw [avg_pmf_pure]
    exact hF.none_ok _ _ hW
  | abort c =>
    simp only [answerC]
    rcases ha : w.runs[c]? with _ | a
    · erw [avg_pmf_pure]
      exact hF.none_ok _ _ hW
    · dsimp only
      erw [avg_pmf_pure]
      exact hF.none_ok _ _ (preW_set hW ha { a with wait := none } rfl w.tags)
theorem answer_pre_start (mem : Member) (lock : Bool) (T : Table G3) (δ : Party G3 → ℕ → Pair) (w : World G3)
    (hW : PreW w) (j : Party G3) (t : Task G3) (F : (Response G3 × World G3) × (U1 G3).σ → ℝ≥0∞) (hF : ContOk F) :
    avg ((answerC mem lock Task.plan (redrawnMode T δ) (.start j t) w) s1) F ≤ (Fintype.card Fp : ℝ≥0∞)⁻¹ := by
  simp only [answerC]
  refine bind_le _ _ s1 F _ (pure_keeps _ s1) fun z _ => ?_
  split_ifs with h
  · obtain ⟨ht, -, hn, -, -⟩ := h
    refine settle_pre T δ _ _ _ _ F hF (fun b tg hb => ?_) ht (fun I hI => by simp [Transcript.sid] at hI)
    show PreW { w with runs := (w.runs ++ [_]).set w.runs.length b, tags := tg }
    rw [List.set_append_right _ _ (le_refl _), Nat.sub_self]
    exact preW_start hW t ht hn b hb tg
  · erw [avg_pmf_pure]
    exact hF.none_ok _ _ hW
theorem answer_pre_reply (mem : Member) (lock : Bool) (T : Table G3) (δ : Party G3 → ℕ → Pair) (w : World G3)
    (hW : PreW w) (c : ℕ) (r : Broadcast G3) (q : Private G3) (F : (Response G3 × World G3) × (U1 G3).σ → ℝ≥0∞)
    (hF : ContOk F) :
    avg ((answerC mem lock Task.plan (redrawnMode T δ) (.reply c r q) w) s1) F ≤ (Fintype.card Fp : ℝ≥0∞)⁻¹ := by
  simp only [answerC]
  rcases ha : w.runs[c]? with _ | a
  · erw [avg_pmf_pure]; exact hF.none_ok _ _ hW
  · dsimp only
    have hpreset := preW_set hW ha { a with wait := none } rfl w.tags
    obtain ⟨hc, hca⟩ := List.getElem?_eq_some_iff.1 ha
    have hta : a.transcript.task.Ok := hW.2.2.2 a (hca ▸ List.getElem_mem hc)
    rcases hk : a.take w.tags (fun j => a.transcript.past.length = 2 ∧ w.KeysDiffer a j) r q with _ | y
    · erw [avg_pmf_pure]; exact hF.none_ok _ _ hW
    · dsimp only
      by_cases hq : a.transcript.past.length = 0 ∧ ¬(r.nonces a.party = Sum.inl c ∧ ∀ (j : Party G3) (i : ℕ),
          r.nonces j = Sum.inl i → i < w.runs.length)
      · simp only [if_pos hq]
        erw [avg_pmf_pure]; exact hF.none_ok _ _ hpreset
      · simp only [if_neg hq]
        rcases y with z | k
        · erw [avg_pmf_pure]; exact hF.none_ok _ _ hpreset
        · dsimp only
          generalize hd : (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G3).sid = R
          rcases R with _ | I
          · exfalso; simp [Transcript.sid] at hd
          · dsimp only
            have hd' : (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G3).sid = some I := hd
            have hsettle (tabs : List (SessionId G3 × Table G3))
                (htabs : tabs = w.tables ∨ ∃ T', tabs = (I, T') :: w.tables ∧ (w.tables.lookup I).isSome = false)
                (hIW : I ∈ tabs.map (·.1)) (b' : PrepRun G3) (hb' : b'.transcript = ⟨a.transcript.task, r :: a.transcript.past⟩) :
                avg ((({ w with tables := tabs } : World G3).settle (redrawnMode T δ) c b' k) s1) F ≤
                  (Fintype.card Fp : ℝ≥0∞)⁻¹ :=
              settle_pre T δ { w with tables := tabs } c b' k F hF
                (fun b tg hb => preW_reply hW ha r hd' tabs htabs b (hb.trans hb') tg) (by rw [hb']; exact hta)
                (fun I' hI' => by rw [hb', hd'] at hI'; cases hI'; exact hIW)
            by_cases hl : (List.lookup I w.tables).isSome = true
            · rw [if_pos hl]
              refine bind_le _ _ s1 F _ (pure_keeps _ s1) fun z hz => ?_
              have hz1 : z.1 = w := by
                erw [PMF.mem_support_pure_iff] at hz; rw [hz]
              rw [hz1]
              have hIw : I ∈ w.tables.map (·.1) := by
                obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hl
                obtain ⟨q', hq', hq1⟩ := lookup_mem _ _ _ hv
                exact List.mem_map.2 ⟨q', hq', hq1⟩
              split_ifs <;> first
                | exact bind_le _ _ s1 F _ (dith_keeps T δ _ _ _) (fun v _ => hsettle w.tables (Or.inl rfl) hIw _ rfl)
                | exact bind_le _ _ s1 F _ (pure_keeps _ s1) (fun v _ => hsettle w.tables (Or.inl rfl) hIw _ rfl)
                | exact hsettle w.tables (Or.inl rfl) hIw _ rfl
            · rw [if_neg hl]
              refine bind_le _ _ s1 F _ (map_keeps _ _ _ (table_keeps T δ _ _)) fun z hz => ?_
              obtain ⟨y, -, rfl⟩ := map_supp _ _ _ z hz
              dsimp only
              have hl' : (w.tables.lookup I).isSome = false := Bool.eq_false_iff.mpr hl
              have hIW : I ∈ ((I, y.1) :: w.tables).map (·.1) := by simp
              split_ifs <;> first
                | exact bind_le _ _ s1 F _ (dith_keeps T δ _ _ _) (fun v _ => hsettle _ (Or.inr ⟨y.1, rfl, hl'⟩) hIW _ rfl)
                | exact bind_le _ _ s1 F _ (pure_keeps _ s1) (fun v _ => hsettle _ (Or.inr ⟨y.1, rfl, hl'⟩) hIW _ rfl)
                | exact hsettle _ (Or.inr ⟨y.1, rfl, hl'⟩) hIW _ rfl
end MoulinHelped.Ablation.Game
