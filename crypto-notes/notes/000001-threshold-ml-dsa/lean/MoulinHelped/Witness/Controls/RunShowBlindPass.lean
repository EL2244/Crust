import MoulinHelped.Proof.Redraw.AfterRid
import MoulinHelped.Witness.Controls.RunShowBlindKept
import MoulinHelped.Witness.Controls.RunShowBlindPre
open Shared.Gauss Moulin
noncomputable section
namespace MoulinHelped.Ablation.Game
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal

structure ContOk {α : Type} (F : (α × World G3) × (U1 G3).σ → ℝ≥0∞) : Prop where
  none_ok : ∀ z W, PreW W → F ((z, W), s1) ≤ (Fintype.card Fp : ℝ≥0∞)⁻¹
  lost : ∀ z W o, F ((z, W), ((o, true) : (U1 G3).σ)) = 0
  kept : ∀ z (W : World G3) (I : SessionId G3), ∃ Q : Fp → ℝ≥0∞, ∑ g, Q g ≤ 1 ∧
    ∀ u v, F ((z, { W with committed := W.committed ++ [(I, u)] }), ((some v, false) : (U1 G3).σ)) = Q v

theorem tables_le {W : World G3} (hW : PreW W) : W.tables.length ≤ G3.maxRuns := by
  obtain ⟨-, ⟨hnd, hwit⟩, hn, -⟩ := hW
  have hsub : (W.tables.map (·.1)).toFinset ⊆ (W.runs.filterMap (·.transcript.sid)).toFinset := by
    intro I hI
    rw [List.mem_toFinset, List.mem_map] at hI
    obtain ⟨q, hq, rfl⟩ := hI
    obtain ⟨a, ha, -, hr⟩ := hwit q hq
    exact List.mem_toFinset.2 (List.mem_filterMap.2 ⟨a, ha, hr⟩)
  calc W.tables.length = (W.tables.map (·.1)).length := (List.length_map _).symm
    _ = (W.tables.map (·.1)).toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ (W.runs.filterMap (·.transcript.sid)).toFinset.card := Finset.card_le_card hsub
    _ ≤ (W.runs.filterMap (·.transcript.sid)).length := List.toFinset_card_le _
    _ ≤ W.runs.length := List.length_filterMap_le _ _
    _ ≤ G3.maxRuns := hn

theorem index_lt {W : World G3} (hW : PreW W) {d : Transcript G3} {I : SessionId G3} (hd : d.sid = some I)
    (hI : I ∈ W.tables.map (·.1)) : ∃ n ∈ W.index d, n < G3.maxRuns := by
  have hI' : I ∈ W.tables.reverse.map (·.1) := by rw [List.map_reverse]; exact List.mem_reverse.2 hI
  have hex : ∃ n, (W.tables.reverse.map (·.1)).idxOf? I = some n := by
    apply Option.isSome_iff_exists.1
    unfold List.idxOf?
    rw [List.findIdx?_isSome]
    exact List.any_eq_true.2 ⟨I, hI', by simp⟩
  obtain ⟨n, hn⟩ := hex
  have hidx : W.index d = some n := by simp only [World.index, hd, Option.bind_some, hn]
  exact ⟨n, hidx, lt_of_lt_of_le (Later.index_lt hidx) (tables_le hW)⟩

theorem old_univ {t : Task G3} (ht : t.Ok) : t.parties = univ := by
  have h3 : 3 ≤ #t.parties := by
    have he := ht.2.2.1
    cases t with
    | keygen ρ => exact he
    | batch S k K => exact he.1
    | reshare S k ρ => exact he
  have hc : #t.parties ≤ Fintype.card (Party G3) := Finset.card_le_univ t.parties
  apply Finset.eq_univ_of_card
  have e2 : Fintype.card (Party G3) = 3 := Fintype.card_fin 3
  omega
theorem side_univ {t : Task G3} (ht : t.Ok) (hn : t.receivers = ∅) (i : Party G3) : t.padSet i = univ := by
  have hi : i ∉ t.receivers := by rw [hn]; exact Finset.notMem_empty _
  rw [Task.side_old hi, ← old_univ ht]
  cases t with
  | keygen ρ => rfl
  | reshare S k ρ => rfl
  | batch S key K =>
    obtain ⟨K, k, w, T⟩ := K
    cases k with
    | zero => rfl
    | succ k =>
      exfalso
      have hS : #S ≤ 3 := (Finset.card_le_univ S).trans (le_of_eq (Fintype.card_fin 3))
      have hb := ht.2.2.2
      simp only at hb
      have hf : (Task.batch S key ⟨K, k + 1, w, T⟩ : Task G3).f = 1 := rfl
      rcases hb.2.2.2 with h | h
      · exact absurd h.1 (Nat.succ_ne_zero k)
      · rw [hf] at h; omega

theorem U1_enter_hand (e : Entry G3) (he : e.transcript.task.receivers ≠ ∅) (s : (U1 G3).σ) :
    (U1 G3).enter e s = PMF.pure (α := Response G3 × (U1 G3).σ) (.quiet, s) := by
  simp [U1, he]
  rfl

theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α] (l : List (α × β)) (x : α) (v : β) (h : l.lookup x = some v) :
    ∃ q ∈ l, q.1 = x := by
  induction l with
  | nil => simp at h
  | cons p l ih =>
    rcases p with ⟨k, w⟩
    by_cases hk : (x == k) = true
    · exact ⟨(k, w), List.mem_cons_self .., (eq_of_beq hk).symm⟩
    · rw [Bool.not_eq_true] at hk
      simp only [List.lookup, hk] at h
      obtain ⟨q, hq, hq1⟩ := ih h
      exact ⟨q, List.mem_cons_of_mem _ hq, hq1⟩

theorem preW_hand {W : World G3} (hW : PreW W) (I : SessionId G3) (hI : I.1.receivers ≠ ∅) (u : Party G3 → OutputShares) :
    PreW { W with committed := W.committed ++ [(I, u)] } := by
  obtain ⟨h1, h2, h3, h4⟩ := hW
  refine ⟨fun q hq => ?_, h2, h3, h4⟩
  rcases List.mem_append.1 hq with hq | hq
  · exact h1 q hq
  · rw [List.mem_singleton] at hq; subst hq; exact hI

theorem pass_hand (T : Table G3) (δ : Party G3 → ℕ → Pair) (W : World G3) (a : PrepRun G3) (κ : PrepResult G3) (I : SessionId G3)
    (F : (Response G3 × World G3) × (U1 G3).σ → ℝ≥0∞) (hF : ContOk F) (hW : PreW W)
    (hn : a.transcript.task.receivers ≠ ∅) (hI1 : I.1 = a.transcript.task) (hr : a.transcript.sid = some I) (hp : W.committed.lookup I = none)
    (hi : ∃ n ∈ W.index a.transcript, n < G3.maxRuns) :
    avg ((World.commit W (redrawnMode T δ) a κ) s1) F ≤ (Fintype.card Fp : ℝ≥0∞)⁻¹ := by
  simp only [World.commit, hr, Option.elim, hp, Option.isSome_none, Bool.false_eq_true, if_false, redrawnMode, fixedMode,
    fixDith, Mode.fixT, mode']
  split_ifs with hS
  · simp only [Functor.map, StateT.map, bind, StateT.bind, pure, PMF.pure_bind]
    erw [PMF.pure_bind, avg_pmf_pure]
    exact le_trans (le_of_eq (hF.lost _ _ _)) bot_le
  · simp only [Functor.map, StateT.map, bind, StateT.bind, Above.pick, pure, PMF.map_bind]
    simp only [Tool.Hyb.avg_bind', avg_pmf_pure]
    refine (Tool.Hyb.avg_mono _ fun aim => ?_).trans (Tool.Hyb.avg_const _ _).le
    refine (Tool.Hyb.avg_mono _ fun π => ?_).trans (Tool.Hyb.avg_const _ _).le
    simp only [U1, PMF.pure_map, avg_pmf_pure, s1, Transcript.after_t, Task.after_new, hn, and_false, if_false]
    exact hF.none_ok _ _ (preW_hand hW I (hI1 ▸ hn) _)

theorem pass_pre (T : Table G3) (δ : Party G3 → ℕ → Pair) (W : World G3) (a : PrepRun G3) (κ : PrepResult G3)
    (F : (Response G3 × World G3) × (U1 G3).σ → ℝ≥0∞) (hF : ContOk F) (hW : PreW W) (hta : a.transcript.task.Ok)
    (hI : ∀ I, a.transcript.sid = some I → I ∈ W.tables.map (·.1)) :
    avg ((World.commit W (redrawnMode T δ) a κ) s1) F ≤ (Fintype.card Fp : ℝ≥0∞)⁻¹ := by
  rcases hr : a.transcript.sid with _ | I
  · rw [pass_none (h := hr)]
    erw [avg_pmf_pure]
    exact hF.none_ok _ _ hW
  · have hI1 : I.1 = a.transcript.task := by
      simp only [Transcript.sid, Option.map_eq_some_iff] at hr
      obtain ⟨r, -, rfl⟩ := hr; rfl
    by_cases hl : (W.committed.lookup I).isSome = true
    · have hnew : a.transcript.task.receivers ≠ ∅ := by
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hl
        obtain ⟨q, hq, hq1⟩ := lookup_mem W.committed I v hv
        rw [← hI1, ← hq1]; exact hW.1 q hq
      rw [pass_eq (h := hr)]
      unfold World.firstAt
      rw [if_pos hl, pure_bind]
      have hen : (redrawnMode T δ).enter (W.entryAt I a κ) s1 = PMF.pure (α := Response G3 × (U1 G3).σ) (.quiet, s1) :=
        U1_enter_hand _ (by simpa [World.entryAt, Transcript.after_t, Task.after_new] using hnew) s1
      show avg (((redrawnMode T δ).enter (W.entryAt I a κ) s1).bind fun y => PMF.pure ((y.1, W), y.2)) F ≤ _
      rw [hen, PMF.pure_bind]
      erw [avg_pmf_pure]
      exact hF.none_ok _ _ hW
    · have hp : W.committed.lookup I = none := Option.not_isSome_iff_eq_none.1 hl
      have hi := index_lt hW hr (hI I hr)
      by_cases hn : a.transcript.task.receivers = ∅
      · obtain ⟨Q, hQ, hQF⟩ := hF.kept .quiet W I
        exact pass_kept T δ W a κ I F Q hQ hQF (fun z o => hF.lost z.1 z.2 o) hn (side_univ hta hn a.party) hr hp hi
      · exact pass_hand T δ W a κ I F hF hW hn hI1 hr hp hi
end MoulinHelped.Ablation.Game
