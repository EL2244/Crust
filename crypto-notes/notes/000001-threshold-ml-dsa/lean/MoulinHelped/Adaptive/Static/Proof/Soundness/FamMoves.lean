-- Counterpart under static corruption: `MoulinHelped.Proof.Soundness.FamMoves`.
import MoulinHelped.Adaptive.Static.Proof.Soundness.FamFacts
import MoulinHelped.Adaptive.Static.Proof.Soundness.Family
open MoulinMajority MoulinMajority.Check
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset
variable {G : Setup} {ρ : Task G → Plan} {U : Above G} {aim : Aim G} {I : SessionId G} {v : ℕ} {X : Type}
  [AddCommGroup X] {D : X → Table G}

theorem Stop.host_after (w : World G) (s : U.σ) (y : OnlineMove G) :
    Stop.host ρ U aim (.online y) (w, s) = (U.after y s).map fun p => (p.1, w, p.2) := by
  show ((U.after y s).map fun p => ((p.1, w), p.2)).map (fun r => (r.1.1, r.1.2, r.2)) = _
  rw [PMF.map_comp]
  rfl
theorem Stop.stepOk_after {N : ℕ} (w : World G) (s : U.σ) (y : OnlineMove G) (hw : Stop.InFamily ρ I v D w) :
    Stop.StepOk ρ aim I v D N w s (.online y) := by
  refine .inl ⟨fun δ => ?_, fun r hr a => ?_⟩
  · rw [Stop.host_after, Stop.host_after, PMF.map_comp]
    rfl
  · rw [Stop.host_after, PMF.mem_support_map_iff] at hr
    obtain ⟨p, -, rfl⟩ := hr
    exact hw.2.2.2 a
theorem Stop.host_look (w : World G) (s : U.σ) :
    Stop.host ρ U aim .look (w, s) = PMF.pure ((w.tags, w.runs.length), w, s) := by
  show (PMF.pure (((w.tags, w.runs.length), w), s)).map (fun r => (r.1.1, r.1.2, r.2)) = _
  rw [PMF.pure_map]
theorem Stop.stepOk_look {N : ℕ} (w : World G) (s : U.σ) (hw : Stop.InFamily ρ I v D w) :
    Stop.StepOk ρ aim I v D N w s .look := by
  refine .inl ⟨fun δ => ?_, fun r hr a => ?_⟩
  · rw [Stop.host_look, Stop.host_look, PMF.pure_map]
    rfl
  · rw [Stop.host_look, PMF.support_pure, Set.mem_singleton_iff] at hr
    subst hr
    exact hw.2.2.2 a

theorem Stop.stepOk_start {N : ℕ} (w : World G) (s : U.σ) (j : Party G) (t : Task G) (hw : Stop.InFamily ρ I v D w) :
    Stop.StepOk ρ aim I v D N w s (.start j t) := by
  refine .inl ⟨fun δ => ?_, fun r hr b hb => ?_⟩
  · rw [Stop.host_start_help, Stop.host_start_help, PMF.pure_map]
    simp only [World.Starts, show (w.bump I (D δ)).runs = w.runs from rfl]
    split_ifs <;> rfl
  · rw [Stop.host_start_help, PMF.support_pure, Set.mem_singleton_iff] at hr
    subst hr
    split_ifs at hb with hcond
    · obtain ⟨hn, hb', hr', hd, hC, y, hy, hp⟩ := hb
      rcases List.mem_append.1 hb' with hb'' | hb''
      · exact hw.2.2.2 b ⟨hn, hb'', hr', hd, hC, y, hy, hp⟩
      · simp only [List.mem_singleton] at hb''
        subst hb''
        simp [Transcript.sid] at hr'
    · exact hw.2.2.2 b hb
theorem Stop.host_stop (w : World G) (s : U.σ) (c : ℕ) (a : PrepRun G) (hc : w.runs[c]? = some a) :
    Stop.host ρ U aim (.abort c) (w, s) = PMF.pure ((if a.wait.isSome ∧ a.transcript.task.attempts ≠ 0 ∧ a.transcript.past ≠ [] ∧
      ∀ y ∈ a.log.head?, ¬ y.1.step matches .commit then Response.disclosed (w.own a).streams a.own.2 else .quiet),
      { w with runs := w.runs.set c { a with wait := none } }, s) := by
  simp only [Stop.host, step, answer, hc, StateT.run_pure]
  exact PMF.pure_map _ _
theorem Stop.host_stop_none (w : World G) (s : U.σ) (c : ℕ) (hc : w.runs[c]? = none) :
    Stop.host ρ U aim (.abort c) (w, s) = PMF.pure (.quiet, w, s) := by
  simp only [Stop.host, step, answer, hc, StateT.run_pure]
  exact PMF.pure_map _ _
theorem Stop.stepOk_stop (_keeps : Keeps) (_hG : G.Ok) (_hρ : Fitting ρ) {N : ℕ} (w : World G) (s : U.σ) (c : ℕ)
    (hw : Stop.InFamily ρ I v D w) : Stop.StepOk ρ aim I v D N w s (.abort c) := by
  rcases hc : w.runs[c]? with _ | a
  · refine .inl ⟨fun δ => ?_, fun r hr b => ?_⟩
    · rw [Stop.host_stop_none _ _ _ hc, Stop.host_stop_none (w.bump I (D δ)) _ _ hc, PMF.pure_map]
    · rw [Stop.host_stop_none _ _ _ hc, PMF.support_pure, Set.mem_singleton_iff] at hr
      subst hr
      exact hw.2.2.2 b
  by_cases hd : (a.wait.isSome ∧ a.transcript.task.attempts ≠ 0 ∧ a.transcript.past ≠ [] ∧ ∀ y ∈ a.log.head?, ¬ y.1.step matches .commit) ∧
      a.transcript.sid = some I
  · refine .inr (.inl fun δ r hr => ?_)
    rw [Stop.host_stop (w.bump I (D δ)) _ _ a hc, PMF.support_pure, Set.mem_singleton_iff] at hr
    subst hr
    refine .inl ⟨{ a with wait := none }, List.mem_of_getElem? (List.getElem?_set_self (List.getElem?_eq_some_iff.1 hc).1),
      hd.2, .inl ⟨rfl, fun hl => ?_⟩⟩
    obtain ⟨y, hy, hly⟩ := Stop.lock_head (hw.2.1 δ) (List.mem_of_getElem? hc) hl
    exact hd.1.2.2.2 y hy hly
  · have hown : ∀ δ, (if a.wait.isSome ∧ a.transcript.task.attempts ≠ 0 ∧ a.transcript.past ≠ [] ∧ ∀ y ∈ a.log.head?, ¬ y.1.step matches .commit
        then Response.disclosed ((w.bump I (D δ)).own a).streams a.own.2 else .quiet) =
        (if a.wait.isSome ∧ a.transcript.task.attempts ≠ 0 ∧ a.transcript.past ≠ [] ∧ ∀ y ∈ a.log.head?, ¬ y.1.step matches .commit
        then Response.disclosed (w.own a).streams a.own.2 else .quiet) := by
      intro δ
      by_cases h1 : a.wait.isSome ∧ a.transcript.task.attempts ≠ 0 ∧ a.transcript.past ≠ [] ∧ ∀ y ∈ a.log.head?, ¬ y.1.step matches .commit
      · rw [if_pos h1, if_pos h1, Stop.own_bump_ne w (D δ) fun h2 => hd ⟨h1, h2⟩]
      · rw [if_neg h1, if_neg h1]
    refine .inl ⟨fun δ => ?_, fun r hr b hb => ?_⟩
    · rw [Stop.host_stop _ _ _ a hc, Stop.host_stop (w.bump I (D δ)) _ _ a hc, PMF.pure_map, hown δ]
      rfl
    · rw [Stop.host_stop _ _ _ a hc, PMF.support_pure, Set.mem_singleton_iff] at hr
      subst hr
      obtain ⟨b', hb'⟩ := Stop.lister_unwait hc hb
      exact hw.2.2.2 b' hb'

def Stop.RepliesP : Prop := ∀ (G : Setup) (ρ : Task G → Plan) (U : Above G) (aim : Aim G) (I : SessionId G) (v : ℕ)
  (shift : Vals →ₗ[Twin] Table G), G.Ok → Fitting ρ → I.1.Ok → I.1.slots = 0 → v < 3 → Stop.ShiftOk I.1 false shift → I.1.receivers = ∅ →
  ∀ (w : World G) (s : U.σ) (c : ℕ) (r : Broadcast G) (p : Private G),
    Stop.InFamily ρ I v (fun δ : Kp => shift (Stop.spike (ρ I.1) v (δ, 0))) w →
    Stop.StepOk ρ aim I v (fun δ : Kp => shift (Stop.spike (ρ I.1) v (δ, 0))) (Stop.roots (ρ I.1) v) w s (.reply c r p)
def Stop.RepliesQ : Prop := ∀ (G : Setup) (ρ : Task G → Plan) (U : Above G) (aim : Aim G) (I : SessionId G)
  (shift : Vals →ₗ[Twin] Table G), G.Ok → Fitting ρ → I.1.Ok → I.1.slots = 0 → Stop.ShiftOk I.1 false shift → I.1.receivers = ∅ →
  ∀ (w : World G) (s : U.σ) (c : ℕ) (r : Broadcast G) (p : Private G),
    Stop.InFamily ρ I 3 (fun δ : Kq => shift (Stop.spike (ρ I.1) 3 (0, δ))) w →
    Stop.StepOk ρ aim I 3 (fun δ : Kq => shift (Stop.spike (ρ I.1) 3 (0, δ))) (Stop.roots (ρ I.1) 3) w s (.reply c r p)
theorem Stop.stepsP_of (keeps : Keeps) (replies : Stop.RepliesP) : Stop.StepsP := by
  intro G ρ U aim I v shift hG hρ hI hk0 hv hs hn w s x hw
  cases x with
  | start j t => exact Stop.stepOk_start w s j t hw
  | reply c r p => exact replies G ρ U aim I v shift hG hρ hI hk0 hv hs hn w s c r p hw
  | abort c => exact Stop.stepOk_stop keeps hG hρ w s c hw
  | look => exact Stop.stepOk_look w s hw
  | online y => exact Stop.stepOk_after w s y hw
theorem Stop.stepsQ_of (keeps : Keeps) (replies : Stop.RepliesQ) : Stop.StepsQ := by
  intro G ρ U aim I shift hG hρ hI hk0 hs hn w s x hw
  cases x with
  | start j t => exact Stop.stepOk_start w s j t hw
  | reply c r p => exact replies G ρ U aim I shift hG hρ hI hk0 hs hn w s c r p hw
  | abort c => exact Stop.stepOk_stop keeps hG hρ w s c hw
  | look => exact Stop.stepOk_look w s hw
  | online y => exact Stop.stepOk_after w s y hw
end MoulinHelped.Adaptive
