import LateApproval.Proof.Two.Plan
import LateApproval.Proof.Track
import MoulinTables.Proof.Two.Detach
import MoulinTables.Proof.Two.Flat
import MoulinTables.Proof.Two.Late
import MoulinCores.Proof.Join.Figures

/-! # Two rounds: the caller's log of released messages lies in the record of the signer -/
noncomputable section
namespace LateApproval.Two
open Common Common.KeyOnly Function Classical
open MoulinTables (Counts GoodKey Drawn kept late keyed guarded)
open MoulinTables.Two
open MoulinCores (smoothFactor)

variable {p : Profile} {N : Counts}
/-- The log after a call of the vault. -/
def noteAsk : (x : Ask p) → x.Shown → Log → Log
  | .attempt a _, _, L => { L with may := update L.may a (L.may a || false) }
  | .complete l, r, L => Log.note (F := p.form) (fun _ => false) (.complete l) r L
  | .answer a c, r, L => Log.note (F := p.form) (p := p.toProfile) (fun _ => false) (.verdict a a c r.1.1) (r.1.2, []) L
  | _, _, L => L
/-- A win on a message with no pass. -/
def judged (D : Caller p) : Prog (Ask p) Ask.Shown Prop := (fun r => r.1.1 ∧ r.1.2.1 ∉ r.2.released) <$> logged noteAsk D {}
theorem judged_via (D : Caller p) : (judged D).via Ask.prog = unreleased (D.via Ask.prog) := by
  simp only [judged, unreleased, logged, via_map, via_serve, serve_via, via_call]
  congr 2
  funext x L
  cases x <;> rfl

theorem tied_step {s : Seen₂ p} {L : Log} (h : L.Tied s) {x : Ask p} (ok : Rules s N.tries x) (r : x.Shown) (o : Drawn) :
    (noteAsk x r L).Tied (noteBoth s x r.1 o) := by
  cases x
  case complete l => exact h.note (Q := N.tries) (x := .complete l) (fun _ => false) r.1 r.2 o ok
  case answer a c =>
    exact Log.Tied.note (Q := N.tries) (s := s.note (.mask a a c) r.1.1) (x := .verdict a a c r.1.1) (fun _ => false) r.1.2 [] [] ⟨update_self .., ok.2.2⟩ h
  all_goals exact h
/-- A run that is not lost has kept the rules. -/
theorem vault_mem {ball A} {key : Key} {x : Ask p} {s : Seen₂ p × Vault p} {r t}
    (hr : r ∈ (vaultWith N ball A (plainAnswer key) x (some s)).support) (ht : r.2 = some t) :
    Rules s.1 N.tries x ∧ ∃ o, t.1 = noteBoth s.1 x r.1.1 o := by
  simp only [vaultWith, guarded] at hr
  split_ifs at hr with al
  swap; · rw [(PMF.mem_support_pure_iff ..).1 hr] at ht; cases ht
  refine ⟨al.1, ?_⟩
  rcases complete_or x with ⟨l, rfl⟩ | hx
  · rw [vaultAnswer] at hr
    split_ifs at hr
    · rw [(PMF.mem_support_pure_iff ..).1 hr] at ht; cases ht
    · obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      cases ht; exact ⟨w.2, rfl⟩
  · have va : vaultAnswer ball A (plainAnswer key) x s = (fun r => ((r.1, []), some r.2)) <$> plainAnswer key x s := by
      cases x with
      | complete l => exact absurd rfl (hx l)
      | _ => rfl
    rw [va] at hr
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hw
    cases ht; exact ⟨[], rfl⟩
theorem strict_le (ok : p.Ok) (ball) {key : Key} (good : GoodKey key) (D : Caller p) :
    Run.odds (R := Ask.Shown) ⟨_, detached (ruled p N) N.caps ball key, (some ({}, {}), 0),
      fun r => r.1.1 ∧ (ruled p N).valid r.2.1 ∧ ¬ excused r.2.1 r.1.2.1 r.1.2.2⟩ D ≤
    (kept (vaultWith N ball key.1.2 (plainAnswer key)) ({}, {})).odds (judged D) := by
  have e := MoulinTables.Detach.abs_inv Prod.fst Room (detach_step (N := N) ok ball good) D (s := (some ({}, {}), 0)) fun _ _ => Nat.zero_le _
  have l := logged_le noteAsk (h := vaultWith N ball key.1.2 (plainAnswer key)) (fun L s => ∀ t ∈ s, L.Tied t.1) (fun x L s i r hr t ht => by
      rcases s with _ | s
      · rw [(PMF.mem_support_pure_iff ..).1 hr] at ht; cases ht
      · obtain ⟨a, o, b⟩ := vault_mem hr ht
        exact b ▸ tied_step (i s rfl) a r.1 o)
    (E := fun r => r.1.1 ∧ (ruled p N).valid r.2 ∧ ¬ excused r.2 r.1.2.1 r.1.2.2) (E' := fun r => (r.1.1.1 ∧ r.1.1.2.1 ∉ r.1.2.released) ∧ r.2 ≠ none)
    (fun a L s i ⟨w, ⟨t, ht, _⟩, z⟩ => ⟨⟨w, fun m => z ⟨t, ht, (i t ht).1 _ m⟩⟩, Option.ne_none_iff_exists'.2 ⟨t, ht⟩⟩)
    D (l := {}) (s := some ({}, {})) (by rintro _ ⟨⟩; exact tied_start)
  rw [← e, PMF.toOuterMeasure_map_apply] at l
  simp only [Run.odds, judged, lawWith_map, PMF.toOuterMeasure_map_apply]
  exact ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (measure_le_one ..)) l

theorem stepTrack : StepTrack := by
  intro p N ball key D ok real
  refine ⟨fun good => ?_, fun bad => ?_⟩
  · have e1 := strict_le (N := N) ok ball good D
    have e2 := stepFlat p N ball key ok good (judged D)
    have e3 := stepLate p N ball key good (judged D)
    have e4 : (kept (through (late N ball key.pub (keyed p.form key.2))) {}).odds (judged D) =
        (kept (late N ball key.pub (keyed p.form key.2)) {}).odds (unreleased (D.via Ask.prog)) := by
      simp only [Run.odds, ← judged_via, lawWith_via]; rfl
    exact e1.trans (e2.trans (mul_le_mul_of_nonneg_left (e3.trans e4.le) (pow_nonneg (zero_le_one.trans MoulinCores.Join.one_le_smoothFactor) _)))
  · have e := (stepDetach p N ball key ok).2 bad (Prod.fst <$> D)
    refine le_antisymm (le_trans ?_ e.le) ENNReal.toReal_nonneg
    simp only [real, Run.odds, ← mean_ind, mean_lawWith_map]
    exact ENNReal.toReal_mono (mean_ind_ne_top _ _) (mean_ind_mono _ fun r _ w => ⟨w.1, w.2.1⟩)

end LateApproval.Two
