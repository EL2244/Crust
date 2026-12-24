import Freshet.Proof.Views.CoreRun
import Freshet.Proof.Views.Until
/-! # Two locks: the reduction's calls of the oracles

The reduction passes a call of `H` to the core, which passes it to `H`, and answers a call of `G` from its own table. So a
program of the game, run inside the reduction, is run by one host on the two tables (`hostP`), with the core's state
left as it was (`plumb`). That host follows random oracles on a merged table, with some points of `G` set aside, until a
call meets one of them (`plumb_follow`). -/
noncomputable section
namespace Freshet.Views
open Common ShortLived Classical Finset Function
open scoped ENNReal

variable {St : Setting}
/-- A table of `H`. -/
abbrev HTab := Tab (fun _ : Bytes => Out)

/-- A call of `G` answered from a table, as the reduction does. -/
def gRead (z : GIn St) (T : GTab St) : PMF (z.Ans × GTab St) := match T z with
  | some v => .pure (v, T)
  | none => (z.law).map fun v => (v, update T z (some v))
/-- **The host of the reduction's oracles**: `H` as a random oracle, `G` from the reduction's table. -/
def hostP : (z : Point St) → GTab St × HTab → PMF (z.Ans × (GTab St × HTab))
  | .h x, u => (ro (fun _ : Bytes => unif Out) x u.2).map fun r => (r.1, u.1, r.2)
  | .g z, u => (gRead z u.1).map fun r => (r.1, r.2, u.2)

theorem lawWith_tabHost_g (a : Rho × Mat) (z : GIn St) (T : GTab St) (cs : Core.State St.S) (TH : HTab) :
    lawWith (ro fun _ : Bytes => unif Out) (((tabHost St (.g z) T).serve (Core.step St.S a) cs)) TH =
      (gRead z T).map fun r => ((r, cs), TH) := by
  rcases h : T z with _ | v
  · simp only [tabHost, gRead, h, serve_seq, serve_map, serve_sample, serve_pure]
    simp only [lawWith_seq, lawWith_map, lawWith_sample, lawWith_pure, PMF.map_comp]
    simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
  · simp [tabHost, gRead, h, serve_pure, PMF.pure_map]

theorem lawWith_call_h (a : Rho × Mat) (x : Bytes) (TG : GTab St) (cs : Core.State St.S) (TH : HTab) :
    lawWith (ro fun _ : Bytes => unif Out)
      ((((ofPoint (.h x) : Prog (Call St) Call.Reply Out).serve (tabHost St) TG).serve (Core.step St.S a) cs)) TH =
      (ro (fun _ : Bytes => unif Out) x TH).map fun r => (((r.1, TG), cs), r.2) := by
  simp only [ofPoint, serve_call, tabHost, serve_map, Core.step, lawWith_map, lawWith_call, PMF.map_comp]; rfl

theorem lawWith_call_g (a : Rho × Mat) (z : GIn St) (TG : GTab St) (cs : Core.State St.S) (TH : HTab) :
    lawWith (ro fun _ : Bytes => unif Out)
      ((((ofPoint (.g z) : Prog (Call St) Call.Reply z.Ans).serve (tabHost St) TG).serve (Core.step St.S a) cs)) TH =
      (gRead z TG).map fun r => ((r, cs), TH) := by
  simp only [ofPoint, serve_call]; exact lawWith_tabHost_g a z TG cs TH

/-- **The reduction's calls of the oracles.** -/
theorem plumb (a : Rho × Mat) {β : Type} (p : O St β) (TG : GTab St) (cs : Core.State St.S) (TH : HTab) :
    lawWith (ro fun _ : Bytes => unif Out) (((p.via ofPoint).serve (tabHost St) TG).serve (Core.step St.S a) cs) TH =
      (lawWith hostP p (TG, TH)).map fun r => (((r.1, r.2.1), cs), r.2.2) := by
  induction p using Prog.induction_do generalizing TG TH with
  | hp b => simp [serve_pure, PMF.pure_map]
  | hs γ l k ih =>
    simp only [via_bind, via_sample, serve_seq, serve_sample, serve_map, lawWith_seq, lawWith_map, lawWith_sample,
      lawWith_sample_seq, PMF.map_bind]
    simp only [PMF.bind_map, Function.comp_def, ih]
  | hc z k ih =>
    cases z with
    | h x =>
      rw [via_bind, via_call, serve_seq, serve_seq, lawWith_seq, lawWith_call_h, lawWith_call_seq]
      simp only [hostP, PMF.bind_map, PMF.map_bind, Function.comp_def, ih]
    | g z =>
      rw [via_bind, via_call, serve_seq, serve_seq, lawWith_seq, lawWith_call_g, lawWith_call_seq]
      simp only [hostP, PMF.bind_map, PMF.map_bind, Function.comp_def, ih]

/-- The merged table of both oracles, from the reduction's two tables. -/
def merge (TG : GTab St) (TH : HTab) : PTab St := fun | .h x => TH x | .g z => TG z
/-- The reduction's two tables from a merged table, with the points of `G` in `prot` left out. -/
def splitOut (prot : Set (GIn St)) (T : PTab St) : GTab St × HTab :=
  (fun z => if z ∈ prot then none else T (.g z), fun x => T (.h x))
/-- Random oracles on the merged table, with a flag raised by a call of `G` at a point of `prot`. -/
def hostR (prot : Set (GIn St)) (z : Point St) (u : PTab St × Prop) : PMF (z.Ans × (PTab St × Prop)) :=
  (ro Point.law z u.1).map fun r => (r.1, r.2, u.2 ∨ ∃ w, z = .g w ∧ w ∈ prot)

theorem hostR_abs (prot : Set (GIn St)) (z : Point St) (u : PTab St × Prop) :
    (hostR prot z u).map (fun r => (r.1, r.2.1)) = ro Point.law z u.1 := by
  simp only [hostR, PMF.map_comp, Function.comp_def]; exact PMF.map_id _

/-- **Random oracles follow the reduction's tables until a call meets a point set aside.** -/
theorem plumb_follow (prot : Set (GIn St)) {β : Type} (p : O St β) (T : PTab St) (G : β × (GTab St × HTab) → ℝ≥0∞) :
    mean (lawWith (hostR prot) p (T, False)) (fun r => ind (¬ r.2.2) * G (r.1, splitOut prot r.2.1)) ≤
      mean (lawWith hostP p (splitOut prot T)) G := by
  refine Tools.mean_lawWith_follow (fun u : PTab St × Prop => splitOut prot u.1) (fun u => u.2)
    (fun z u hu F => ?_) (fun z u hu r hr => ?_) p (T, False) G
  · obtain ⟨T, fl⟩ := u
    simp only at hu
    cases z with
    | h x =>
      have e1 : splitOut prot T = ((splitOut prot T).1, (splitOut prot T).2) := rfl
      simp only [hostR, hostP, mean_map, hu, false_or]
      rcases hT : T (.h x) with _ | v
      · have hT' : (splitOut prot T).2 x = none := hT
        rw [ro_none _ hT, ro_none _ hT', mean_map, mean_map]
        refine le_of_eq (congrArg _ (funext fun v => ?_))
        have : ¬ ∃ w, Point.h (St := St) x = .g w ∧ w ∈ prot := fun ⟨w, e, _⟩ => by cases e
        simp only [this, not_false_eq_true, ind_pos, one_mul]
        congr 2
        refine Prod.ext (funext fun w => ?_) (funext fun y => ?_)
        · simp [splitOut]
        · by_cases e : y = x
          · subst e; simp [splitOut]
          · simp [splitOut, e]
      · have hT' : (splitOut prot T).2 x = some v := hT
        rw [ro_some _ hT, ro_some _ hT', mean_pure, mean_pure]
        have : ¬ ∃ w, Point.h (St := St) x = .g w ∧ w ∈ prot := fun ⟨w, e, _⟩ => by cases e
        simp only [this, not_false_eq_true, ind_pos, one_mul]; rfl
    | g w =>
      simp only [hostR, hostP, mean_map, hu, false_or]
      by_cases hw : w ∈ prot
      · have hx : ∃ w', (Point.g w : Point St) = .g w' ∧ w' ∈ prot := ⟨w, rfl, hw⟩
        refine (mean_le _ fun r _ => ?_).trans zero_le
        rw [ind_neg (fun h => h hx), zero_mul]
      · have hs : (splitOut prot T).1 w = T (.g w) := by simp [splitOut, hw]
        have hn : ¬ ∃ w', Point.g w = .g w' ∧ w' ∈ prot := fun ⟨w', e, h⟩ => by cases e; exact hw h
        simp only [hn, not_false_eq_true, ind_pos, one_mul, mean_map]
        rcases hT : T (.g w) with _ | v
        · have hT' : (splitOut prot T).1 w = none := hs.trans hT
          rw [ro_none _ hT]; simp only [gRead, hT', mean_map]
          refine le_of_eq (congrArg _ (funext fun v => ?_))
          congr 2
          refine Prod.ext (funext fun w' => ?_) (funext fun y => ?_)
          · by_cases e : w' = w
            · subst e; simp [splitOut, hw]
            · have : (Point.g w' : Point St) ≠ .g w := fun h => e (by cases h; rfl)
              simp [splitOut, e, this]
          · simp [splitOut]
        · have hT' : (splitOut prot T).1 w = some v := hs.trans hT
          rw [ro_some _ hT]; simp only [gRead, hT', mean_pure]; rfl
  · simp only [hostR, PMF.mem_support_map_iff] at hr
    obtain ⟨r', -, rfl⟩ := hr
    exact Or.inl hu
end Freshet.Views
