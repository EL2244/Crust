import RimeCapped.Proof.End.Stages
/-! # A written value and a value of H

A value that the simulator has written at an input may stand in the table of H instead. -/
noncomputable section
namespace RimeCapped.End
open Classical Finset Function Common Row
open scoped ENNReal
variable {ρ : Row} {S : Source ρ} {y : Bytes} {o : Out}

def blank (y : Bytes) (u : Joint S) : Joint S := { u with s := { u.s with written := update u.s.written y none } }
/-- The value o at the input y moves from the simulator to the table. -/
def unwrite (y : Bytes) (o : Out) (x : Joint S × Table) : Joint S × Table := (blank y x.1, update x.2 y (some o))
theorem hro_update {y' : Bytes} (h : y' ≠ y) (T : Table) :
    hro y' (update T y (some o)) = (hro y' T).map fun r => (r.1, update r.2 y (some o)) := by
  rcases e : T y' with _ | v
  · rw [hro_none e, hro_none (by rw [update_of_ne h, e]), PMF.map_comp]
    congr 1; funext v; simp only [comp_def, update_comm h]
  · rw [hro_some e, hro_some (by rw [update_of_ne h, e]), PMF.pure_map]
theorem Loaded.update {T : Table} (h : Loaded T) (y : Bytes) (o : Out) : Loaded (update T y (some o)) := fun z hz => by
  by_cases e : z = y
  · subst e; simp
  · rw [update_of_ne e]; exact h z hz
theorem read_unwrite {u : Joint S} (hw : u.s.written y = some o) (z : Bytes) (T : Table) :
    (lawWith hro (readP u.s z) T).map (fun r => (r.1, update r.2 y (some o))) =
      lawWith hro (readP (blank y u).s z) (update T y (some o)) := by
  by_cases e : z = y
  · subst e
    simp only [readP, blank, hw, update_self, Option.elim_some, Option.elim_none, lawWith_pure, lawWith_call, PMF.pure_map]
    exact (hro_some (update_self _ _ _)).symm
  · simp only [readP, blank, update_of_ne e]
    cases u.s.written z
    · simp only [Option.elim_none, lawWith_call, hro_update e]
    · simp only [Option.elim_some, lawWith_pure, PMF.pure_map]

variable (a : Rho × Mat) (img : Vec 6 Fq → Vec 6 Fq)
theorem finish_unwrite {u : Joint S} (hw : u.s.written y = some o) (f : Forgery) (T : Table) (φ : Bytes × Bytes × Prop → ℝ≥0∞) :
    mean (lawWith hro (finish a f (blank y u).s) (update T y (some o))) (fun r => φ r.1) =
      mean (lawWith hro (finish a f u.s) T) fun r => φ r.1 := by
  have e (s : Sim.State ρ) : finish a f s = (finish a f { s with written := fun _ => none }).via (readP s) := by
    unfold finish
    cases s.key
    · rfl
    · simp only [Option.elim_some, via_bind, via_pure, via_recompute', via_verify', readP, Option.elim_none, via_call]; rfl
  rw [e u.s, e (blank y u).s, lawWith_via, lawWith_via,
    ← lawWith_abs (fun T => update T y (some o)) (h := fun z T => lawWith hro (readP u.s z) T) (read_unwrite hw), mean_map]
  rfl

theorem step_unwrite (hp : ∀ c, ρ.passes c → Peak ρ.P c) {T : Table} (hT : Loaded T) {c : Core.Call ρ} {u : Joint S}
    (hw : u.s.written y = some o) (hy : y.length ≠ 48) (h : ∀ j aim, c = .reveal j aim → aimedAt a.2 j aim u.s ≠ some y) :
    step a img c (unwrite y o (u, T)) = (step a img c (u, T)).map fun r => (r.1, unwrite y o r.2) := by
  have at_ : (blank y u).s.attempts = u.s.attempts := rfl
  have b_ : (blank y u).b = u.b := rfl
  unfold unwrite
  cases c with
  | hash z =>
    rw [step_hash, step_hash]
    by_cases e : z = y
    · subst e
      simp only [blank, hw, update_self, Option.elim_some, Option.elim_none, PMF.pure_map, hro_some (update_self z (some o) T)]; rfl
    · rw [show (blank y u).s.written z = u.s.written z from update_of_ne e _ _]
      cases u.s.written z
      · simp only [Option.elim_none, hro_update e, PMF.map_comp]; rfl
      · simp only [Option.elim_some, PMF.pure_map]; rfl
  | deal rest =>
    rw [step_deal, step_deal, PMF.pure_map, show (blank y u).s.key = u.s.key from rfl]
    split_ifs <;> rfl
  | books => rw [step_books, step_books, PMF.pure_map]; rfl
  | slot => rw [step_slot, step_slot, PMF.pure_map]; rfl
  | close ℓ => rw [step_close, step_close, PMF.pure_map]; rfl
  | draw ℓ base =>
    have e : toss ρ base (update T y (some o)) = toss ρ base T := by
      have (v : Out) : ball (update T y (some o)) v = ball T v := by
        rw [ball, ball, update_of_ne fun e => hy (by rw [← e, length_take48])]
      simp only [toss, this]
    rw [step_draw a img _ _ hp (hT.update y o), step_draw a img _ T hp hT, b_, show (blank y u).s.key = u.s.key from rfl, e]
    cases u.s.key
    · simp only [Option.elim_none, PMF.pure_map]
    · simp only [Option.elim_some]
      split_ifs
      · simp only [PMF.map_bind, PMF.map_comp, comp_def]; rfl
      · simp only [PMF.pure_map]
  | refine i e =>
    rw [step_refine, step_refine, at_, b_]
    rcases u.s.attempts i with _ | ⟨_ | base, keys, k, z, g⟩
    · exact Eq.symm (by exact PMF.pure_map _ _)
    · exact Eq.symm (by exact PMF.pure_map _ _)
    · cases g with
      | drawn =>
        simp only [Option.elim_some]
        cases places a.2 (Row.low k + base) keys e
        · exact Eq.symm (by exact PMF.pure_map _ _)
        · simp only [Option.elim_some, PMF.map_comp, comp_def]; rfl
      | _ => exact Eq.symm (by exact PMF.pure_map _ _)
  | reveal i aim =>
    rw [step_reveal, step_reveal, at_, PMF.pure_map]
    rcases ev : u.s.attempts i with _ | ⟨base, keys, k, z, g⟩
    · rfl
    · cases g with
      | kept e I r =>
        simp only [Option.elim_some]
        rcases ea : aim.filter (·.mu.length = 64) with _ | aim' <;> erw [ea]
        · rfl
        · have hi : input a.2 e I k r aim' ≠ y := fun e => h i aim rfl (by simp only [aimedAt, ev, ea, ← e]; rfl)
          cases z
          · rfl
          · simp only [Option.elim_some, blank, Joint.aimed, Sim.State.stage, update_comm hi]; rfl
      | _ => rfl
  | flag i =>
    rw [step_flag, step_flag, at_, PMF.pure_map]
    rcases ev : u.s.attempts i with _ | ⟨base, keys, k, z, g⟩
    · rfl
    · cases g with
      | aimed I y => simp only [Option.elim_some]; split_ifs <;> rfl
      | _ => rfl
  | release i =>
    rw [step_release, step_release, at_, b_]
    rcases ev : u.s.attempts i with _ | ⟨base, keys, k, z, g⟩
    · exact Eq.symm (by exact PMF.pure_map _ _)
    · cases g with
      | flagged =>
        simp only [Option.elim_some, PMF.map_comp, comp_def]
        congr 1; funext r
        split_ifs <;> rfl
      | _ => exact Eq.symm (by exact PMF.pure_map _ _)
end RimeCapped.End
