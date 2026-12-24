import RimeCapped.Levers.Proof.End.Moves
import RimeCapped.Proof.End.Arm
/-! # The coin and the arm of one attempt

On the late box, a step that does not aim, flag or release the attempt j does not read what it is armed with, and its coin may be set to 0. -/
noncomputable section
namespace RimeCapped.Levers.End
open Classical Finset Function Common Levers.Row
open RimeCapped.End (Table hro Loaded ball map_update)
open scoped ENNReal
variable {ρ : Row} {S : Source ρ} (j : ℕ) (x : Option (Out × Challenge)) (arm : Option (Challenge × Vec 6 Fq))

/-- The stage of the attempt i, with the coin 0 if i = j. -/
def hush (i : ℕ) : Sim.Stage ρ → Sim.Stage ρ | .aimed I y c b => .aimed I y c (if i = j then false else b) | g => g
def recoin (i : ℕ) (v : Sim.Attempt ρ) : Sim.Attempt ρ := { v with arm := if i = j then x else v.arm, stage := hush j i v.stage }
def rearm (b : Box.State S) : Box.State S :=
  { b with entries := fun i => (b.entries i).map fun e => { e with arm := if i = j then arm else e.arm } }
/-- The state in which the attempt j holds x, has the coin 0 and is armed with arm. -/
def arms (u : Joint S) : Joint S := ⟨{ u.s with attempts := fun i => (u.s.attempts i).map (recoin j x i) }, u.owner, rearm j arm u.b⟩
theorem hush_ne {i} (h : i ≠ j) (g : Sim.Stage ρ) : hush j i g = g := by cases g <;> simp [hush, h]
theorem hush_hush (i) (g : Sim.Stage ρ) : hush j i (hush j i g) = hush j i g := by cases g <;> simp [hush]
theorem recoin_ne {i} (h : i ≠ j) (v : Sim.Attempt ρ) : recoin j x i v = v := by simp only [recoin, if_neg h, hush_ne j h]
theorem arms_arms (x' arm') (u : Joint S) : arms j x arm (arms j x' arm' u) = arms j x arm u := by
  simp only [arms, rearm, Option.map_map]
  congr 2 <;> funext i <;> congr 1 <;> funext v <;> by_cases h : i = j <;> simp [recoin, h, hush_hush]
theorem arms_stage (u : Joint S) (i v g b) :
    arms j x arm (u.stage i v g b) = (arms j x arm u).stage i (recoin j x i v) (hush j i g) (rearm j arm b) := by
  simp only [arms, Joint.stage, Sim.State.stage, map_update]; rfl
theorem arms_lose (u : Joint S) (i v) : arms j x arm (u.lose i v) = (arms j x arm u).lose i (recoin j x i v) := by
  simp only [arms, Joint.lose, Sim.State.stage, map_update]; rfl
theorem arms_flagged (u : Joint S) (i v y) : arms j x arm (u.flagged i v y) = (arms j x arm u).flagged i (recoin j x i v) y := by
  simp only [arms, Joint.flagged, Sim.State.stage, map_update]; rfl
theorem arms_aimed (u : Joint S) (i v g p mu y) :
    arms j x arm (u.aimed i v g p mu y) = (arms j x arm u).aimed i (recoin j x i v) (hush j i g) p mu y := by
  simp only [arms, Joint.aimed, Sim.State.stage, map_update]; rfl
theorem arms_drawn (u : Joint S) (h : u.b.books.att ≠ j) (ℓ base keys k x' arm') :
    arms j x arm (u.drawn ℓ base keys k x' arm') = (arms j x arm u).drawn ℓ base keys k x' arm' := by
  simp only [arms, rearm, Joint.drawn, map_update, recoin_ne j x h, if_neg h]
theorem arms_drawn_self (u : Joint S) (ℓ base keys k x' arm') :
    arms u.b.books.att x arm (u.drawn ℓ base keys k x' arm') = u.drawn ℓ base keys k x arm := by
  simp only [arms, rearm, Joint.drawn]
  congr 2 <;> funext i <;> by_cases h : i = u.b.books.att
  · subst h; simp [recoin, hush]
  · simp only [update_of_ne h]; cases u.s.attempts i <;> simp [recoin_ne _ _ h]
  · subst h; simp
  · simp only [update_of_ne h]; cases u.b.entries i <;> simp [h]
theorem aimedAt_arms (u : Joint S) (i aim) : aimedAt i aim (arms j x arm u).s = aimedAt i aim u.s := by
  simp only [aimedAt, arms]
  rcases u.s.attempts i with _ | ⟨base, keys, k, x, g⟩
  · rfl
  · cases g <;> rfl
theorem Sound.arms {u : Joint S} {T : Table} (h : Sound (u, T)) : Sound (arms j x arm u, T) := ⟨h.loaded, h.table, h.written⟩
theorem Aims.arms {u : Joint S} {i aim v o I r y} (h : Aims u.s i aim v o I r y) : Aims (arms j x arm u).s i aim (recoin j x i v) o I r y :=
  ⟨congrArg (Option.map (recoin j x i)) h.found, by rw [recoin, h.kept]; rfl, h.named, h.new⟩

variable (a : Rho × Mat) (img : Vec 6 Fq → Vec 6 Fq)
theorem refine_rearm (i I) (b : Box.State S) : Box.answer false S a.2 (.refine i I) (rearm j arm b) =
    (Box.answer false S a.2 (.refine i I) b).map fun r => (r.1, rearm j arm r.2) := ext_mean fun φ => by
  rcases h : b.entries i with _ | ⟨ℓ, m, k, z, _ | r⟩
  · simp only [Box.answer, rearm, h, Option.map_none, mean_map, mean_pure']
  · simp only [Box.answer, rearm, h, Option.map_some, mean_map, mean_map', RimeCapped.End.filter_false, Option.elim_none, map_update]
  · simp only [Box.answer, rearm, h, Option.map_some, mean_map, mean_pure']
theorem release_rearm {i} (hi : i ≠ j) (b : Box.State S) : Box.answer false S a.2 (.release i) (rearm j arm b) =
    (Box.answer false S a.2 (.release i) b).map fun r => (r.1, rearm j arm r.2) := ext_mean fun φ => by
  have e : (rearm j arm b).entries i = b.entries i := by simp only [rearm, if_neg hi]; cases b.entries i <;> rfl
  simp only [Box.answer, e, mean_map]
  split
  · simp only [show (rearm j arm b).books = b.books from rfl]
    split
    · simp only [mean_map']; rfl
    · simp only [mean_pure']
  · simp only [mean_pure']

/-- The call reads neither what the attempt j holds nor its coin. -/
structure Blind (c : Core.Call ρ) (u : Joint S) : Prop where
  drawn : j < u.b.books.att
  aim : ∀ aim, c = .reveal j aim → aimedAt j aim u.s = none
  flag : c = .flag j → ∀ v ∈ u.s.attempts j, ∀ I y c', v.stage = .aimed I y c' true → ¬ ρ.admits I c'
  release : c = .release j → ∀ v ∈ u.s.attempts j, v.stage ≠ .flagged

variable {j}
theorem step_arms (hp : Tidy ρ) {T : Table} {c : Core.Call ρ} {u : Joint S} (hs : Sound (u, T)) (h : Blind j c u) :
    step a img c (arms j x arm u, T) = (step a img c (u, T)).map fun r => (r.1, arms j x arm r.2.1, r.2.2) := by
  have hT := hs.loaded
  have at_ : ∀ i, (arms j x arm u).s.attempts i = (u.s.attempts i).map (recoin j x i) := fun _ => rfl
  cases c with
  | hash y =>
    rw [step_hash, step_hash, show (arms j x arm u).s.written y = u.s.written y from rfl]
    cases u.s.written y
    · simp only [Option.elim_none, PMF.map_comp]; rfl
    · simp only [Option.elim_some, PMF.pure_map]; rfl
  | deal rest =>
    rw [step_deal, step_deal, PMF.pure_map, show (arms j x arm u).s.key = u.s.key from rfl]
    split_ifs <;> rfl
  | books => rw [step_books, step_books, PMF.pure_map]; rfl
  | slot =>
    rw [step_slot, step_slot, PMF.pure_map, show (arms j x arm u).b.books = u.b.books from rfl]
    split_ifs <;> rfl
  | close ℓ =>
    rw [step_close, step_close, PMF.pure_map, show (arms j x arm u).b.books = u.b.books from rfl]
    split_ifs <;> rfl
  | draw ℓ base =>
    rw [step_draw a img _ T hp hT, step_draw a img _ T hp hT, show (arms j x arm u).b.books = u.b.books from rfl,
      show (arms j x arm u).s.key = u.s.key from rfl]
    cases u.s.key
    · simp only [Option.elim_none, PMF.pure_map]
    · simp only [Option.elim_some]
      split_ifs
      · simp only [PMF.map_bind, PMF.map_comp, comp_def, arms_drawn j x arm u h.drawn.ne']
      · simp only [PMF.pure_map]
  | refine i e =>
    rw [step_refine, step_refine, at_]
    rcases u.s.attempts i with _ | ⟨_ | base, keys, k, z, g⟩
    · exact Eq.symm (by exact PMF.pure_map _ _)
    · exact Eq.symm (by exact PMF.pure_map _ _)
    · cases g with
      | drawn =>
        simp only [Option.map_some, Option.elim_some, recoin, hush]
        cases offer base.offsets (Row.low k + base.low) keys e
        · simp only [Option.elim_none, PMF.pure_map, arms_stage]; rfl
        · simp only [Option.elim_some, show (arms j x arm u).b = rearm j arm u.b from rfl, refine_rearm, PMF.map_comp, comp_def,
            arms_stage]
          congr 1; funext r; cases r.1 <;> rfl
      | _ => exact Eq.symm (by exact PMF.pure_map _ _)
  | reveal i aim =>
    rcases e : aimedAt i aim u.s with _ | y
    · rw [step_calm a img u T e, step_calm a img _ T ((aimedAt_arms ..).trans e), PMF.map_comp]
      congr 1; funext n
      simp only [calm, at_, comp_def]
      rcases u.s.attempts i with _ | ⟨base, keys, k, z, g⟩
      · rfl
      cases g with
      | drawn => simp only [Option.map_some, Option.elim_some, arms_stage]; rfl
      | dropped => simp only [Option.map_some, Option.elim_some, arms_stage]; rfl
      | kept o I r =>
        simp only [Option.map_some, Option.elim_some, recoin, hush]
        split_ifs
        all_goals simp only [arms_stage, arms_lose, recoin, hush, *, if_true, if_false]; try rfl
      | _ => rfl
    · obtain ⟨v, o, I, r, z, A, rfl⟩ := aims_of e
      have hi : i ≠ j := by rintro rfl; cases (h.aim aim rfl).symm.trans e
      rw [step_aim a img hp hs A, step_aim a img hp (hs.arms j x arm) (A.arms j x arm)]
      simp only [PMF.map_bind, PMF.map_comp, comp_def, recoin_ne j x hi]
      congr 1; funext n; congr 1; funext os; congr 1; funext m
      simp only [aimOut, arms_aimed, recoin_ne j x hi, hush_ne j hi]
  | flag i =>
    rw [step_flag, step_flag, at_, PMF.pure_map]
    rcases ev : u.s.attempts i with _ | ⟨base, keys, k, z, g⟩
    · rfl
    · cases g with
      | aimed I y c b =>
        simp only [Option.map_some, Option.elim_some, recoin, hush]
        by_cases hi : i = j
        · subst hi
          have : ¬ (b = true ∧ ρ.admits I c) := fun ⟨e, e'⟩ => h.flag rfl _ ev I y c (by rw [e]) e'
          simp only [if_true, if_neg this, Bool.false_eq_true, false_and, if_false, arms_stage, recoin, hush]; rfl
        · simp only [if_neg hi]
          split_ifs
          · simp only [arms_flagged, recoin_ne j x hi]
          · simp only [arms_stage, recoin_ne j x hi]; rfl
      | _ => rfl
  | release i =>
    rw [step_release, step_release, at_]
    rcases ev : u.s.attempts i with _ | ⟨base, keys, k, z, g⟩
    · exact Eq.symm (by exact PMF.pure_map _ _)
    · cases g with
      | flagged =>
        have hi : i ≠ j := by rintro rfl; exact h.release rfl _ ev rfl
        simp only [Option.map_some, Option.elim_some, recoin_ne j x hi, show (arms j x arm u).b = rearm j arm u.b from rfl,
          release_rearm j arm a hi, PMF.map_comp, comp_def]
        congr 1; funext r
        split_ifs
        · simp only [arms_stage, recoin_ne j x hi]; rfl
        · rfl
      | _ => exact Eq.symm (by exact PMF.pure_map _ _)
end RimeCapped.Levers.End
