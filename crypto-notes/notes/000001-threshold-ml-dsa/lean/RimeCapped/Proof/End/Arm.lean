import RimeCapped.Proof.End.Stages
/-! # The coin and the arm of one attempt

On the late box, a step that does not aim, flag or release the attempt j does not read its coin or what it is armed with. -/
noncomputable section
namespace RimeCapped.End
open Classical Finset Function Common Row
open scoped ENNReal
variable {ρ : Row} {S : Source ρ} (j : ℕ) (x : Option (Out × Challenge)) (arm : Option (Challenge × Vec 6 Fq))

def recoin (i : ℕ) (v : Sim.Attempt ρ) : Sim.Attempt ρ := { v with coin := if i = j then x else v.coin }
def rearm (b : Box.State S) : Box.State S :=
  { b with entries := fun i => (b.entries i).map fun e => { e with arm := if i = j then arm else e.arm } }
/-- The state in which the attempt j has the coin x and is armed with arm. -/
def arms (u : Joint S) : Joint S := ⟨{ u.s with attempts := fun i => (u.s.attempts i).map (recoin j x i) }, u.owner, rearm j arm u.b⟩
theorem map_update {α : Type} (f : ℕ → Option α) (g : ℕ → α → α) (j : ℕ) (w : α) :
    (fun i => (update f j (some w) i).map (g i)) = update (fun i => (f i).map (g i)) j (some (g j w)) := by
  funext i; by_cases h : i = j
  · subst h; simp
  · simp [update_of_ne h]
theorem arms_arms (x' arm') (u : Joint S) : arms j x arm (arms j x' arm' u) = arms j x arm u := by
  simp only [arms, rearm, Option.map_map]
  congr 2 <;> funext i <;> congr 1 <;> funext v <;> by_cases h : i = j <;> simp [recoin, h]
theorem arms_stage (u : Joint S) (i v g b) :
    arms j x arm (u.stage i v g b) = (arms j x arm u).stage i (recoin j x i v) g (rearm j arm b) := by
  simp only [arms, Joint.stage, Sim.State.stage, map_update]; rfl
theorem arms_flagged (u : Joint S) (i v y) : arms j x arm (u.flagged i v y) = (arms j x arm u).flagged i (recoin j x i v) y := by
  simp only [arms, Joint.flagged, Sim.State.stage, map_update]; rfl
theorem arms_aimed (u : Joint S) {i} (h : i ≠ j) (v I mu y) :
    arms j x arm (u.aimed i v I mu y) = (arms j x arm u).aimed i (recoin j x i v) I mu y := by
  simp only [arms, Joint.aimed, Sim.State.stage, map_update, recoin, if_neg h]; rfl
theorem arms_drawn (u : Joint S) (h : u.b.books.att ≠ j) (ℓ base keys k x' arm') :
    arms j x arm (u.drawn ℓ base keys k x' arm') = (arms j x arm u).drawn ℓ base keys k x' arm' := by
  simp only [arms, rearm, Joint.drawn, map_update, recoin, if_neg h]
theorem arms_drawn_self (u : Joint S) (ℓ base keys k x' arm') :
    arms u.b.books.att x arm (u.drawn ℓ base keys k x' arm') = u.drawn ℓ base keys k x arm := by
  simp only [arms, rearm, Joint.drawn]
  congr 2 <;> funext i <;> by_cases h : i = u.b.books.att
  · subst h; simp [recoin]
  · simp only [update_of_ne h]; cases u.s.attempts i <;> simp [recoin, h]
  · subst h; simp
  · simp only [update_of_ne h]; cases u.b.entries i <;> simp [h]

variable (a : Rho × Mat) (img : Vec 6 Fq → Vec 6 Fq)
theorem refine_rearm (i I) (b : Box.State S) : Box.answer false S a.2 (.refine i I) (rearm j arm b) =
    (Box.answer false S a.2 (.refine i I) b).map fun r => (r.1, rearm j arm r.2) := ext_mean fun φ => by
  rcases h : b.entries i with _ | ⟨ℓ, m, k, z, _ | r⟩
  · simp only [Box.answer, rearm, h, Option.map_none, mean_map, mean_pure']
  · simp only [Box.answer, rearm, h, Option.map_some, mean_map, mean_map', filter_false, Option.elim_none, map_update]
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

/-- The call reads neither the coin of the attempt j nor the coin x. -/
structure Blind (A : Mat) (c : Core.Call ρ) (u : Joint S) : Prop where
  drawn : j < u.b.books.att
  aim : ∀ aim, c = .reveal j aim → aimedAt A j aim u.s = none
  flag : c = .flag j → ∀ v ∈ u.s.attempts j, ∀ I y, v.stage = .aimed I y → (¬ ∃ z ∈ v.coin, ρ.admits I z.2) ∧ ¬ ∃ z ∈ x, ρ.admits I z.2
  release : c = .release j → ∀ v ∈ u.s.attempts j, v.stage ≠ .flagged

variable {j x}
theorem step_arms (hp : ∀ c, ρ.passes c → Peak ρ.P c) {T : Table} (hT : Loaded T) {c : Core.Call ρ} {u : Joint S}
    (h : Blind j x a.2 c u) :
    step a img c (arms j x arm u, T) = (step a img c (u, T)).map fun r => (r.1, arms j x arm r.2.1, r.2.2) := by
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
        simp only [Option.map_some, Option.elim_some, recoin]
        cases places a.2 (Row.low k + base) keys e
        · simp only [Option.elim_none, PMF.pure_map, arms_stage]; rfl
        · simp only [Option.elim_some, show (arms j x arm u).b = rearm j arm u.b from rfl, refine_rearm, PMF.map_comp, comp_def,
            arms_stage]; rfl
      | _ => exact Eq.symm (by exact PMF.pure_map _ _)
  | reveal i aim =>
    rw [step_reveal, step_reveal, at_, PMF.pure_map]
    rcases ev : u.s.attempts i with _ | ⟨base, keys, k, z, g⟩
    · rfl
    · cases g with
      | drawn => simp only [Option.map_some, Option.elim_some, arms_stage]; rfl
      | dropped => simp only [Option.map_some, Option.elim_some, arms_stage]; rfl
      | kept e I r =>
        simp only [Option.map_some, Option.elim_some, recoin]
        rcases ea : aim.filter (·.mu.length = 64) with _ | aim' <;> erw [ea]
        · simp only [Option.elim_none, arms_stage]; rfl
        · have hi : i ≠ j := by
            rintro rfl
            have := h.aim aim rfl
            simp only [aimedAt, ev, ea] at this; cases this
          simp only [Option.elim_some, arms_aimed j x arm u hi]; rfl
      | _ => rfl
  | flag i =>
    rw [step_flag, step_flag, at_, PMF.pure_map]
    rcases ev : u.s.attempts i with _ | ⟨base, keys, k, z, g⟩
    · rfl
    · cases g with
      | aimed I y =>
        simp only [Option.map_some, Option.elim_some, recoin]
        by_cases hi : i = j
        · subst hi
          have := h.flag rfl _ ev I y rfl
          simp only [if_true, if_neg this.1, if_neg this.2, arms_stage, recoin]; rfl
        · simp only [if_neg hi]
          split_ifs
          · simp only [arms_flagged, recoin, if_neg hi]
          · simp only [arms_stage, recoin, if_neg hi]; rfl
      | _ => rfl
  | release i =>
    rw [step_release, step_release, at_]
    rcases ev : u.s.attempts i with _ | ⟨base, keys, k, z, g⟩
    · exact Eq.symm (by exact PMF.pure_map _ _)
    · cases g with
      | flagged =>
        have hi : i ≠ j := by rintro rfl; exact h.release rfl _ ev rfl
        simp only [Option.map_some, Option.elim_some, recoin, show (arms j x arm u).b = rearm j arm u.b from rfl,
          release_rearm j arm a hi, PMF.map_comp, comp_def]
        congr 1; funext r
        split_ifs
        · simp only [arms_stage, recoin, if_neg hi]
        · rfl
      | _ => exact Eq.symm (by exact PMF.pure_map _ _)
end RimeCapped.End
