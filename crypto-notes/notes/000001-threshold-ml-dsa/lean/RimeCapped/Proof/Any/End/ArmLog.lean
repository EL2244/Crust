import RimeCapped.Proof.Any.End.Terms
/-! # Any T of N: the records under another toss of one team -/
noncomputable section
namespace RimeCapped.Any.End
open Classical Finset Function Common Row
open RimeCapped.End (Table hro)
open scoped ENNReal
variable {G : Sharing} {m : Name G} {t : Team G} (τ : Sim.Toss G) {l : Log G}

/-- The team t' with the toss τ if P holds. -/
def tossed (P : Prop) (t' : Team G) : Team G := { t' with val := if P then τ else t'.val }
theorem tossed_neg {P : Prop} (h : ¬ P) (t' : Team G) : tossed τ P t' = t' := by simp only [tossed, if_neg h]
variable (hm : l.teams m = some t)
include hm
theorem teams_retoss (k : Name G) : (retoss m t τ l).teams k = (l.teams k).map (tossed τ (k = m)) := by
  by_cases e : k = m
  · subst e; simp only [retoss, update_self, hm, Option.map_some, tossed, if_true]
  · simp only [retoss, update_of_ne e]
    cases l.teams k
    · rfl
    · rw [Option.map_some, tossed_neg τ e]
theorem bind_retoss (o : Option (Name G)) : o.bind (retoss m t τ l).teams = (o.bind l.teams).map (tossed τ (o = some m)) := by
  cases o
  · rfl
  · simp only [Option.bind_some, teams_retoss τ hm, Option.some.injEq]
theorem choose_retoss (A : Mat) (v : Attempt G) (how) : (retoss m t τ l).choose A v how = l.choose A v how := by
  cases how
  · simp only [Core.Record.choose, bind_retoss τ hm, Option.map_map, comp_def, tossed]
  · rfl
theorem member_retoss (n : Name G) (g) : (retoss m t τ l).member n g =
    (l.member n g).map fun x => (x.1, tossed τ (x.1.team = some m) x.2.1, x.2.2) := by
  simp only [Core.Record.member, Option.bind_eq_bind, bind_retoss τ hm, show (retoss m t τ l).attempts = l.attempts from rfl]
  cases (l.attempts n).filter (·.stage = g) with
  | none => rfl
  | some v =>
    simp only [Option.bind_some]
    cases v.team.bind l.teams with
    | none => rfl
    | some t' =>
      simp only [Option.map_some, Option.bind_some, show (tossed τ (v.team = some m) t').aim = t'.aim from rfl]
      cases t'.aim
      · rfl
      · cases v.kept <;> rfl
theorem aims_retoss (n : Name G) (v : Attempt G) (aim) : (retoss m t τ l).aims n v aim =
    (l.aims n v aim).map fun x => (x.1, tossed τ (x.1 = m) x.2.1, x.2.2) := by
  simp only [Core.Record.aims, Option.bind_eq_bind, teams_retoss τ hm]
  rcases v.team with _ | k
  · rfl
  simp only [Option.bind_some]
  rcases l.teams k with _ | t'
  · rfl
  rcases aim with _ | x
  · rfl
  rcases v.kept with _ | k'
  · rfl
  simp only [Option.map_some, Option.bind_some]
  rcases k'.e with _ | e
  · rfl
  simp only [Option.bind_some, apply_ite (Option.map _), Option.map_some, Option.map_none]
  exact if_congr Iff.rfl rfl rfl
theorem aiming_retoss (A : Mat) (n : Name G) (aim) : aiming A (retoss m t τ l) n aim =
    (aiming A l n aim).map fun z => { z with t := tossed τ (z.m = m) z.t } := by
  simp only [aiming, aims_retoss τ hm, show (retoss m t τ l).attempts = l.attempts from rfl, Option.map_bind, Option.map_map, comp_def]
theorem aiming_retoss_of_ne {A : Mat} {n : Name G} {aim} (h : ∀ z, aiming A l n aim = some z → z.m ≠ m) :
    aiming A (retoss m t τ l) n aim = aiming A l n aim := by
  rw [aiming_retoss τ hm]
  cases e : aiming A l n aim with
  | none => rfl
  | some z => rw [Option.map_some, tossed_neg τ (h z e)]
omit hm
theorem retoss_drawn {n : Name G} (h : n ≠ m) (ℓ join k keys v τ') :
    retoss m t τ (l.drawn n ℓ join k keys v τ') = (retoss m t τ l).drawn n ℓ join k keys v τ' := by
  cases join
  · rfl
  · simp only [retoss, Core.Record.drawn, Option.elim_some, update_comm h]; rfl
end RimeCapped.Any.End
