import RimeCapped.Proof.Any.End.Steps
/-! # Any T of N: the steps on one attempt -/
noncomputable section
namespace RimeCapped.Any.End
open Classical Finset Function Common Row
open RimeCapped.End (Table hro below)
open scoped ENNReal
variable {G : Sharing} {S : Source G} (a : Rho × Mat) (shown : Key G) (img : Vec 6 Fq → Vec 6 Fq) (u : Joint S) (T : Table)

/-- An attempt after its refinement. -/
def refined (v : Attempt G) (r : Option (Core.Kept G)) : Attempt G := { v with stage := if r.isSome then .kept else .dropped, kept := r }
theorem step_refine (n : Name G) (how) : step a shown img (.refine n how) (u, T) =
    ((u.s.log.attempts n).filter (·.stage = .drawn)).elim (.pure (false, u, T)) fun v =>
    (u.s.log.choose a.2 v how).elim (.pure (false, u, T)) fun x => x.elim (.pure (false, u.put n (refined v none) u.b, T)) fun x =>
      (Box.answer false S a.2 (.refine n x.2) u.b).map fun r =>
        ((r.1.map (Core.Kept.mk x.1 x.2)).isSome, u.put n (refined v (r.1.map (Core.Kept.mk x.1 x.2))) r.2, T) := ext_mean fun φ => by
  rw [mean_step, Sim.answer]
  cases (u.s.log.attempts n).filter (·.stage = .drawn) with
  | none => exact (mean_lawWith_pure _ _ _ _).trans (mean_pure _ _).symm
  | some v =>
    simp only [Option.elim_some]
    rcases u.s.log.choose a.2 v how with _ | _ | ⟨e, I⟩
    · exact (mean_lawWith_pure _ _ _ _).trans (mean_pure _ _).symm
    · exact (mean_lawWith_pure _ _ _ _).trans (mean_pure _ _).symm
    · simp only [Option.elim_some, bind_map_left, mean_map]
      exact (run_box a T _ _ (.refine n I) _).trans (mean_congr _ fun r _ => mean_lawWith_pure _ _ _ _)
/-- A reveal that aims no team. -/
def plain (n : Name G) : Option (G.ρ.Index × Option G.ρ.Fine) × Joint S × Table :=
  ((u.s.log.attempts n).filter (·.stage ∈ [.drawn, .dropped, .kept])).elim (none, u, T) fun v =>
    (some (v.val, v.kept.map fun k => steps k.I k.r), u.put n { v with stage := if v.kept.isSome then .shown else .done } u.b, T)
theorem step_reveal {g} (hT : Loaded g T) (n : Name G) (aim) : step a shown img (.reveal n aim) (u, T) =
    (aiming a.2 u.s.log n aim).elim (.pure (plain u T n)) fun z => (challenge g u.s z.t z.y T).map fun r =>
      (some (z.v.val, some (steps z.k.I z.k.r)), u.aimed n z r.1, r.2) := ext_mean fun φ => by
  rw [mean_step, Sim.answer, aiming, plain]
  cases (u.s.log.attempts n).filter (·.stage ∈ [.drawn, .dropped, .kept]) with
  | none => exact (mean_lawWith_pure _ _ _ _).trans (mean_pure _ _).symm
  | some v =>
    simp only [Option.elim_some, Option.bind_some]
    obtain ⟨v1, v2, v3, _ | k, v5⟩ := v
    · exact (mean_lawWith_pure _ _ _ _).trans (mean_pure _ _).symm
    simp only [Option.elim_some, Option.bind_some]
    rcases u.s.log.aims n ⟨v1, v2, v3, some k, v5⟩ aim with _ | ⟨m, t, x, e⟩
    · exact (mean_lawWith_pure _ _ _ _).trans (mean_pure _ _).symm
    simp only [Option.elim_some, Option.map_some, challenge, mean_map]
    split_ifs
    · rw [mean_pure]; exact mean_lawWith_pure _ _ _ _
    · rw [mean_map]
      simp only [bind_assoc, pure_bind]
      exact (run_read a T _ _ _ _ _).trans (mean_congr _ fun r hr => (run_ball a r.2 _ _ (hT.look hr) r.1 _).trans (mean_lawWith_pure _ _ _ _))
/-- The flag of the member i of the team t. -/
def flagOf (I : Places G.ρ.m) (τ : Sim.Toss G) (i : Party G) : Bool := decide (G.ρ.admits I τ.c ∧ τ.coins i)
theorem step_flag (n : Name G) : step a shown img (.flag n) (u, T) = .pure ((u.s.log.member n .shown).elim (false, u, T) fun x =>
    (flagOf x.2.2.1.1 x.2.1.val n.1, u.flag n x.1 x.2.1 x.2.2.1.2 (flagOf x.2.2.1.1 x.2.1.val n.1), T)) := by
  rw [step_pure a shown img u T rfl]
  cases u.s.log.member n .shown <;> rfl
theorem step_respond (n : Name G) : step a shown img (.respond n) (u, T) = (u.s.log.member n .flagged).elim (.pure (none, u, T)) fun x =>
    (ready u.b n x.2.1.val.c).elim (.pure (none, u, T)) fun e => (summed a.2 u.b n e.1 e.2).map fun z =>
      (some ((shows (answeredBox u.b n e.1 e.2 x.2.1.val.c z) e.1).map fun z =>
          z.1 + ∑ l ∈ x.2.1.S.honest, scale x.2.1.val.c (shown.answering l x.2.1.S)),
        u.put n { x.1 with stage := .answered } (answeredBox u.b n e.1 e.2 x.2.1.val.c z), T) := ext_mean fun φ => by
  rw [mean_step, Sim.answer]
  rcases u.s.log.member n .flagged with _ | ⟨v, t, y⟩
  · exact (mean_lawWith_pure _ _ _ _).trans (mean_pure _ _).symm
  simp only [Option.elim_some]
  refine (run_box a T _ _ (.respond n t.val.c) _).trans ?_
  rw [box_respond]
  cases ready u.b n t.val.c with
  | none => exact (mean_pure _ _).trans ((mean_lawWith_pure _ _ _ _).trans (mean_pure _ _).symm)
  | some e =>
    simp only [Option.elim_some, mean_map]
    exact mean_congr _ fun z _ => mean_lawWith_pure _ _ _ _

variable {A : Mat} {l : Log G} {n : Name G}
theorem aiming_some {aim z} (h : aiming A l n aim = some z) : l.attempts n = some z.v ∧ z.v.stage ∈ [.drawn, .dropped, .kept] ∧
    z.v.team = some z.m ∧ l.teams z.m = some z.t ∧ z.t.aim = none ∧ z.mu.length = 64 ∧ ∃ w, z.y = z.mu ++ w1Encode w := by
  simp only [aiming, Core.Record.aims, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.filter_eq_some_iff,
    Option.ite_none_right_eq_some, Option.some.injEq, decide_eq_true_eq] at h
  obtain ⟨v, ⟨h1, h2⟩, k, -, _, ⟨m, h3, t, h4, x, -, k', -, e, -, ⟨h5, h6, -⟩, rfl⟩, rfl⟩ := h
  exact ⟨h1, h2, h3, h4, h6, h5, _, rfl⟩
theorem member_some {g x} (h : l.member n g = some x) : l.attempts n = some x.1 ∧ x.1.stage = g ∧
    (∃ m, x.1.team = some m ∧ l.teams m = some x.2.1) ∧ x.2.1.aim = some x.2.2.1 := by
  simp only [Core.Record.member, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.filter_eq_some_iff, Option.pure_def,
    Option.some.injEq, decide_eq_true_eq] at h
  obtain ⟨v, ⟨h1, h2⟩, t, h3, y, h4, k, -, rfl⟩ := h
  exact ⟨h1, h2, h3, h4⟩
end RimeCapped.Any.End
