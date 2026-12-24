import RimeCapped.Levers.Proof.Any.End.Steps
import RimeCapped.Levers.Proof.End.Stages
/-! # Any T of N: the steps on one attempt -/
noncomputable section
namespace RimeCapped.Levers.Any.End
open Classical Finset Function Common Levers.Row
open RimeCapped.End (Table hro below Loaded ball)
open Levers.End (Tidy fill len_input)
open scoped ENNReal
variable {G : Sharing} {S : Source G} (a : Rho × Mat) (shown : Key G) (img : Vec 6 Fq → Vec 6 Fq) (u : Joint S) (T : Table)

/-- An attempt after its refinement. -/
def refined (v : Attempt G) (r : Option (Core.Kept G)) : Attempt G := { v with stage := if r.isSome then .kept else .dropped, kept := r }
theorem step_refine (n : Name G) (how) : step a shown img (.refine n how) (u, T) =
    ((u.s.log.attempts n).filter (·.stage = .drawn)).elim (.pure (false, u, T)) fun v =>
    (u.s.log.choose v how).elim (.pure (false, u, T)) fun x => x.elim (.pure (false, u.put n (refined v none) u.b, T)) fun x =>
      (Box.answer false S a.2 (.refine n x.2) u.b).map fun r =>
        ((r.1.map (Core.Kept.mk x.1 x.2)).isSome, u.put n (refined v (r.1.map (Core.Kept.mk x.1 x.2))) r.2, T) := ext_mean fun φ => by
  rw [mean_step, Sim.answer]
  cases (u.s.log.attempts n).filter (·.stage = .drawn) with
  | none => exact (mean_lawWith_pure _ _ _ _).trans (mean_pure _ _).symm
  | some v =>
    simp only [Option.elim_some]
    rcases u.s.log.choose v how with _ | _ | ⟨e, I⟩
    · exact (mean_lawWith_pure _ _ _ _).trans (mean_pure _ _).symm
    · exact (mean_lawWith_pure _ _ _ _).trans (mean_pure _ _).symm
    · simp only [Option.elim_some, bind_map_left, mean_map]
      exact (run_box a T _ _ (.refine n I) _).trans (mean_congr _ fun r _ => mean_lawWith_pure _ _ _ _)
/-- The flag of the member i of the team t. -/
def flagOf (I : G.ρ.Places) (τ : Sim.Toss G) (i : Party G) : Bool := decide (G.ρ.admits I τ.c ∧ τ.coins i)
theorem step_flag (n : Name G) : step a shown img (.flag n) (u, T) = .pure ((u.s.log.member n .shown).elim (false, u, T) fun x =>
    (flagOf x.2.2.1.1 x.2.1.val n.1, u.flag n x.1 x.2.1 x.2.2.1.2 (flagOf x.2.2.1.1 x.2.1.val n.1), T)) := by
  rw [step_pure a shown img u T rfl]
  cases u.s.log.member n .shown <;> rfl
theorem step_respond (n : Name G) : step a shown img (.respond n) (u, T) = (u.s.log.member n .flagged).elim (.pure (none, u, T)) fun x =>
    (ready u.b n x.2.1.val.c).elim (.pure (none, u, T)) fun e => (summed a.2 u.b n e.1 e.2 x.2.1.val.c).map fun z =>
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

section
variable {l : Log G} {n : Name G}
theorem aiming_some {aim z} (h : aiming l n aim = some z) : l.attempts n = some z.v ∧ z.v.stage ∈ [.drawn, .dropped, .kept] ∧
    z.v.team = some z.m ∧ l.teams z.m = some z.t ∧ z.t.aim = none ∧ z.x.mu.length = 64 ∧
    ∀ i ∈ z.t.S.honest, i ≠ n.1 → ∃ v, l.attempts (i, z.t.num i) = some v ∧ v.stage = .shown := by
  simp only [aiming, Core.Record.aims, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.filter_eq_some_iff,
    Option.ite_none_right_eq_some, Option.some.injEq, decide_eq_true_eq] at h
  obtain ⟨v, ⟨h1, h2⟩, k, -, _, ⟨m, h3, t, h4, x, -, k', -, e, -, ⟨h5, h6, h7⟩, rfl⟩, rfl⟩ := h
  exact ⟨h1, h2, h3, h4, h6, h5, fun i hi ne => let ⟨v, e1, e2, _⟩ := h7 i (mem_erase.2 ⟨ne, hi⟩); ⟨v, e1, e2⟩⟩
theorem aimedAt_some {s : Sim.State G} {aim z} (h : aimedAt s n aim = some z) : aiming s.log n aim = some z ∧ ∀ j, z.y j ∉ s.met :=
  ⟨(Option.filter_eq_some_iff.1 h).1, by simpa using (Option.filter_eq_some_iff.1 h).2⟩
theorem member_some {g x} (h : l.member n g = some x) : l.attempts n = some x.1 ∧ x.1.stage = g ∧
    (∃ m, x.1.team = some m ∧ l.teams m = some x.2.1) ∧ x.2.1.aim = some x.2.2.1 := by
  simp only [Core.Record.member, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.filter_eq_some_iff, Option.pure_def,
    Option.some.injEq, decide_eq_true_eq] at h
  obtain ⟨v, ⟨h1, h2⟩, t, h3, y, h4, k, -, rfl⟩ := h
  exact ⟨h1, h2, h3, h4⟩
end

/-- Reply and state of a reveal that aims no team at new inputs, for the rank ν. -/
def calm (n : Name G) (aim : Option (Levers.Core.Aim G.ρ)) (ν : Fin G.ρ.k) : Option (G.ρ.Index × Option G.ρ.Fine × Fin G.ρ.k) × Joint S :=
  ((u.s.log.attempts n).filter (·.stage ∈ [.drawn, .dropped, .kept])).elim (none, u) fun v =>
    let u' := u.put n { v with stage := if v.kept.isSome then .shown else .done } u.b
    (some (v.val, v.kept.map fun k => steps k.I k.r, ν), if (aiming u.s.log n aim).isSome then u'.lose else u')
theorem step_calm {n aim} (h : aimedAt u.s n aim = none) :
    step a shown img (.reveal n aim) (u, T) = (unif (Fin G.ρ.k)).map fun ν => ((calm u n aim ν).1, (calm u n aim ν).2, T) := ext_mean fun φ => by
  rw [mean_step, mean_map]
  simp only [mark, h, Option.elim_none, Sim.answer, calm]
  unfold aimedAt aiming at *
  generalize (u.s.log.attempts n).filter _ = w at h ⊢
  rcases w with _ | ⟨v1, v2, v3, _ | k, v5⟩
  · exact (mean_lawWith_pure ..).trans (mean_const ..).symm
  · exact (run_sample a T _ _ _ _).trans (congrArg _ (funext fun ν => mean_lawWith_pure ..))
  refine (run_sample a T _ _ _ _).trans (congrArg _ (funext fun ν => ?_))
  simp only [Option.elim_some, Option.bind_some] at h ⊢
  generalize u.s.log.aims n _ aim = w at h ⊢
  rcases w with _ | ⟨m, t, x, e⟩
  · exact mean_lawWith_pure ..
  · simp only [Option.elim_some]
    rw [if_pos (by simpa [Option.filter, Aiming.y] using h)]
    exact mean_lawWith_pure ..
/-- The law of the coins: all are 1 if the planted value is the pick. -/
def coinLaw (S : Signers G) (hit : Bool) : PMF (Party G → Bool) := if hit then .pure fun _ => true else Sim.short S
/-- What the aim gives for the rank ν, the values os, the number i and the coins. -/
def aimOut (n : Name G) (z : Aiming G) (ν : Fin G.ρ.k) (os : Fin G.ρ.G → Out) (i : Fin G.ρ.g) (coins : Party G → Bool) :
    Option (G.ρ.Index × Option G.ρ.Fine × Fin G.ρ.k) × Joint S × Table :=
  let w := sow z (ball T ∘ os) i ν
  (some (z.v.val, some (steps z.k.I z.k.r), w.1), u.aimed n z (z.team w.2.1 coins) w.2.2.1, fill T z.y os)
variable {u T} in
theorem step_aim (hp : Tidy G.ρ) (hT : Loaded T) (ht : ∀ y, y.length ≠ 48 → (T y).isSome → y ∈ u.s.met) {n aim z} (h : aimedAt u.s n aim = some z) :
    step a shown img (.reveal n aim) (u, T) = (unif (Fin G.ρ.k)).bind fun ν => (unif (Fin G.ρ.G → Out)).bind fun os => (unif (Fin G.ρ.g)).bind fun i =>
      (coinLaw z.t.S (sow z (ball T ∘ os) i ν).2.2.2).map (aimOut u T n z ν os i) := ext_mean fun φ => by
  rw [mean_step, mean_bind]
  obtain ⟨e, new⟩ := aimedAt_some h
  obtain ⟨-, -, -, team, -, len, -⟩ := aiming_some e
  simp only [mark, h, Option.elim_some, Sim.answer]
  simp only [aiming, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
  obtain ⟨⟨v1, v2, v3, v4, v5⟩, h1, k, h2, ⟨m, t, x, e⟩, h3, rfl⟩ := e
  obtain rfl : v4 = some k := h2
  rw [h1, Option.elim_some]
  refine (run_sample a T _ _ _ _).trans (congrArg _ (funext fun ν => ?_))
  simp only [h3, Option.elim_some]
  rw [if_neg (by simpa [Aiming.y] using new), mean_bind]
  refine (run_challenges a T _ _ hp hT len k.I _ (fun j => Option.not_isSome_iff_eq_none.1 fun c => new j (ht _ (len_input len _) c)) _).trans
    (congrArg _ (funext fun os => ?_))
  rw [mean_bind]
  refine (run_sample a _ _ _ _ _).trans (congrArg _ (funext fun i => ?_))
  have last (q : Option (Bytes × Challenge)) (coins) : (q.elim u.s.log.teams fun z => update u.s.log.teams m
      (some { t with aim := some (k.I, z.1), val := ⟨t.val.arm, coins, z.2⟩ })) = update u.s.log.teams m
        (some (q.elim t fun q => { t with aim := some (k.I, q.1), val := ⟨t.val.arm, coins, q.2⟩ })) := by
    cases q
    exacts [(update_eq_self_iff.2 team.symm).symm, rfl]
  simp only [mean_map, coinLaw, aimOut, sow, Joint.aimed, Aiming.team, ← last]
  split_ifs
  · rw [mean_pure, pure_bind]
    refine (mean_lawWith_pure ..).trans (congrArg φ ?_)
    rcases Levers.Sim.plant t.val.arm (ball T ∘ os) i with _ | p <;> rfl
  · refine (run_sample a _ _ _ _ _).trans (congrArg _ (funext fun coins => (mean_lawWith_pure ..).trans (congrArg φ ?_)))
    rcases Levers.Sim.plant t.val.arm (ball T ∘ os) i with _ | p <;> rfl
end RimeCapped.Levers.Any.End
