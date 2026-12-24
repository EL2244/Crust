import MoulinUnaided.Carries.Proof.Engine.RunInvGrow
import MoulinUnaided.Carries.Proof.Engine.RunShape
import MoulinUnaided.Proof.Shared.RunWholeRead
noncomputable section
namespace Moulin.Engine
open Classical Finset
variable {G : Setup} {F : Face G} {ρ : Rules G} {s : Crs G} {μ : Mode F} {S : Task G → Crs G} {π : Task G → Trapdoor G}
  {w : World G} {R : Prop}

theorem World.HeardOn.movesC (h : w.HeardOn ρ S π R) (hs : w.Sane ρ) (hr : R → μ.read = fun w a => World.read (π a.dg.1) w a)
    {x : Move F} {w' : World G} (hm : MovesC ρ s μ x w w') (hS : ∀ j t, x = .start j t → s = S t) : w'.HeardOn ρ S π R := by
  have hg := hm.grows
  cases hm with
  | stay => exact h
  | @start _ j t x' y _ hx hy =>
    obtain rfl := hS j t rfl
    obtain ⟨b, e', hbs, hbd, hbx, hbr, hbf⟩ : ∃ b : Run G, ((w.push (.fresh j t x')).after μ w.runs.length (.fresh j t x') y).2.runs =
        (w.runs ++ [Run.fresh j t x']).set w.runs.length b ∧ b.party = j ∧ b.dg = (t, []) ∧ b.x = x' ∧ b.rest = none ∧
        (j ∈ t.old → (honest t.old).head? ≠ some j → b.first = (scene ρ (S t) t).first x') := by
      have hm' : j ∈ t.old → (honest t.old).head? ≠ some j → ∃ k, y = .inr ({ body.ring := (scene ρ (S t) t).first x' }, k) := by
        intro ho hh
        refine first_memberC _ j x' ?_
        unfold Mode.stepsC at hy; rwa [if_neg hh, if_pos ho] at hy
      rcases y with (_ | kept) | ⟨m, k⟩
      · exact ⟨{ Run.fresh j t x' with wait := none }, rfl, rfl, rfl, rfl, rfl, fun ho hh => by
          obtain ⟨k, hk⟩ := hm' ho hh; cases hk⟩
      · by_cases hst : μ.stops (Run.fresh j t x') kept
        · exact ⟨{ Run.fresh j t x' with wait := none }, by simp only [World.after, if_pos hst]; rfl, rfl, rfl, rfl, rfl,
            fun ho hh => by obtain ⟨k, hk⟩ := hm' ho hh; cases hk⟩
        · exact ⟨{ Run.fresh j t x' with wait := none, kept := kept }, by simp only [World.after, if_neg hst]; rfl, rfl, rfl,
            rfl, rfl, fun ho hh => by obtain ⟨k, hk⟩ := hm' ho hh; cases hk⟩
      · refine ⟨{ Run.fresh j t x' with wait := some (m.echo, k), first := m.body.ring }, rfl, rfl, rfl, rfl, rfl, fun ho hh => ?_⟩
        obtain ⟨k', hk⟩ := hm' ho hh
        cases hk; rfl
    have hlen : ((w.push (.fresh j t x')).after μ w.runs.length (.fresh j t x') y).2.runs.length = w.runs.length + 1 := by
      rw [e']; simp
    refine ⟨fun c a ha => ?_, fun hR c a ha => ?_⟩ <;>
    · rw [e'] at ha
      rcases lt_trichotomy c w.runs.length with hc | rfl | hc
      · rw [List.getElem?_set_ne hc.ne', List.getElem?_append_left hc] at ha
        first
        | exact (h.same hs hg ha rfl rfl rfl rfl rfl).1
        | exact (h.same hs hg ha rfl rfl rfl rfl rfl).2 hR
      · rw [List.getElem?_set_self (by simp)] at ha
        obtain rfl := Option.some.inj ha
        first
        | intro ho hn
          have hh : (honest t.old).head? ≠ some j := fun e => hn (by rw [Run.Leads, hbd, hbs]; exact e)
          rw [hbs, hbd] at ho ⊢
          refine ⟨?_, by rw [hbx]; exact hbf ho hh⟩
          rw [hbx]
          simpa [hh] using hx
        | rw [hbr, hbd]; exact (Option.bind_none _).symm
      · exact absurd (List.getElem?_eq_some_iff.1 ha).1 (by simp; omega)
  | @reply _ c0 a e k r held off g v y ha hw hA h4 hy =>
    obtain ⟨hv1, -, -, -⟩ := fourth_if h4
    obtain ⟨b, τ, e', hbs, hbd, hbx, hbr, -, hbf, -, -⟩ := after_spec μ v c0 (v.heard μ a e r off) y
    have hc0 := (List.getElem?_eq_some_iff.1 ha).1
    have hfirst : b.first = a.first := hbf (by simp [World.heard])
    refine ⟨fun c a' ha' => ?_, fun hR c a' ha' => ?_⟩ <;> rw [e'] at ha' <;> (by_cases hc : c0 = c)
    · subst hc; rw [List.getElem?_set_self (hv1 ▸ hc0)] at ha'; obtain rfl := Option.some.inj ha'
      intro ho hn
      have := h.member c0 a ha (by rw [hbs, hbd] at ho; exact ho) (fun hl => hn (by
        simp only [Run.Leads, hbs, hbd]; exact hl))
      rw [hbs, hbd, hbx, hfirst]; exact this
    · rw [List.getElem?_set_ne hc, hv1] at ha'
      exact (h.same hs hg ha' rfl rfl rfl rfl rfl).1
    · subst hc; rw [List.getElem?_set_self (hv1 ▸ hc0)] at ha'; obtain rfl := Option.some.inj ha'
      rw [hbr, hbd]
      by_cases h0 : a.dg.2 = []
      · have hrest : (v.heard μ a e r off).rest = μ.read v a r := by simp [World.heard, h0]
        have hdg : (v.heard μ a e r off).dg.2 = [r] := by simp [World.heard, h0]
        rw [hrest, hdg, List.getLast?_singleton, Option.bind_some, hr hR]
        dsimp only
        rw [read_runs hv1]
        exact (read_eq (a := a) hg (hA.1 h0).2 hbs (by rw [hbd]; rfl)).symm
      · have hrest : (v.heard μ a e r off).rest = a.rest := by simp [World.heard, h0]
        have hdg : (v.heard μ a e r off).dg.2 = r :: a.dg.2 := rfl
        rw [hrest, hdg, List.getLast?_cons_of_ne_nil h0, h.rest hR c0 a ha]
        cases hr' : a.dg.2.getLast? with
        | none => rw [Option.bind_none, Option.bind_none]
        | some r' =>
          rw [Option.bind_some, Option.bind_some]
          exact (read_eq (a := a) hg (hs.nonce c0 a ha r' hr').2 hbs (by rw [hbd]; rfl)).symm
    · rw [List.getElem?_set_ne hc, hv1] at ha'
      exact (h.same hs hg ha' rfl rfl rfl rfl rfl).2 hR
  | refuse ha _ => exact h.drop hs ha
  | audit ha _ => exact h.drop hs ha
  | four _ _ _ h4 =>
    have e := h4.frame.1
    exact ⟨fun c a' ha' => (h.same hs hg (e ▸ ha') rfl rfl rfl rfl rfl).1,
      fun hR c a' ha' => (h.same hs hg (e ▸ ha') rfl rfl rfl rfl rfl).2 hR⟩
  | pass =>
    exact ⟨fun c a' ha' => (h.same hs hg ha' rfl rfl rfl rfl rfl).1, fun hR c a' ha' => (h.same hs hg ha' rfl rfl rfl rfl rfl).2 hR⟩
end Moulin.Engine
