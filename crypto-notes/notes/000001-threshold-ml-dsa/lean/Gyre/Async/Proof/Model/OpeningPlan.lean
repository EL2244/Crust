import Gyre.Async.Proof.Model.Iface
import Gyre.Async.Proof.Model.OpeningEcho

set_option linter.unusedSectionVars false

namespace Gyre.Async

namespace Opening

namespace Plan

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
variable {c : Ctx K A P} {F : Faults} {s : Sid P A} {pub pub' : Pub P A} {st : Step} {r : ℕ}

theorem attempt_kind (h : c.hasStep Faults.none s pub st = true) (hr : st.attemptNo = some r) :
    s.hd.kind = .sign ∧ r < c.circ.nattempts s (c.shapeOn Faults.none s pub) := by
  simp only [Ctx.hasStep_none, Ctx.steps, decide_eq_true_eq, List.mem_append, List.mem_map] at h
  rcases h with (⟨k, -, rfl⟩ | h) | ⟨rfl, -⟩
  · cases hr
  · split at h
    · obtain ⟨a, ha, hm⟩ := List.mem_flatMap.1 h
      have e : a = r := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl <;> exact Option.some.inj hr
      exact ⟨‹_›, e ▸ List.mem_range.1 ha⟩
    · split at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      · rcases h with rfl | rfl | rfl <;> cases hr
      · subst h
        cases hr
    · rw [List.mem_singleton.1 h] at hr
      cases hr
  · cases hr

theorem stepVals_attempt (hr : st.attemptNo = some r) (pt : ℕ → Header P A → Val → A) : c.stepVals F s pub st pt =
    (c.circ.forms s (c.shapeOn F s pub) pub.msg pub.vals st).map fun φ => φ.ev (c.wires F s pub pt) := by
  cases st <;> first | rfl | cases hr

theorem shapeOn_eq {D : Stmts P A} (h : pub.deals[0]? = some D) (h' : pub'.deals[0]? = some D) :
    c.shapeOn F s pub = c.shapeOn F s pub' := by
  have key : ∀ {p : Pub P A}, p.deals[0]? = some D → c.shapeOn F s p = c.shape F s 1 D := by
    intro p hp
    unfold Ctx.shapeOn Ctx.shapes Shape.first
    cases e : p.deals with
    | nil => simp [e] at hp
    | cons a l =>
      obtain rfl : a = D := by simpa [e] using hp
      simp [List.zipIdx_cons]
  rw [key h, key h']

theorem party_inj (hr : s.committee.ps.Nodup) {i j : ℕ} {p : P} (hi : s.party i = some p) (hj : s.party j = some p) :
    i = j := by
  by_cases hi0 : i = 0
  · simp [Sid.party, Committee.party, hi0] at hi
  by_cases hj0 : j = 0
  · simp [Sid.party, Committee.party, hj0] at hj
  simp only [Sid.party, Committee.party, hi0, hj0, if_false] at hi hj
  have := (List.getElem?_inj (List.getElem?_eq_some_iff.1 hi).1 hr).1 (hi.trans hj.symm)
  omega

theorem used_of_any {x : Proc P A} (h : x.mem.any (Fact.usedIn s st) = true) :
    ∃ run pub, .used s st run pub ∈ x.mem := by
  obtain ⟨z, hz, e⟩ := List.any_eq_true.1 h
  cases z <;> simp only [Fact.usedIn, decide_eq_true_eq, Bool.false_eq_true] at e
  obtain ⟨rfl, rfl⟩ := e
  exact ⟨_, _, hz⟩

end Plan

end Opening

namespace Ctx

open Gyre.Async.Opening Gyre.Async.Opening.Plan

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

theorem always_planUse (c : Ctx K A P) (hP : c.Always State.OneProcess) (hD : c.Always State.OneDecision)
    (hA : c.Always State.AfterHold) (hU : c.Always (c.UsedCounted Faults.none)) (hJ : c.Always c.JoinedOk) :
    c.Always (c.PlanUse Faults.none) := by
  intro hG σ hσ
  have I := Echo.inv_reach c σ hσ
  have first : ∀ {s st run pub}, σ.Had (.used s st run pub) →
      ∃ D, pub.deals[0]? = some D ∧ σ.Had (.held (.deal s 1 D)) := by
    rintro s st run pub ⟨x, hx, k⟩
    obtain ⟨-, hne, hd, -⟩ := hA hG σ hσ x hx s st run pub k
    obtain ⟨D, hD0⟩ : ∃ D, pub.deals[0]? = some D := ⟨_, List.getElem?_eq_getElem (List.length_pos_iff.2 hne)⟩
    exact ⟨D, hD0, x, hx, hd 0 D hD0⟩
  refine ⟨fun s st run pub r hu hr => ?_, fun a b x y hx hy hp s st hst => ⟨?_, fun h1 h2 => ?_⟩⟩
  · obtain ⟨-, hstep, -, hrun⟩ := hU hG σ hσ s st run pub hu
    obtain ⟨hk, hlt⟩ := attempt_kind hstep hr
    refine ⟨hk, ?_, hlt, hG.attempts_max _ _, hG.attemptIn _ _ _ hlt, fun pt pt' h1 h2 => ?_,
      fun st' run' pub' r' hu' _ hne => ?_⟩
    · rcases hrun with h | h
      · exact h.1
      · exact absurd h.2.1 (Echo.attempt_not_mul (by simp [hr]))
    · rw [stepVals_attempt hr, stepVals_attempt hr]
      refine List.map_congr_left fun φ hφ => ?_
      unfold Form.ev
      rw [hG.attemptOnly _ _ _ _ _ _ _ _ hr h1 h2 φ hφ]
    · obtain ⟨D, e, k⟩ := first hu
      obtain ⟨D', e', k'⟩ := first hu'
      obtain rfl : D = D' := (Entry.deal.inj (hD hG σ hσ _ _ k k' rfl)).2.2
      rw [← shapeOn_eq e e']
      exact hG.attemptFresh _ _ _ _ hne
  · exact (I.mine x (List.mem_of_getElem? hx)).usedOnce s st hst
  · have hxm := List.mem_of_getElem? hx
    have hym := List.mem_of_getElem? hy
    obtain ⟨run, pub, k⟩ := used_of_any h1
    obtain ⟨run', pub', k'⟩ := used_of_any h2
    obtain ⟨⟨j, sh, hj⟩, -⟩ := hA hG σ hσ x hxm s st run pub k
    obtain ⟨⟨j', sh', hj'⟩, -⟩ := hA hG σ hσ y hym s st run' pub' k'
    have hro := (hJ hG σ hσ s ⟨j, sh, x, hxm, hj⟩).1
    simp only [Ctx.committeeOk, Bool.and_eq_true, decide_eq_true_eq] at hro
    have e : j = j' := party_inj hro.1.1.1.1 ((I.mine x hxm).joined s j sh hj)
      (hp ▸ (I.mine y hym).joined s j' sh' hj')
    exact (hP hG σ hσ a b x y hx hy s j sh j' sh' hj hj' (Or.inl e)).1

end Ctx

end Gyre.Async
