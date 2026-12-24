import Moulin.Proof.Engine.RunCapCount
import MoulinUnaided.Carries.Proof.Engine.RunCapFours
import MoulinUnaided.Carries.Proof.Engine.RunInv
import MoulinUnaided.Carries.Proof.Engine.RunShape
noncomputable section
namespace Moulin.Engine
open Classical Finset
variable {G : Setup} {F : Face G} {α : Type} {ρ : Rules G} {s : Crs G} {μ : Mode F} {w : World G}
theorem ReachC.counted (h : ReachC ρ s μ w) (hμ : μ.Opening ρ s) (h4 : μ.Once ρ s) : w.Counted := by
  induction h with
  | empty => exact ⟨nofun, nofun, nofun⟩
  | @step x w w' hw hm ih =>
    have hs := hw.sane.movesC hm
    have drop {c a} : (w.drop c a).Counted := ih.of_runs rfl fun b hb hb' => by
      rcases List.mem_or_eq_of_mem_set hb with hb | rfl
      exacts [hb, by simp at hb']
    cases hm with
    | stay => exact ih
    | refuse => exact drop
    | audit => exact drop
    | pass => exact ih.of_runs rfl fun _ h _ => h
    | four _ _ _ h => exact ih.of_runs h.frame.2.1 fun _ h' _ => h.frame.1 ▸ h'
    | @start _ j t x y hS _ hn =>
      have hp : Fours (μ.stepsC ρ s w.runs.length j t x).run (if t.to.isSome then 1 else 0) ∧
          ∃ o, Opens j o (μ.stepsC ρ s w.runs.length j t x) := by
        unfold Mode.stepsC
        split
        · exact ⟨h4 _ t j x (hw.ok t hS.1), _, hμ _ t j x⟩
        split
        · exact ⟨fours_memberC (scene ρ s t) j x (hw.ok t hS.1), _, opens_memberC _ j x⟩
        next hj =>
          have : t.to.isSome := by
            have := (mem_union.1 (mem_sdiff.1 hS.2.1).1).resolve_left hj
            cases ht : t.to <;> simp_all [Task.new]
          exact ⟨(if_pos this).symm ▸ fours_newcomer j _, _, opens_newcomer j _⟩
      refine World.Counted.after (w := w.push _) (ih.of_runs rfl fun a ha hw => ?_) (by simp [World.push]) hs hn ?_ ?_ ?_
      · exact (List.mem_append.1 ha).resolve_right fun h => by rw [List.mem_singleton.1 h] at hw; cases hw
      · have := hp.1; split at this; exacts [this, this.succ]
      · rintro (⟨τ, hm, e1, -, e3⟩ | hto)
        · exact (ih.late τ hm e1 (List.getLast?_eq_none_iff.1 (rid_last e3).2)).elim
        · simpa only [show t.to = none from hto, Option.isSome_none, Bool.false_eq_true, if_false] using hp.1
      · rintro - m k rfl
        obtain ⟨_, ho⟩ := hp.2
        obtain h | ⟨_, _, h, h', -⟩ := ho _ hn <;> cases h
        simp [h']
    | @reply _ c a e k r held off g w1 y ha hk hA hf hn =>
      obtain ⟨e1, e2, -⟩ := fourth_if hf
      have hl := (ih.left a (List.mem_of_getElem? ha) e k hk).2
      refine World.Counted.after (w := w1) (ih.of_runs e2 fun _ h _ => e1 ▸ h) (e1 ▸ (List.getElem?_eq_some_iff.1 ha).1) hs hn
        (hl _).1 (fun hS => (hl _).2 ?_) nofun
      rcases hS with ⟨τ, hm, e3, e4, e5⟩ | hto
      · rw [e2] at hm
        obtain ⟨e6, e7⟩ := rid_last e5
        by_cases hd : a.dg.2 = []
        · obtain ⟨b, hb, e8, -, e9⟩ := hw.sane.tags τ hm
          obtain ⟨c', hc'⟩ := List.getElem?_of_mem hb
          have hr : b.dg.2.getLast? = some r := by
            rw [getLast?_of_suffix e9 (ih.late τ hm e3), e7]; simp [World.heard, hd]
          have := (hw.sane.nonce c' b hc' r hr).1
          rw [e8, e4, show (w1.heard μ a e r off).party = a.party from rfl, (hA.1 hd).1] at this
          cases this; cases ha.symm.trans hc'; simp [hd] at hr
        · refine .inl ⟨τ, hm, e3, e4, e5.trans ?_⟩
          obtain ⟨r', l, hl⟩ := List.exists_cons_of_ne_nil hd
          simp [Digest.rid, World.heard, hl, List.getLast?_cons_cons]
      · exact .inr hto
end Moulin.Engine
