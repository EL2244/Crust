-- Counterpart under static corruption: `MoulinMajority.Proof.Invariants.Quiet`.
import MoulinMajority.Adaptive.Static.Proof.Invariants.Set
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games
variable {G : Setup} {ρ : Task G → Plan} {w w' : World G} {c : ℕ} {a b : PrepRun G}

theorem Swap.exists_iff (h : Swap w w' c a b) {P : PrepRun G → Prop} (hP : P b ↔ P a) :
    (∃ x ∈ w'.runs, P x) ↔ ∃ x ∈ w.runs, P x := by
  constructor
  · rintro ⟨x, hx, q⟩
    obtain ⟨c'', hc''⟩ := List.mem_iff_getElem?.1 hx
    rcases h.get_iff.1 hc'' with ⟨-, rfl⟩ | ⟨-, hx'⟩
    · exact ⟨a, List.mem_of_getElem? h.get, hP.1 q⟩
    · exact ⟨x, List.mem_of_getElem? hx', q⟩
  · rintro ⟨x, hx, q⟩
    obtain ⟨c'', hc''⟩ := List.mem_iff_getElem?.1 hx
    by_cases e : c'' = c
    · subst e; rw [h.get] at hc''; cases hc''; exact ⟨b, List.mem_of_getElem? h.get_self, hP.2 q⟩
    · exact ⟨x, List.mem_of_getElem? (by rw [h.get_ne e]; exact hc''), q⟩
theorem Swap.countP_eq (h : Swap w w' c a b) (p : PrepRun G → Bool) (hp : p b = p a) : w'.runs.countP p = w.runs.countP p := by
  rw [h.runs]
  have hc := h.lt
  rw [List.countP_set hc, show w.runs[c] = a from Option.some.inj ((List.getElem?_eq_getElem hc).symm.trans h.get), hp]
  by_cases q : p a = true <;> simp [q]; have := List.countP_pos_iff.2 ⟨a, List.mem_of_getElem? h.get, q⟩; omega

theorem sane_quiet (hw : w.Sane ρ) (ha : w.runs[c]? = some a) :
    ({ w with runs := w.runs.set c { a with wait := none } } : World G).Sane ρ := by
  have hS : Swap w { w with runs := w.runs.set c { a with wait := none } } c a { a with wait := none } :=
    ⟨ha, rfl, rfl, rfl, fun _ => rfl, .inl rfl⟩
  have hN := hw.toTidy.named
  have hN' := hS.named hN (fun r hr => (hN c a ha).2 r hr)
  have hAp := hS.apart hN hN' rfl rfl
  have fine (c' : ℕ) (x x' : PrepRun G) (hx : w.runs[c']? = some x) (hx' : ({ w with runs := w.runs.set c { a with wait := none } } : World G).runs[c']? = some x')
      (e : x' = x ∨ x' = { x with wait := none }) : World.Fine ρ { w with runs := w.runs.set c { a with wait := none } } c' x' := by
    have f := hw.runs c' x hx
    have same : x'.party = x.party ∧ x'.transcript = x.transcript ∧ x'.own = x.own ∧ x'.log = x.log ∧ x'.result = x.result := by
      rcases e with rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨e1, e2, e3, e4, e5⟩ := same
    have hst : steps ρ x' = steps ρ x := by simp only [steps, e1, e2]
    refine ⟨?_, fun r hr => ?_, fun hp => ?_, ?_, fun k hk => ?_, fun κ => ?_, ?_, fun n r y hr hy => ?_, ?_⟩
    · rw [e1, e2]; exact f.task
    · rw [e2] at hr; rw [e1, hS.length]; exact f.nonce r hr
    · rw [e2] at hp ⊢; rw [e1]
      refine ⟨(mate_iff hN').2 ⟨List.mem_of_getElem? hx', e1, ?_, by rw [e2]⟩, (f.mate hp).2⟩
      rw [e2]; exact Transcript.rid_isSome.2 hp
    · rw [hst, e4, e2]; exact f.sent
    · rcases e with rfl | rfl
      · rw [hst, e2]; exact f.wait k hk
      · simp at hk
    · rw [hst, e5, e2]; exact f.kept κ
    · rw [e4, e2]; exact f.length
    · rw [e2] at hr ⊢; rw [e4] at hy
      obtain ⟨t1, t2⟩ := f.tested n r y hr hy
      refine ⟨by rw [e1]; exact t1, fun j hj => ?_⟩
      rw [e1] at hj ⊢
      refine ⟨fun h2 q => (t2 j hj).1 h2 ?_, (t2 j hj).2⟩
      have := (hAp x' j).1 q
      simpa [World.KeysDiffer, e1, e2, e3] using this
    · rw [e1, e2, e3]; exact f.early
  refine ⟨⟨fun c' x' hx' => ?_, ?_, hw.tables, ?_, ?_⟩, ?_⟩
  · rcases hS.get_iff.1 hx' with ⟨rfl, rfl⟩ | ⟨hc, hx⟩
    · exact fine _ a _ ha hx' (.inr rfl)
    · exact fine c' x' x' hx hx' (.inl rfl)
  · refine ⟨by rw [hS.length]; exact hw.count.1, ?_, fun t => ?_⟩
    · rw [hS.countP_eq _ rfl]; exact hw.count.2.1
    · rw [hS.countP_eq _ rfl]; exact hw.count.2.2 t
  · intro τ; rw [hw.tags τ]; exact (hS.exists_iff Iff.rfl).symm
  · refine ⟨hw.passed.1, fun I => ?_⟩; rw [hw.passed.2 I]; exact (hS.exists_iff Iff.rfl).symm
  · intro x hx y hy
    obtain ⟨c'', hc''⟩ := List.mem_iff_getElem?.1 hx
    rcases hS.get_iff.1 hc'' with ⟨-, rfl⟩ | ⟨-, hx'⟩
    · exact hw.seen a (List.mem_of_getElem? ha) y hy
    · exact hw.seen x (List.mem_of_getElem? hx') y hy
end MoulinMajority.Adaptive
