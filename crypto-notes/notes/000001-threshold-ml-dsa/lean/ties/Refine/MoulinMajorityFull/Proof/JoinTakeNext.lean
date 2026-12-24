import Refine.MoulinMajorityFull.Proof.LocalRulesEnds
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Shared.Games Moulin.Proof Common
variable {α : Type} (X : Tables)

theorem onHost_past (l : Line) (is : Answer → Bool) (make : Host → Answer × Host) (hl : l.past = []) :
    (l.onHost is make).2.past = [] := by
  unfold Line.onHost
  split_ifs
  · exact hl
  · rw [hl]; rcases l.host with _ | h <;> rfl
theorem leave_past (l : Line) (m : Option Bytes) : (l.leave m).past = l.past := by
  unfold Line.leave; split_ifs <;> rfl

theorem next_of_exec (p : Prog Query Query.Ans α) : ∀ (l : Line) (a : α) (l' : Line), l.past = [] →
    exec X p l = (.ok a, l') → next X p l = .done a l' := by
  induction p with
  | ret b =>
    intro l a l' _ h
    simp only [exec, Prod.mk.injEq, Exit.ok.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  | draw p k ih => intro l a l' hl h; exact ih _ l a l' hl h
  | ask q k ih =>
    intro l a l' hl h
    cases q with
    | fn g => exact ih _ l a l' hl h
    | ora z => exact ih _ l a l' hl h
    | leave m => exact ih _ (l.leave m) a l' (by rw [leave_past, hl]) h
    | trade m =>
      exfalso
      simp only [exec, Line.trade, hl] at h
      split_ifs at h <;> simp at h
    | spent => simp [exec] at h
    | fresh pu =>
      simp only [exec] at h; simp only [next]
      have hp := onHost_past l (fun | .fresh _ => true | _ => false) (fun h => (.fresh (h.aim pu).fresh.1, (h.aim pu).fresh.2)) hl
      revert h hp; unfold Line.fresh
      rcases l.onHost _ _ with ⟨_ | ⟨_⟩ | ⟨s⟩ | _ | _ | _ | _, l''⟩ <;> intro h hp <;>
        first | exact ih _ l'' a l' hp h | simp at h
    | lacks d =>
      simp only [exec] at h; simp only [next]
      have hp := onHost_past l (fun | .lacks _ => true | _ => false) (fun h => (.lacks (h.lacks d), h)) hl
      revert h hp; unfold Line.lacks
      rcases l.onHost _ _ with ⟨_ | ⟨_⟩ | _ | ⟨b⟩ | _ | _ | _, l''⟩ <;> intro h hp <;>
        first | exact ih _ l'' a l' hp h | simp at h
    | create d y =>
      simp only [exec] at h; simp only [next]
      have hp := onHost_past l (fun | .create _ => true | _ => false) (fun h => (.create (h.create d y).1, (h.create d y).2)) hl
      revert h hp; unfold Line.create
      rcases l.onHost _ _ with ⟨_ | ⟨_⟩ | _ | _ | ⟨b⟩ | _ | _, l''⟩ <;> intro h hp <;>
        first | exact ih _ l'' a l' hp h | simp at h
    | filled e =>
      simp only [exec] at h; simp only [next]
      have hp := onHost_past l (fun | .sound _ => true | _ => false)
        (fun h => let h' := if e then h.fail else h; (.sound h'.sound, h')) hl
      revert h hp; unfold Line.filled
      rcases l.onHost _ _ with ⟨_ | ⟨_⟩ | _ | _ | _ | ⟨b⟩ | _, l''⟩ <;> intro h hp <;>
        first | exact ih _ l'' a l' hp h | simp at h
    | dec ct =>
      simp only [exec] at h; simp only [next]
      have hp := onHost_past l (fun | .dec _ => true | _ => false) (fun h => (.dec (h.dec X ct), h)) hl
      revert h hp; unfold Line.dec
      rcases l.onHost _ _ with ⟨_ | ⟨_⟩ | _ | _ | _ | _ | ⟨c⟩, l''⟩ <;> intro h hp <;>
        first | exact ih _ l'' a l' hp h | simp at h
theorem ends_of_exec {p : Prog Query Query.Ans α} {l : Line} {a : α} {l' : Line} (hl : l.past = [])
    (h : exec X p l = (.ok a, l')) : Ends X p l a l' := ⟨h, next_of_exec X p l a l' hl h⟩
end Refine.MoulinMajorityFull
