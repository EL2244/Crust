import Shamir.Protocol.Lockstep
/-! Scripted members show no more than seen. -/
namespace Faest.Shamir
open Rep3 hiding Proc Trace Net View Seed Protocol Action World Acts Env Setting Simulator joined allJoined
open Lock
variable {n : Nat} {G : Committee n}

namespace Lock

theorem length_message (F : Full G) {r i} (hi : F.Honest i) (j) : (F.message r i j).length = (G.keys (F.op r) i j).length := by
  simp only [Full.message, Full.messageOf, show F.corrupt i = false from hi]
  split
  · contradiction
  · split
    · simp
    · simp [Me.message, Full.me, Full.source]

section
variable {F F' : Full G} {a : Sent n} (hc : F'.corrupt = F.corrupt) (e : F'.seen a = F.seen a)
include e

theorem reach_iff (r i) : F'.reach a r i ↔ F.reach a r i := by
  have := congrFun (congrFun e i) r
  simp only [Full.seen] at this
  split at this <;> split at this <;> simp_all

theorem seen_at {r i} (h : F.reach a r i) : F'.path[r]? = F.path[r]? ∧
    ∀ j, (if F'.corrupt j ∧ G.link (F'.op r) i j then F'.message r i j else []) =
      if F.corrupt j ∧ G.link (F.op r) i j then F.message r i j else [] := by
  have := congrFun (congrFun e i) r
  simp only [Full.seen, ite_eq_left h, ite_eq_left ((reach_iff e r i).2 h), Option.some.injEq, Prod.mk.injEq] at this
  exact ⟨this.1, congrFun this.2⟩

theorem op_eq {r i} (h : F.reach a r i) : F'.op r = F.op r := by simp only [Full.op, opAt, List.getD, (seen_at e h).1]

theorem take_eq {r i} (h : F.reach a r i) : F'.path.take r = F.path.take r := by
  refine List.ext_getElem? fun s => ?_
  simp only [List.getElem?_take]
  split
  · exact (seen_at e (reach_le (by omega) h)).1
  · rfl

include hc in
theorem passes_eq {r i} (l : r < F.path.length) (h : F.reach a r i) (arr : Arrived F a r i) : F'.passes r i = F.passes r i := by
  have l' : r < F'.path.length := by
    have := (seen_at e h).1
    rw [List.getElem?_eq_getElem l] at this
    exact (List.getElem?_eq_some_iff.1 this).1
  have arr' : Arrived F' a r i := fun j c => by
    rw [op_eq e h] at c
    simpa only [hc, Committee.place, take_eq e h, reach_iff e] using arr j c
  have := reach_iff e (r + 1) i
  exact Bool.eq_iff_iff.2 ⟨fun x => (this.1 ⟨(reach_iff e r i).2 h, l', x, arr'⟩).2.2.1, fun x => (this.2 ⟨h, l, x, arr⟩).2.2.1⟩
end

end Lock

theorem scriptStep : ScriptStep := fun n G E ids h F hc => by
  have key (F' : Full G) (c : F'.corrupt = F.corrupt) (e : F'.seen (sentOf h) = F.seen (sentOf h)) :=
    play_pair F (sends F F' (sentOf h)) (sends F F (sentOf h)) E ids h hc (queued_sends F F' _) (queued_sends F F _)
      (fun _ => ⟨[], fun _ => []⟩) (fun _ => ⟨[], fun _ => []⟩) F'.body F.body
      (fun s i j r _ l => by
        have hi : F.corrupt i = false := honest_of_reach r
        simp only [sends, hi, Bool.false_eq_true, ite_false]
        split
        · rename_i cj
          simpa only [c, op_eq e r, cj, l, and_self, ite_true] using (seen_at e r).2 j
        · rw [length_message F' (show F'.corrupt i = false from c ▸ hi), length_message F hi, op_eq e r])
      (fun i hi => script_tracks _ (fun _ _ => by simp [sends, show F.corrupt i = false from hi]) (fun _ r => (seen_at e r).1)
        (fun _ l r arr => passes_eq c e l r arr) 0 hi)
      fun i hi => body_tracks F _ _ hi fun _ _ => by simp [sends, show F.corrupt i = false from hi]
  refine ⟨fun F' c e => view_ext (key F' c e).1 fun i => ?_, fun i out x => ?_⟩
  · rcases (key F' c e).2 i with ⟨x, y⟩ | ⟨x, y⟩ | ⟨x, y, -⟩ <;> rw [x, y]
  · rcases (key F rfl rfl).2 i with ⟨y, -⟩ | ⟨y, -⟩ | ⟨-, -, z⟩
    · rw [x] at y; cases y
    · rw [x] at y; cases y
    · exact z

end Faest.Shamir
