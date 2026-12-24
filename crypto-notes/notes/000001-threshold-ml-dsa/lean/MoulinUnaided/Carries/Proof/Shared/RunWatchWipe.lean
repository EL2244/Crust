import MoulinUnaided.Carries.Proof.Model.Network
import MoulinUnaided.Carries.Proof.Engine.RunInvStep
import MoulinUnaided.Carries.Proof.Engine.RunShape
import MoulinUnaided.Carries.Proof.Shared.Plan
import MoulinUnaided.Proof.Shared.RunWatchWipe
open _root_.Common Common.Coin Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Shared
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G} {α : Type} {H : Bytes → Out} {U : Upper F} {ρ : Rules G} {s : Crs G}
  {S : Moulin.Engine.Task G → Crs G} {π : Moulin.Engine.Task G → Trapdoor G} {event : α → U.σ → Prop}
variable (ρ S π) in
def watchedC : Mode F := { hybridC ρ S π 0 with stops := fun _ _ => False }
theorem watched_exactC (c : ℕ) : (watchedC (F := F) ρ S π).exact c = false := by simp [watchedC, hybridC]
theorem watched_gateC : (watchedC (F := F) ρ S π).pass = (realC ρ).pass := by
  funext w c a; simp [watchedC, hybridC]
variable {w : World G} {a : Run G} {c : ℕ}
theorem wiped_afterC (h : w.Deafs) {p : PartyProg G (Option (Kept G))} (hp : Deaf p) {y} (hy : Next p y) :
    Wiped (w.wipe.after (realC (F := F) ρ) c a.wipe y) (w.after (watchedC (F := F) ρ S π) c a y) := by
  obtain (_ | kept) | ⟨m, k⟩ := y
  · exact ⟨rfl, by simp [World.after, World.wipe, List.map_set, Run.wipe], h.set _ (by simp)⟩
  · refine ⟨by simp [World.after, realC, Moulin.Engine.realC, watchedC], ?_, ?_⟩
    · simp [World.after, realC, Moulin.Engine.realC, watchedC, World.wipe, List.map_set, Run.wipe]
    · have : ¬ (watchedC (F := F) ρ S π).stops a kept := id
      simp only [World.after, if_neg this]; exact h.set _ (by simp)
  · refine ⟨rfl, by simp only [World.after, World.wipe, List.map_set]; rfl, h.set _ ?_⟩
    rintro _ ⟨⟩; exact hp.next hy
variable {C : U.σ → U.σ → Prop}
theorem paired_settleC (h : w.Deafs) {p : Steps G (Kept G)} (hp : Deaf p.run) : Paired H C Wiped
    (w.wipe.settle (realC (F := F) ρ) c a.wipe p) (w.settle (watchedC ρ S π) c a p) := by
  rw [settle_eq, settle_eq, watched_exactC, Bool.and_false, show (realC (F := F) ρ).exact c = false from rfl, Bool.and_false]
  exact (Paired.advance false p.run).map fun y y' hy => hy.1 ▸ wiped_afterC h hp (hy.1 ▸ hy.2)
theorem paired_fourC (hU : Alike H event C) (h : w.Deafs) (d : Digest G) : Paired H C
    (fun r r' => Wiped r r' ∧ r'.2.runs = w.runs) (w.wipe.four (realC (F := F) ρ) d) (w.four (watchedC ρ S π) d) := by
  unfold World.four
  rw [show w.wipe.fours = w.fours from rfl]
  cases w.fours.lookup d.near with
  | some g => exact .pure ⟨⟨rfl, rfl, h⟩, rfl⟩
  | none => exact (hU.toss _ _ _).map fun g g' hg => hg ▸ ⟨⟨rfl, rfl, h⟩, rfl⟩
theorem deaf_stepsC (j t x) : Deaf ((watchedC (F := F) ρ S π).stepsC ρ s c j t x).run := by
  unfold Mode.stepsC
  split_ifs
  exacts [deaf_memberC .., deaf_memberC .., deaf_newcomer ..]
theorem paired_startC (h : w.Deafs) (j t) : Paired H C Wiped
    (Moulin.Engine.answerC ρ s (realC (F := F) ρ) (.start j t) w.wipe) (Moulin.Engine.answerC ρ s (watchedC ρ S π) (.start j t) w) := by
  by_cases hs : w.Starts ρ j t
  · rw [answer_startC _ _ _ hs, answer_startC _ _ _ (starts_wipe.2 hs), watched_exactC, Bool.and_false,
      show (realC (F := F) ρ).exact _ = false from rfl, Bool.and_false, show w.wipe.runs.length = w.runs.length by simp [World.wipe]]
    refine (Paired.advance false _).bind ?_
    rintro (x | _) _ ⟨rfl, -⟩
    · have := paired_settleC (H := H) (C := C) (ρ := ρ) (S := S) (π := π) (c := w.runs.length)
        (w := w.push (.fresh j t x)) (a := .fresh j t x) (fun a ha => (List.mem_append.1 ha).elim (h a) (by
          rintro ha _ hp; rw [List.mem_singleton.1 ha] at hp; cases hp)) (deaf_stepsC (F := F) (ρ := ρ) (s := s) (S := S) (π := π) (c := w.runs.length) j t x)
      rwa [show (w.push (.fresh j t x)).wipe = w.wipe.push (.fresh j t x) by simp [World.wipe, World.push, Run.fresh, Run.wipe]] at this
    · exact .pure ⟨rfl, rfl, h⟩
  · rw [answer_start_notC _ _ _ hs, answer_start_notC _ _ _ (mt starts_wipe.1 hs)]
    exact .pure ⟨rfl, rfl, h⟩
theorem paired_replyC (hU : Alike H event C) (h : w.Deafs) (r held off) : Paired H C Wiped
    (Moulin.Engine.answerC ρ s (realC (F := F) ρ) (.reply c r held off) w.wipe)
    (Moulin.Engine.answerC ρ s (watchedC ρ S π) (.reply c r held off) w) := by
  by_cases hw : ∀ a ∈ w.runs[c]?, a.wait = none
  · rw [answer_reply_idleC _ _ _ _ _ _ hw, answer_reply_idleC]
    · exact .pure ⟨rfl, rfl, h⟩
    · intro a ha
      rw [wipe_get, Option.mem_def, Option.map_eq_some_iff] at ha
      obtain ⟨b, hb, rfl⟩ := ha
      exact hw b hb
  push Not at hw
  obtain ⟨a, ha, hw⟩ := hw
  obtain ⟨⟨e, k⟩, hw⟩ := Option.ne_none_iff_exists'.1 hw
  rw [answer_replyC _ _ _ _ _ _ ha hw, answer_replyC (a := a.wipe) _ _ _ _ _ _ (by rw [wipe_get, ha]; rfl) hw]
  have hk := h a (List.mem_of_getElem? ha) _ hw
  dsimp only at hk
  refine .ite (by simp only [World.Admits, World.wipe, List.length_map]; rfl) (fun _ => ?_)
    fun _ => .pure ⟨rfl, (wiped_drop h).1, (wiped_drop h).2⟩
  refine Paired.bind (S := Wiped) (.ite Iff.rfl (fun _ => ?_) fun _ => .pure ⟨rfl, rfl, h⟩) ?_
  · exact fun u u' hu g g' hg => paired_fourC hU h _ u u' hu g g' fun b b' t t' hb => hg b b' t t' hb.1
  · rintro ⟨g, v'⟩ ⟨g', v⟩ ⟨e1, e2, hv⟩
    dsimp only at e1 e2 hv
    subst e1 e2
    have h1 : v.wipe.heard (realC (F := F) ρ) a.wipe e r off = (v.heard (watchedC (F := F) ρ S π) a e r off).wipe := by
      simp only [World.heard, Run.wipe, realC, Moulin.Engine.realC]; congr 1; exact ite_self _
    have h2 : v.wipe.got (realC (F := F) ρ) a.wipe e r held off g =
        { v.got (watchedC (F := F) ρ S π) a e r held off g with rest := none } := by
      simp only [World.got, h1]; rfl
    simp only [h1, h2, hk.1]
    exact paired_settleC hv (hk.2 _)
theorem paired_answerC (hU : Alike H event C) (h : w.Deafs) (x : Move F) : Paired H C Wiped
    (Moulin.Engine.answerC ρ s (realC (F := F) ρ) x w.wipe) (Moulin.Engine.answerC ρ s (watchedC ρ S π) x w) := by
  cases x with
  | base x =>
    rw [answerC_base, answerC_base, Moulin.Engine.answer, Moulin.Engine.answer]
    refine .ite Iff.rfl (fun hx => (hU.outer x hx).map ?_) fun _ => .pure ⟨rfl, rfl, h⟩
    exact fun _ _ e => ⟨congrArg some e, rfl, h⟩
  | start j t => exact paired_startC h j t
  | reply c r held off => exact paired_replyC hU h r held off
  | look => exact .pure ⟨by simp [World.wipe, Run.wipe], rfl, h⟩
  | coin e d =>
    rw [answerC_coin, answerC_coin, Moulin.Engine.answer, Moulin.Engine.answer]
    refine .ite Iff.rfl (fun _ => .ite Iff.rfl (fun _ => (paired_fourC hU h d).map ?_) fun _ => .pure ⟨rfl, rfl, h⟩)
      fun _ => .pure ⟨rfl, rfl, h⟩
    exact fun _ _ e' => ⟨congrArg (fun g => some (w.coin e d, g)) e'.1.1, e'.1.2⟩
  | audit c =>
    simp only [Moulin.Engine.answerC, Moulin.Engine.answer, wipe_get]
    refine .pure ?_
    cases w.runs[c]? with
    | none => exact ⟨rfl, rfl, h⟩
    | some a =>
      by_cases hk : a.kept.isNone
      · simpa [Option.filter, hk, show a.wipe.kept = a.kept from rfl] using ⟨rfl, (wiped_drop h).1, (wiped_drop h).2⟩
      · simpa [Option.filter, hk, show a.wipe.kept = a.kept from rfl] using ⟨rfl, rfl, h⟩
  | pass c v =>
    simp only [Moulin.Engine.answerC, Moulin.Engine.answer, wipe_get]
    cases w.runs[c]? with
    | none => exact .pure ⟨rfl, rfl, h⟩
    | some a =>
      refine .ite Iff.rfl (fun _ => Paired.map (S := Eq) ?_ ?_) fun _ => .pure ⟨rfl, rfl, h⟩
      · simp only [watched_gateC, realC, Moulin.Engine.realC, entry_wipe]
        cases w.entry ρ noStr a with
        | none => exact .pure rfl
        | some e => exact hU.enter v e
      · rintro r _ rfl
        refine ⟨rfl, ?_⟩
        dsimp only
        split_ifs
        exacts [⟨rfl, h⟩, ⟨rfl, h⟩]
theorem paired_onC (hU : Alike H event C) (h : w.Deafs) (x : Move F) : Paired H C Wiped
    (answerC ρ S (realC (F := F) ρ) x w.wipe) (answerC ρ S (watchedC ρ S π) x w) := by
  by_cases hp : Peeks w x
  · cases x with
    | coin e d =>
      rw [answer_earlyC _ _ _ hp, answer_earlyC _ _ _ (show Early w.wipe e d from hp)]
      exact .pure ⟨rfl, rfl, h⟩
    | _ => exact hp.elim
  · rw [answer_lateC _ _ _ hp, answer_lateC _ _ _ (show ¬ Peeks w.wipe x by cases x <;> exact hp)]
    exact paired_answerC hU h x
end MoulinUnaided.Engine.Shared
