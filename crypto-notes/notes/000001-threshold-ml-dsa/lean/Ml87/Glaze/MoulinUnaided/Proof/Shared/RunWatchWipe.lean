import Ml87.Glaze.Moulin.Proof.Engine.RunWatchWipe
import Ml87.Glaze.MoulinUnaided.Proof.Shared.Plan
-- A copy of `MoulinUnaided.Proof.Shared.RunWatchWipe`, cut to what is used here, with no constant changed.
open _root_.Common Common.Coin Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Shared
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G} {α : Type} {H : Bytes → Out} {U : Upper F} {ρ : Rules G} {s : Crs G}
  {S : Moulin.Engine.Task G → Crs G} {π : Moulin.Engine.Task G → Trapdoor G} {event : α → U.σ → Prop}
variable (ρ S π) in
def watched : Mode F := { hybrid ρ S π 0 with stops := fun _ _ => False }
theorem watched_exact (c : ℕ) : (watched (F := F) ρ S π).exact c = false := by simp [watched, hybrid]
theorem watched_gate : (watched (F := F) ρ S π).pass = (real ρ).pass := by
  funext w c a; simp [watched, hybrid]
variable {w : World G} {a : Run G} {c : ℕ}
theorem wiped_after (h : w.Deafs) {p : PartyProg G (Option (Kept G))} (hp : Deaf p) {y} (hy : Next p y) :
    Wiped (w.wipe.after (real (F := F) ρ) c a.wipe y) (w.after (watched (F := F) ρ S π) c a y) := by
  obtain (_ | kept) | ⟨m, k⟩ := y
  · exact ⟨rfl, by simp [World.after, World.wipe, List.map_set, Run.wipe], h.set _ (by simp)⟩
  · refine ⟨by simp [World.after, real, Moulin.Engine.real, watched], ?_, ?_⟩
    · simp [World.after, real, Moulin.Engine.real, watched, World.wipe, List.map_set, Run.wipe]
    · have : ¬ (watched (F := F) ρ S π).stops a kept := id
      simp only [World.after, if_neg this]; exact h.set _ (by simp)
  · refine ⟨rfl, by simp only [World.after, World.wipe, List.map_set]; rfl, h.set _ ?_⟩
    rintro _ ⟨⟩; exact hp.next hy
variable (H event) in
structure Alike (C : U.σ → U.σ → Prop) : Prop where
  refl : ∀ u, C u u
  event : ∀ f u u', C u u' → event f u → event f u'
  outer : ∀ x, F.outer x → Paired H C Eq (Coin.call (Top.base x)) (Coin.call (Top.base x))
  enter : ∀ v e, Paired H C Eq (Coin.call (Top.enter v e)) (Coin.call (Top.enter v e))
  toss : ∀ r v v', Paired H C Eq (inTop F (F.box none (.toss r v))) (inTop F (F.box none (.toss r v')))
theorem alike_of_lawful {base coins takes lay} (hU : IdealRules H U base coins takes lay)
    (he : ∀ f w c, event f (coins w c) ↔ event f w) : Alike H event (Recoined base coins) :=
  ⟨fun u => ⟨_, (hU.set u []).2.2.1.symm, rfl⟩, by rintro f u _ ⟨c, rfl, -⟩; exact (he f u c).2, fun _ => .outer hU,
    Paired.enter hU, Paired.toss hU⟩
variable {C : U.σ → U.σ → Prop}
theorem paired_settle (h : w.Deafs) {p : Steps G (Kept G)} (hp : Deaf p.run) : Paired H C Wiped
    (w.wipe.settle (real (F := F) ρ) c a.wipe p) (w.settle (watched ρ S π) c a p) := by
  rw [settle_eq, settle_eq, watched_exact, Bool.and_false, show (real (F := F) ρ).exact c = false from rfl, Bool.and_false]
  exact (Paired.advance false p.run).map fun y y' hy => hy.1 ▸ wiped_after h hp (hy.1 ▸ hy.2)
theorem paired_four (hU : Alike H event C) (h : w.Deafs) (d : Digest G) : Paired H C
    (fun r r' => Wiped r r' ∧ r'.2.runs = w.runs) (w.wipe.four (real (F := F) ρ) d) (w.four (watched ρ S π) d) := by
  unfold World.four
  rw [show w.wipe.fours = w.fours from rfl]
  cases w.fours.lookup d.near with
  | some g => exact .pure ⟨⟨rfl, rfl, h⟩, rfl⟩
  | none => exact (hU.toss _ _ _).map fun g g' hg => hg ▸ ⟨⟨rfl, rfl, h⟩, rfl⟩
theorem deaf_steps (j t x) : Deaf ((watched (F := F) ρ S π).steps ρ s c j t x).run := by
  unfold Mode.steps
  split_ifs
  exacts [deaf_member .., deaf_member .., deaf_newcomer ..]
theorem paired_start (h : w.Deafs) (j t) : Paired H C Wiped
    (Moulin.Engine.answer ρ s (real (F := F) ρ) (.start j t) w.wipe) (Moulin.Engine.answer ρ s (watched ρ S π) (.start j t) w) := by
  by_cases hs : w.Starts ρ j t
  · rw [answer_start _ _ _ hs, answer_start _ _ _ (starts_wipe.2 hs), watched_exact, Bool.and_false,
      show (real (F := F) ρ).exact _ = false from rfl, Bool.and_false, show w.wipe.runs.length = w.runs.length by simp [World.wipe]]
    refine (Paired.advance false _).bind ?_
    rintro (x | _) _ ⟨rfl, -⟩
    · have := paired_settle (H := H) (C := C) (ρ := ρ) (S := S) (π := π) (c := w.runs.length)
        (w := w.push (.fresh j t x)) (a := .fresh j t x) (fun a ha => (List.mem_append.1 ha).elim (h a) (by
          rintro ha _ hp; rw [List.mem_singleton.1 ha] at hp; cases hp)) (deaf_steps (F := F) (ρ := ρ) (s := s) (S := S) (π := π) (c := w.runs.length) j t x)
      rwa [show (w.push (.fresh j t x)).wipe = w.wipe.push (.fresh j t x) by simp [World.wipe, World.push, Run.fresh, Run.wipe]] at this
    · exact .pure ⟨rfl, rfl, h⟩
  · rw [answer_start_not _ _ _ hs, answer_start_not _ _ _ (mt starts_wipe.1 hs)]
    exact .pure ⟨rfl, rfl, h⟩
theorem paired_reply (hU : Alike H event C) (h : w.Deafs) (r held off) : Paired H C Wiped
    (Moulin.Engine.answer ρ s (real (F := F) ρ) (.reply c r held off) w.wipe)
    (Moulin.Engine.answer ρ s (watched ρ S π) (.reply c r held off) w) := by
  by_cases hw : ∀ a ∈ w.runs[c]?, a.wait = none
  · rw [answer_reply_idle _ _ _ _ _ _ hw, answer_reply_idle]
    · exact .pure ⟨rfl, rfl, h⟩
    · intro a ha
      rw [wipe_get, Option.mem_def, Option.map_eq_some_iff] at ha
      obtain ⟨b, hb, rfl⟩ := ha
      exact hw b hb
  push Not at hw
  obtain ⟨a, ha, hw⟩ := hw
  obtain ⟨⟨e, k⟩, hw⟩ := Option.ne_none_iff_exists'.1 hw
  rw [answer_reply _ _ _ _ _ _ ha hw, answer_reply (a := a.wipe) _ _ _ _ _ _ (by rw [wipe_get, ha]; rfl) hw]
  have hk := h a (List.mem_of_getElem? ha) _ hw
  dsimp only at hk
  refine .ite (by simp only [World.Admits, World.wipe, List.length_map]; rfl) (fun _ => ?_)
    fun _ => .pure ⟨rfl, (wiped_drop h).1, (wiped_drop h).2⟩
  refine Paired.bind (S := Wiped) (.ite Iff.rfl (fun _ => ?_) fun _ => .pure ⟨rfl, rfl, h⟩) ?_
  · exact fun u u' hu g g' hg => paired_four hU h _ u u' hu g g' fun b b' t t' hb => hg b b' t t' hb.1
  · rintro ⟨g, v'⟩ ⟨g', v⟩ ⟨e1, e2, hv⟩
    dsimp only at e1 e2 hv
    subst e1 e2
    have h1 : v.wipe.heard (real (F := F) ρ) a.wipe e r off = (v.heard (watched (F := F) ρ S π) a e r off).wipe := by
      simp only [World.heard, Run.wipe, real, Moulin.Engine.real]; congr 1; exact ite_self _
    have h2 : v.wipe.got (real (F := F) ρ) a.wipe e r held off g =
        { v.got (watched (F := F) ρ S π) a e r held off g with rest := none } := by
      simp only [World.got, h1]; rfl
    simp only [h1, h2, hk.1]
    exact paired_settle hv (hk.2 _)
theorem paired_answer (hU : Alike H event C) (h : w.Deafs) (x : Move F) : Paired H C Wiped
    (Moulin.Engine.answer ρ s (real (F := F) ρ) x w.wipe) (Moulin.Engine.answer ρ s (watched ρ S π) x w) := by
  cases x with
  | base x =>
    rw [Moulin.Engine.answer, Moulin.Engine.answer]
    refine .ite Iff.rfl (fun hx => (hU.outer x hx).map ?_) fun _ => .pure ⟨rfl, rfl, h⟩
    exact fun _ _ e => ⟨congrArg some e, rfl, h⟩
  | start j t => exact paired_start h j t
  | reply c r held off => exact paired_reply hU h r held off
  | look => exact .pure ⟨by simp [World.wipe, Run.wipe], rfl, h⟩
  | coin e d =>
    rw [Moulin.Engine.answer, Moulin.Engine.answer]
    refine .ite Iff.rfl (fun _ => .ite Iff.rfl (fun _ => (paired_four hU h d).map ?_) fun _ => .pure ⟨rfl, rfl, h⟩)
      fun _ => .pure ⟨rfl, rfl, h⟩
    exact fun _ _ e' => ⟨congrArg (fun g => some (w.coin e d, g)) e'.1.1, e'.1.2⟩
  | audit c =>
    simp only [Moulin.Engine.answer, wipe_get]
    refine .pure ?_
    cases w.runs[c]? with
    | none => exact ⟨rfl, rfl, h⟩
    | some a =>
      by_cases hk : a.kept.isNone
      · simpa [Option.filter, hk, show a.wipe.kept = a.kept from rfl] using ⟨rfl, (wiped_drop h).1, (wiped_drop h).2⟩
      · simpa [Option.filter, hk, show a.wipe.kept = a.kept from rfl] using ⟨rfl, rfl, h⟩
  | pass c v =>
    simp only [Moulin.Engine.answer, wipe_get]
    cases w.runs[c]? with
    | none => exact .pure ⟨rfl, rfl, h⟩
    | some a =>
      refine .ite Iff.rfl (fun _ => Paired.map (S := Eq) ?_ ?_) fun _ => .pure ⟨rfl, rfl, h⟩
      · simp only [watched_gate, real, Moulin.Engine.real, entry_wipe]
        cases w.entry ρ noStr a with
        | none => exact .pure rfl
        | some e => exact hU.enter v e
      · rintro r _ rfl
        refine ⟨rfl, ?_⟩
        dsimp only
        split_ifs
        exacts [⟨rfl, h⟩, ⟨rfl, h⟩]
theorem paired_on (hU : Alike H event C) (h : w.Deafs) (x : Move F) : Paired H C Wiped
    (answer ρ S (real (F := F) ρ) x w.wipe) (answer ρ S (watched ρ S π) x w) := by
  by_cases hp : Peeks w x
  · cases x with
    | coin e d =>
      rw [answer_early _ _ _ hp, answer_early _ _ _ (show Early w.wipe e d from hp)]
      exact .pure ⟨rfl, rfl, h⟩
    | _ => exact hp.elim
  · rw [answer_late _ _ _ hp, answer_late _ _ _ (show ¬ Peeks w.wipe x by cases x <;> exact hp)]
    exact paired_answer hU h x
end MoulinUnaided.Engine.Shared
