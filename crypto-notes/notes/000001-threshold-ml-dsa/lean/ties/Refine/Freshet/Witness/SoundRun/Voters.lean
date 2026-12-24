import Refine.Freshet.Witness.SoundRun
import Refine.Freshet.Proof.Carry.Hidden.Sane
import Refine.Freshet.Proof.Carry.Stays
/-! # Votes come from voters, and the marks of a win from their moves -/
noncomputable section
namespace Refine.Freshet.Whole
open Aeneas Aeneas.Std Result Common Rust freshet Spec Prepare Classical Function
open Refine.Nilas.Code (value)
open _root_.RangeKeys (leaves_bind leaves_true leaves_map leaves_serve_inv)

variable [Lock] {Y : Setting}
/-- Each vote, on a message or plain, comes from an honest party that has a voter. -/
def Voted (s : State Y) : Prop := ∀ i ∈ s.votes.map (·.2.1) ++ s.plains.map (·.2.1), i ∉ Y.C ∧ ∃ κ τ h, s.hall.proc κ i = .voter τ h
theorem closes_voted (g T a k) (s : State Y) (κ l c R p') (r) (hl : l ∉ Y.C) (h : Voted s)
    (hp : ∀ τ h, s.hall.enter Proc.read .idle .gone κ l c = .voter τ h → ∃ h, p' = .voter τ h) :
    Leaves (fun u => Voted u.2) (closes g T a k s κ l c R (s.hall.enter Proc.read .idle .gone κ l c) p' r) := by
  have old : ∀ i ∈ s.votes.map (·.2.1) ++ s.plains.map (·.2.1), i ∉ Y.C ∧ ∃ κ' τ h, (s.hall.leave Proc.read .gone κ l p' c).proc κ' i = .voter τ h :=
    fun i hi => let ⟨h1, κ', _, _, h2⟩ := h i hi; ⟨h1, κ', _, leave_voter h2 hp⟩
  have new : (∃ τ h, (s.hall.enter Proc.read .idle .gone κ l c).read = .voter τ h) → s.hall.enter Proc.read .idle .gone κ l c = s.hall.proc κ l →
      ∀ i, i = l ∨ i ∈ s.votes.map (·.2.1) ++ s.plains.map (·.2.1) → i ∉ Y.C ∧ ∃ κ' τ h, (s.hall.leave Proc.read .gone κ l p' c).proc κ' i = .voter τ h := by
    rintro ⟨τ, h, e⟩ en i (rfl | hi)
    · rw [en] at e
      cases d : s.hall.proc κ i <;> rw [d] at e <;> cases e
      exact ⟨hl, κ, _, leave_voter d hp⟩
    · exact old i hi
  unfold closes
  dsimp only
  split_ifs
  swap
  · exact h
  refine leaves_bind (leaves_true _) fun y _ => ?_
  show Voted _
  generalize (s.hall.enter Proc.read .idle .gone κ l c).read = x at new
  generalize p'.read = x'
  split <;> try exact old
  iterate 2 exact fun i hi => new ⟨_, _, rfl⟩ rfl i (List.mem_cons.1 hi)
  refine fun i hi => new ⟨_, _, rfl⟩ rfl i ?_
  simp only [List.map_append, List.mem_append, List.map_map, List.mem_map, Function.comp_def] at hi ⊢
  rcases hi with hi | ⟨_, _, e⟩ | hi
  exacts [.inr (.inl hi), .inl e.symm, .inr (.inr hi)]
theorem host_voted (T a k) : ∀ (x : Move Y) (s : State Y), Voted s → Leaves (fun u => Voted u.2) (host T a k x s) :=
  host_keeps T a k (fun _ _ _ _ _ _ h => h) fun g s κ l c R p' r hl h hp => closes_voted g T a k s κ l c R p' r hl h hp
/-- A party is fooled only at a finalize vote, each finalize vote under a key is a vote, and nothing is found without a guess. -/
def Marked (s : State Y) : Prop := (s.fooled ∨ s.finals ≠ [] → ∃ e ∈ s.votes, e.2.2.1 = true) ∧ (s.found → s.tried ≠ [])
theorem host_marked (T a k) (x : Move Y) (s : State Y) (h : Marked s) : Leaves (fun u => Marked u.2) (host T a k x s) := by
  cases x with
  | enrol keys =>
    show Marked _
    split
    · split <;> exact h
    · exact h
  | sign i m => rw [host]; split; exacts [leaves_map _ fun _ => h, h]
  | guess x => exact ⟨h.1, fun _ => nofun⟩
  | ask κ l c =>
    refine Hid.host_ask (fun _ _ => h) fun g R p' r said _ => ?_
    intro p
    unfold Frame.closed; dsimp only
    split <;> try exact h
    · exact ⟨h.1, fun c => c.elim h.2 fun ⟨_, c, _⟩ => List.ne_nil_of_mem c⟩
    · exact ⟨fun _ => ⟨_, List.mem_cons_self, rfl⟩, h.2⟩
    · exact ⟨fun c => (h.1 c).imp fun _ d => ⟨List.mem_cons_of_mem _ d.1, d.2⟩, h.2⟩
  | _ => exact h
end Refine.Freshet.Whole

namespace Refine.Freshet.Whole.Trio
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Prepare Classical Function
open Refine.RangeKeys.Spec (zeros)
open Refine.RangeKeys.Witness (Reach reach_pure update_all)
open _root_.RangeKeys (leaves_serve_inv)
variable [Lock] {grp : prepare.shape.Group} {L : List (String × Bytes)} {s : State trio} {l : Fin 4}

omit [Lock] in
theorem reach_leaves {α : Type} {P : α → Prop} {p : Play α} {v} (h : Reach p v) : Leaves P p → P v := by
  induction h with
  | ret a => exact id
  | draw b _ _ ih => exact fun h => ih (h b)
theorem marked (h : Leads .start s) : Marked s := let ⟨_, run⟩ := h
  reach_leaves (P := fun u => Marked u.2) (run [] _ (reach_pure _)) (leaves_serve_inv (host_marked T0 a0 k0) _ ⟨by simp [State.start], False.elim⟩)
/-- While no honest party has a voter, nobody has voted. -/
theorem silent (h : Leads .start s) (none : ∀ l ≠ 3, ∀ τ u, X s l ≠ .voter τ u) : s.votes = [] ∧ s.plains = [] := by
  obtain ⟨_, run⟩ := h
  have v : Voted s := reach_leaves (P := fun u => Voted u.2) (run [] _ (reach_pure _)) (leaves_serve_inv (host_voted T0 a0 k0) _ fun _ c => (List.not_mem_nil c).elim)
  rw [← List.map_eq_nil_iff (f := (·.2.1)), ← List.map_eq_nil_iff (l := s.plains) (f := (·.2.1)), ← List.append_eq_nil_iff]
  refine List.eq_nil_iff_forall_not_mem.2 fun i hi => ?_
  obtain ⟨h1, κ, τ, u, h2⟩ := v i hi
  exact none _ (honest h1) _ _ (by rw [X, show κ0 = κ from Subsingleton.elim (α := Fin 1) _ _, h2]; rfl)
/-- With no vote and no guess, nobody is fooled, nobody voted twice and nothing is found. -/
theorem unmarked (h : Leads .start s) (v : s.votes = []) (t : s.tried = []) : ¬ s.fooled ∧ ¬ s.Twice ∧ ¬ s.found :=
  ⟨fun c => let ⟨_, e, _⟩ := (marked h).1 (.inl c); List.not_mem_nil (v ▸ e), fun ⟨_, _, _, _, e, _⟩ => List.not_mem_nil (v ▸ e), fun c => (marked h).2 c t⟩
/-- Only the process of l changes, and the votes v are added. -/
def Moved (l : Fin 4) (s s' : State trio) (v : List (Fin trio.U × Fin 4 × Bool × Bytes)) : Prop :=
  (∀ j ≠ l, X s' j = X s j) ∧ s'.votes = v ++ s.votes ∧ s'.plains = s.plains
theorem Moved.put {s' : State trio} {p v} (h : s'.hall = s.hall.put κ0 l p) (e : s'.votes = v ++ s.votes) (e' : s'.plains = s.plains) : Moved l s s' v :=
  ⟨fun j hj => by simp only [X, h, Hall.put, update_self, update_of_ne hj], e, e'⟩
/-- A vouch leaves a voter, is noted, and adds no vote. -/
theorem vouch_step (G : Given grp L) (b : Base grp L s) (hl : l ≠ 3) {x} (hx : X s l = .opened x) (k : Ready (l.val + 1) x) :
    ∃ s' τ h, Leads s s' ∧ Base grp L s' ∧ X s' l = .voter τ h ∧ Voter τ h ∧ h.first[0]! = zeros 64 ∧ Moved l s s' [] ∧
      τ.tab ++ τ.terms.bytes ∈ s'.vouched := by
  obtain ⟨req, hv, -⟩ := small G.wide (zeros 876) (by simp)
  obtain ⟨y, hh, e, e', f, f'⟩ := vouch0 k (among hl)
  let none : Refine.RangeKeys.Strings := .from [] (by simp)
  have nil : none.val = [] := Slice.from_val ..
  obtain ⟨p', r, e1, good, go⟩ := host_step G.wide G.group b.group hl (c := .vouch req none) (by rw [Ask.Fits, nil]; nofun)
    (fun x => for_loud b.still b.streams b.pads _ _ x _) (p := s.hall.proc κ0 l) rfl (b.good l)
    (fun z c => by cases hx.symm.trans c) (fun z c => by cases hx.symm.trans c; rw [k.session]; rfl)
  have hx' : (s.hall.proc κ0 l).read = .opened x := hx
  rw [hx'] at e1
  simp only [step, hv, nil, owned, List.map_nil, e, e', next, Bind.bind, Except.bind, Functor.map, Except.map] at e1
  have e2 := (Prod.mk.inj e1).1.symm
  let s' : State trio := { s with
    hall := s.hall.put κ0 l p', vouched := (y.table.tab ++ y.table.terms.bytes) :: s.vouched
    sound := (s.sound ∧ Genuine g0 (s.notes κ0) l (.opened x) (.vouch req none) ∧ Apart (s.notes κ0) ∧ True) ∧ Sole s κ0 y.table }
  obtain ⟨z, hz⟩ := reach_signed (l := l) r fun z => (((z, .none), s') : (Move.ask (Y := trio) κ0 l (.vouch req none)).Reply × State trio)
  have pr : s'.hall.proc κ0 = update (s.hall.proc κ0) l p' := by simp only [s', Hall.put, update_self]
  refine ⟨s', _, _, .one (go ((z, .none), s') ?_), { b with
    sound := ⟨⟨b.sound, (fun j _ _ c => by rw [nil] at c; cases c), fun j j' u hu u' hu' => G.spread u (b.fine j hu) u' (b.fine j' hu'), trivial⟩,
      fun _ c => (c (Subsingleton.elim ..)).elim⟩
    good := by rw [pr]; exact update_all (P := Proc.Good g0) b.good good }, by rw [X, pr, update_self, e2], f, f', .put rfl rfl rfl, List.mem_cons_self⟩
  unfold closes
  rw [hx', e2]
  simp only [Hall.Admits, not_true, if_false, Notes.after, update_eq_self]
  exact hz

/-- A notarize vote that the holding gives is noted. -/
theorem casts {τ h h'} (G : Given grp L) (b : Base grp L s) (hl : l ≠ 3) {M : Slice U8} (hc : M.val.length < 2 ^ 60) (hx : X s l = .voter τ h) {v}
    (e : h.notarize loud τ (bytes M.val) = .ok (v, h')) :
    ∃ s', Leads s s' ∧ Base grp L s' ∧ X s' l = .voter τ h' ∧ Moved l s s' [(κ0, l, false, bytes M.val)] := by
  obtain ⟨p', r, e1, good, go⟩ := host_step G.wide G.group b.group hl (c := .notarize M) hc (fun x => for_loud b.still b.streams b.pads _ _ x _)
    (p := s.hall.proc κ0 l) rfl (b.good l) (fun z c => by cases hx.symm.trans c) fun z c => by cases hx.symm.trans c
  have hx' : (s.hall.proc κ0 l).read = .voter τ h := hx
  rw [hx'] at e1
  simp only [step, e, next] at e1
  obtain ⟨e2, rfl⟩ := Prod.mk.inj e1
  let s' : State trio := { s with
    hall := s.hall.put κ0 l p', sound := s.sound ∧ True ∧ Apart (s.notes κ0) ∧ True, votes := (κ0, l, false, bytes M.val) :: s.votes }
  obtain ⟨y, hy⟩ := reach_signed (l := l) (some (.ok ([v], some (stringOf g0 (l.val + 1) (statement τ.tab (v.take 32) (bytes M.val)))))) fun y =>
    (((y, none), s') : (Move.ask (Y := trio) κ0 l (.notarize M)).Reply × State trio)
  have pr : s'.hall.proc κ0 = update (s.hall.proc κ0) l p' := by simp only [s', Hall.put, update_self]
  refine ⟨s', .one (go ((y, none), s') ?_), { b with
    sound := ⟨b.sound, trivial, fun j j' u hu u' hu' => G.spread u (b.fine j hu) u' (b.fine j' hu'), trivial⟩
    good := by rw [pr]; exact update_all (P := Proc.Good g0) b.good good }, by rw [X, pr, update_self, e2], .put rfl rfl rfl⟩
  unfold closes
  rw [hx']
  simp only [Hall.Admits, not_true, if_false, Notes.after, update_eq_self]
  exact hy
/-- A finalize vote is noted under its key. -/
theorem seals (G : Given grp L) (b : Base grp L s) (hl : l ≠ 3) {τ h} (hx : X s l = .voter τ h) (k : Voter τ h) :
    ∃ s', Leads s s' ∧ Base grp L s' ∧ Moved l s s' [(κ0, l, true, M0)] ∧ (s'.fooled ↔ s.fooled ∨ s.Few κ0 false M0) ∧
      s'.finals = (l, τ.terms.keyFor (trio.view M0), M0) :: s.finals := by
  obtain ⟨M, hM, fit⟩ := small G.wide M0 (by simp [M0])
  obtain ⟨c, hc, -⟩ := small G.wide claim0 (by simp [claim0, listHead])
  obtain ⟨y, e⟩ := finalize0 k
  obtain ⟨p', r, e1, good, go⟩ := host_step G.wide G.group b.group hl (c := .finalize M c) fit (fun x => for_loud b.still b.streams b.pads _ _ x _)
    (p := s.hall.proc κ0 l) rfl (b.good l) (fun z c => by cases hx.symm.trans c) fun z c => by cases hx.symm.trans c
  have hx' : (s.hall.proc κ0 l).read = .voter τ h := hx
  rw [hx'] at e1
  simp only [step, hM, hc, e, next] at e1
  obtain ⟨-, rfl⟩ := Prod.mk.inj e1
  let s' : State trio := { s with
    hall := s.hall.put κ0 l p', sound := s.sound ∧ True ∧ Apart (s.notes κ0) ∧ True, votes := (κ0, l, true, M0) :: s.votes
    finals := (l, τ.terms.keyFor (trio.view M0), M0) :: s.finals, fooled := s.fooled ∨ s.Few κ0 false M0 }
  have pr : s'.hall.proc κ0 = update (s.hall.proc κ0) l p' := by simp only [s', Hall.put, update_self]
  obtain ⟨z, hz⟩ := reach_signed (l := l) (some (.ok ([y.1], none))) fun z => (((z, none), s') : (Move.ask (Y := trio) κ0 l (.finalize M c)).Reply × State trio)
  refine ⟨s', .one (go ((z, none), s') ?_), { b with
    sound := ⟨b.sound, trivial, fun j j' u hu u' hu' => G.spread u (b.fine j hu) u' (b.fine j' hu'), trivial⟩
    good := by rw [pr]; exact update_all (P := Proc.Good g0) b.good good }, .put rfl rfl rfl, .rfl, rfl⟩
  unfold closes
  rw [hx']
  simp only [Hall.Admits, not_true, if_false, Notes.after, update_eq_self, hM]
  exact hz

end Refine.Freshet.Whole.Trio
