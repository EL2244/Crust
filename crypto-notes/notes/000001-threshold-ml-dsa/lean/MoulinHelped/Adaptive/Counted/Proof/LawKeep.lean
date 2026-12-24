import MoulinHelped.Adaptive.Counted.Proof.LawKeepShort
import MoulinHelped.Adaptive.Static.Proof.Packed.UpAfter
/-! # Each move keeps the families of runs -/
noncomputable section
namespace MoulinHelped.Adaptive.Stored
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority Lines
variable {G : Setup} {α β : Type} {z : Stand G} {y : Side G} {F : Finset (Party G)} {w W : World G} {S : Spoke G} {e : ℕ → List (Broadcast G)}
  {s : State G} {a b : PrepRun G} {c : ℕ}

namespace Lines
theorem kept_set (ha : w.runs[c]? = some a) (r : a.result.isSome → b.result.isSome) (e : W.runs = w.runs.set c b) (e' : w.committed <+: W.committed) :
    Kept w W := by
  refine ⟨fun i x u v => ?_, e'⟩
  rw [e]
  by_cases n : c = i
  · subst n
    cases ha.symm.trans u
    exact ⟨b, List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1, r v⟩
  · exact ⟨x, (List.getElem?_set_ne n).trans u, v⟩
/-- A step that leaves the state after the commit point as it is. -/
theorem after {P : β × State G → Prop} {p : Over G α} {f : α → StateT (State G) (Over G) β} (h : ∀ a, Sure P (f a s)) :
    Sure P ((((fun s => (·, s) <$> p : StateT (State G) (Over G) α)) >>= f) s) :=
  Sure.bind (p := fun r => r.2 = s) ((Sure.any p).map fun _ _ => rfl) fun (a, _) q => by cases q; exact h a
variable [Bad]
/-- Run c, which is a, waits for a reply, and b is the run once it has taken one. -/
theorem line_pass (I : SessionId G) (h : At F w s S e) (ha : w.runs[c]? = some a) (open' : a.result = none) (up : b.party ∉ F)
    (seat : b.transcript.task.Ok ∧ b.party ∈ b.transcript.task.parties ∪ b.transcript.task.receivers)
    (nonce : ∃ r ∈ b.transcript.past.getLast?, r.nonces b.party = .inl c) (hW : W.runs = w.runs ∧ W.committed = w.committed) (q) :
    Sure (fun r => ∃ e, At F r.1.2 r.2 S e) (W.settle (around I) c b q s) := by
  have set {b' : PrepRun G} {W' : World G} (x : W'.runs = W.runs.set c b') (x' : w.committed <+: W'.committed) : At F W' s S e :=
    h.kept (kept_set ha (by rw [open']; nofun) (hW.1 ▸ x) x')
  cases q with
  | send _ _ => exact .pure ⟨e, set rfl (hW.2 ▸ List.prefix_rfl)⟩
  | fail => exact .pure ⟨e, set rfl (hW.2 ▸ List.prefix_rfl)⟩
  | ask x _ => exact x.elim
  | done κ =>
    obtain ⟨r, last, nonce⟩ := nonce
    have ne : b.transcript.past ≠ [] := fun q => by rw [q] at last; cases last
    have first : b.transcript.afterCommit.past.getLast? = some r := (Transcript.after_last fun _ => List.length_pos_iff.2 ne).trans last
    obtain ⟨J, hJ⟩ : ∃ J, ({ b with result := some κ } : PrepRun G).transcript.sid = some J := ⟨_, by rw [Transcript.sid, last]; rfl⟩
    have task : J.1 = b.transcript.task := by obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hJ; rfl
    have enter (W' : World G) (x : W'.runs = W.runs.set c { b with result := some κ }) (x' : w.committed <+: W'.committed)
        (m : J ∈ W'.committed.map (·.1)) : Sure (fun r => ∃ e, At F r.1.2 r.2 S e)
          (((·, W') <$> (around I).enter (W'.entryAt J { b with result := some κ } κ)) s) := by
      have place := List.getElem?_idxOf m
      rw [List.getElem?_map, Option.map_eq_some_iff] at place
      obtain ⟨v, place, rfl⟩ := place
      refine Sure.bind (p := fun r => ∃ e, At F W' r.2 S e) (Sure.bind (p := fun E : Entry G => ∃ o, E = { W'.entryAt v.1 { b with result := some κ } κ with out := o })
        ?_ ?_) fun _ u => .pure u
      · refine (Sure.any _).bind ?_
        rintro (_ | _) -; · exact .pure ⟨_, rfl⟩
        refine (Sure.any _).bind ?_
        rintro (_ | _) - <;> exact .pure ⟨_, rfl⟩
      rintro _ ⟨o, rfl⟩
      refine line_enter _ (set x x') up ⟨⟨r, first, c, nonce, _, x ▸ List.getElem?_set_self (hW.1 ▸ (List.getElem?_eq_some_iff.1 ha).1), rfl⟩,
        v, place, task ▸ Transcript.after_t _, task ▸ seat⟩ fun c' x u k => ?_
      obtain ⟨⟨r', p, c', n, a', ha', res⟩, -⟩ := h.came c' x u
      cases p.symm.trans (k.2.trans first)
      cases n.symm.trans (k.1 ▸ nonce)
      cases ha.symm.trans ha'
      rw [open'] at res; cases res
    rw [settle_done, pass_eq (h := hJ), World.firstAt]
    split_ifs with m
    · rw [pure_bind]
      obtain ⟨v, m, o⟩ := List.lookup_isSome_iff.1 m
      exact enter _ rfl (hW.2 ▸ List.prefix_rfl) (List.mem_map.2 ⟨v, m, (beq_iff_eq.1 o).symm⟩)
    · rw [bind_map_left]; exact after fun _ => enter _ rfl (hW.2 ▸ List.prefix_append ..) (by simp)
theorem line_heard (I : SessionId G) (t : w.TidyF Task.plan) (idle : w.Idle) (h : At G.corrupt w s S e) (c r p) :
    Sure (fun r => ∃ e, At G.corrupt r.1.2 r.2 S e) (Adaptive.answer Task.plan (around I) (.reply c r p) w s) := by
  rcases hh : w.hears c r p with _ | (x | q)
  · rw [answer_reply_none _ _ w hh]; exact .pure ⟨e, h⟩
  · obtain ⟨a, ha⟩ := hears_inl hh
    rw [answer_reply_word _ _ w ha hh]; exact .pure ⟨e, h.kept (kept_set (b := { a with wait := none }) ha id rfl List.prefix_rfl)⟩
  obtain ⟨a, ha, take, new⟩ := hears_inr.1 hh
  obtain ⟨k, -, -, hk, -⟩ := take_inr.1 take
  have fine := t.runs c a ha
  have res : a.result = none := Option.eq_none_iff_forall_not_mem.2 fun κ m => let ⟨_, x⟩ := fine.wait k hk; nomatch x.symm.trans ((fine.kept κ).1 m)
  have nonce : ∃ x ∈ (r :: a.transcript.past).getLast?, x.nonces a.party = .inl c := by
    rcases u : a.transcript.past with _ | ⟨x, l⟩
    · exact ⟨r, rfl, (new (by rw [u]; rfl)).1⟩
    · exact ⟨_, List.getLast?_cons_cons.trans (List.getLast?_eq_some_getLast (List.cons_ne_nil x l)),
        (fine.nonce _ (by rw [u]; exact List.getLast?_eq_some_getLast _)).1⟩
  have rest (W : World G) (hW : W.runs = w.runs ∧ W.committed = w.committed) : Sure (fun r => ∃ e, At G.corrupt r.1.2 r.2 S e)
      (((if Draws a then (around I).dither W (took a r) else pure a.own.2) >>= fun v => W.settle (around I) c (heard a r p v) q) s) := by
    have go (v) := line_pass (b := heard a r p v) I h ha res (fun m => nomatch hk.symm.trans (idle a (List.mem_of_getElem? ha) m)) fine.task nonce hW q
    split_ifs
    · exact after go
    · rw [pure_bind]; exact go _
  rw [answer_reply _ _ w ha hh, World.drawn]
  split
  · split
    · rw [pure_bind]; exact rest _ ⟨rfl, rfl⟩
    · rw [bind_map_left]; exact after fun _ => rest _ ⟨rfl, rfl⟩
  · rw [pure_bind]; exact rest _ ⟨rfl, rfl⟩
end Lines

theorem kept (t : z.Tidy) (h : Lined z y.spoke) (x : Move G) : Sure (fun r => Lined r.2.1 r.2.2.spoke) (answer (.move x) (z, y)) := by
  let _ := Bad.of z.fallen
  obtain ⟨⟨e, g⟩, nd⟩ := id h
  have plain (I) (x : Move G) (u : Sure (fun r => ∃ e, At z.fallen r.1.2 r.2 y.spoke e) (Adaptive.answer Task.plan (around I) x z.w z.s)) :
      Sure (fun r => Lined r.2.1 r.2.2.spoke) ((fun r => (r.1, r.2, y)) <$>
        (fun r => (r.1, { z with w := r.2.1, s := r.2.2 })) <$> host (around I) x (z.w, z.s)) :=
    ((u.map (q' := fun r : _ × GameState G => ∃ e, At z.fallen r.2.1 r.2.2 y.spoke e) fun _ => id).map
      (q' := fun r : _ × Stand G => Lined r.2 y.spoke) fun _ u => ⟨u, nd⟩).map fun _ => id
  have late (I) (x : OnlineMove G) (u : Sure (fun r => At z.fallen z.w r.2 y.spoke e) (State.answer hooks x z.s)) := plain I (.online x)
    (u.bind fun _ u => .pure ⟨e, u⟩)
  match x with
  | .start j t =>
    refine Sure.map (p := fun r => Lined r.2 y.spoke) (Sure.map (p := fun r => ∃ e, At z.fallen r.1.2 r.2 y.spoke e) ?_ fun _ u => ⟨u, nd⟩) fun _ => id
    rw [begin_eq]
    refine Sure.pure (m := Over G) ⟨e, g.kept ?_⟩
    dsimp only
    split_ifs
    exacts [⟨fun c b u v => ⟨b, (List.getElem?_append_left (List.getElem?_eq_some_iff.1 u).1).trans u, v⟩, List.prefix_rfl⟩,
      ⟨fun c b u v => ⟨b, u, v⟩, List.prefix_rfl⟩]
  | .online (.sign c ts msg) =>
    exact ((line_open g c ts msg).map (q' := fun r : _ × Stand G => Lined r.2 y.spoke) fun _ u => ⟨u, nd⟩).map fun _ => id
  | .online (.fastSign c ts msg x) => exact (line_four (l := (z.links, y)) h c ts msg x).map fun _ => id
  | .online (.fastNext c r x) => exact (line_reply (l := (z.links, y)) h c r x).map fun _ => id
  | .reply c r p => exact plain _ (.reply c r (z.names c p)) (by simpa only [corrupt_of] using line_heard _ t.tidy t.idle (by rwa [corrupt_of]) c r _)
  | .abort c =>
    refine plain _ (.abort c) ?_
    rw [answer_stop]
    rcases ha : z.w.runs[c]? with _ | a
    exacts [.pure ⟨e, g⟩, .pure ⟨e, g.kept (kept_set (b := { a with wait := none }) ha id rfl List.prefix_rfl)⟩]
  | .look => exact plain _ .look (.pure ⟨e, g⟩)
  | .online (.ora q) => exact late _ (.ora q) ((Sure.any _).map fun _ _ => g)
  | .online (.next c r p) => exact late _ (.next c r p) (line_next g c r p)
  | .online .look => exact late _ .look (.pure g)
  | .online (.peek c r) =>
    refine late _ (.peek c r) ?_
    simp only [State.answer]
    split
    exacts [(Sure.any _).map fun _ _ => g, .pure g]
theorem sim_tidy (t : z.Tidy) (x : Act G) (n : Notes G) : Sure (fun r => r.2.1.Tidy) (Sim.answer ∅ x (z, n)) := by
  cases x with
  | move x => exact ((z.move_steps _ _ _ x).run _).map fun _ s => t.step s
  | fall j =>
    simp only [Sim.answer, notMem_empty, if_false]
    split_ifs with may
    · obtain ⟨t', e⟩ := Stand.Tidy.patches (D := z.fallen ∪ ∅) (j := j) (List.range z.w.committed.length) (z, n) t
      refine ((Stand.patchRounds_sure _ _).run _).map fun y ⟨l, e'⟩ => Stand.Tidy.without ?_ ?_
      · rw [e']; exact ⟨t'.nodup, t'.bears, t'.tidy, t'.idle⟩
      · rw [e', Stand.May, Stand.fallen, e]; exact may
    · exact .pure t
end MoulinHelped.Adaptive.Stored
