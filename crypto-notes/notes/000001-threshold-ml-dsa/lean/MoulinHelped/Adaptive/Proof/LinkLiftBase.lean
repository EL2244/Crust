import MoulinHelped.Adaptive.Proof.HeldBase
import MoulinHelped.Adaptive.Proof.LinkDefs
/-! # The members of the family on the game's side -/
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
open MoulinMajority
namespace MoulinHelped.Adaptive.Link
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
variable {G : Setup} {g : Oracles} {w w' : World G} {ds : List (Due G)} {h : Held G} {Φ : Fam G} {u : Noise G} {C : Crowd G} {n : ℕ}
  {a : PrepRun G} {κ : PrepResult G} {I : SessionId G} {tk : Task G → Party G → Bool} {j : Party G}

/-- The session with ε added at its first commit. -/
def moved (ε : Party G → OutputShares) (C : Crowd G) : Crowd G := { C with E := fun j => C.E j + fill C.t j 0 (ε j) }
theorem moved_zero (C : Crowd G) : moved 0 C = C := by simp only [moved, Pi.zero_apply, Tags.fill_zero, add_zero]
namespace Fam
theorem gap_congr (e : w'.committed = w.committed) : gap w' Φ u = gap w Φ u := by
  have : Tags.taskAt w' = Tags.taskAt w := funext fun n => by rw [Tags.taskAt, Tags.taskAt, e]
  rw [gap, this]; rfl
theorem held_congr (e : w'.committed = w.committed) : held w' Φ u h = held w Φ u h := by rw [held, gap_congr e]; rfl
theorem world_eq : world w Φ u = { w with committed := (world w Φ u).committed } := rfl
theorem passed_congr (e : w'.committed = w.committed) : (world w' Φ u).committed = (world w Φ u).committed := by
  show w'.committed.mapIdx _ = w.committed.mapIdx _
  rw [e]; rfl
theorem world_congr (e : w'.committed = w.committed) : world w' Φ u = { w' with committed := (world w Φ u).committed } := by
  rw [← passed_congr e]; rfl
theorem rids : (world w Φ u).committed.map (·.1) = w.committed.map (·.1) := Tags.world_rids ..
theorem length : (world w Φ u).committed.length = w.committed.length := Tags.world_length ..
theorem state_eq (s : State G) : (gap w Φ u).state s = { s with runs := s.runs.map (gap w Φ u).run } := by
  have : (s.stored.map fun x => (x.1, x.2.1, x.2.2 + vanishing x.2.1.committee x.1 • (gap w Φ u).recs x.2.1.keyNo)) = s.stored :=
    (List.map_congr_left fun x _ => by show (_, _, x.2.2 + _ • (0 : Vals)) = x; rw [smul_zero, add_zero]).trans (List.map_id _)
  rw [Tags.Gap.state, this]
theorem held_s : (held w Φ u h).s = { h.s with runs := h.s.runs.map (gap w Φ u).run } := state_eq _
theorem share : (held w Φ u h).s.share = h.s.share := by rw [held_s]; rfl
theorem takes : (held w Φ u h).s.takes = h.s.takes := by rw [held_s]; rfl
theorem tags : (held w Φ u h).s.tags = h.s.tags := rfl
theorem due : (world w Φ u).due a κ (held w' Φ u h).s = w.due a κ h.s := by rw [World.due, share]; rfl
theorem crowds (o : w.Owes ds) (n : ℕ) : ((world w Φ u).crowds ds)[n]? = (w.crowds ds)[n]?.map (moved (Φ.pre u n)) := by
  rw [crowds_get, crowds_get]
  rcases e : ds[n]? with _ | D
  · rfl
  obtain ⟨y, hy, -⟩ := o.get e
  simp only [world, Option.map_some, Tags.world_of, Tags.world_get, hy, Option.elim, moved, Due.crowd, Option.some.injEq, Crowd.mk.injEq, true_and,
    Pi.add_apply]
  funext j
  rw [← add_assoc, ← Tags.fill_add, add_zero]; rfl
theorem crowd (o : w.Owes ds) (hC : (w.crowds ds)[n]? = some C) : ((world w Φ u).crowds ds)[n]? = some (moved (Φ.pre u n) C) := by
  rw [crowds o, hC]; rfl
/-- What a member adds to a run. -/
theorem post (o : w.Owes ds) (hC : (w.crowds ds)[n]? = some C) (j : Party G) :
    (gap w Φ u).post n j = if j ∈ C.t.receivers \ G.corrupt then fill C.t j 0 (Φ.pre u n j) else 0 := by
  obtain ⟨D, hD, e, -⟩ := due_of_crowd hC
  have t : C.t = D.base.task.afterCommit := (congrArg _ e).trans (Transcript.after_t _)
  show (if j ∈ (Tags.taskAt w n).receivers \ G.corrupt then fill (Tags.taskAt w n) j 0 _ else 0) = _
  rw [Tags.task_due o hD, t, Task.after_new]
  refine if_ctx_congr Iff.rfl (fun c => ?_) fun _ => rfl
  rw [Task.after_plain (Task.plain_of_new (ne_empty_of_mem (mem_sdiff.1 c).1))]
theorem post_corrupt (hj : j ∈ G.corrupt) (n : ℕ) : (gap w Φ u).post n j = 0 := if_neg fun c => (mem_sdiff.1 c).2 hj
theorem post_of_pre (e : Φ.pre u n = 0) : (gap w Φ u).post n = 0 := funext fun j => by
  show (if _ then fill _ j 0 (Φ.pre u n j) else 0) = 0
  rw [e, Pi.zero_apply, Tags.fill_zero, ite_self]
theorem pre_shut (e : n ∈ Φ.shut) : Φ.pre u n = 0 := if_pos e
theorem pre_open (e : n ∉ Φ.shut) : Φ.pre u n = Φ.Γ n (nth u n) := if_neg e
theorem goes (go : w.Goes tk w') : (world w Φ u).Goes tk (world w' Φ u) :=
  ⟨passed_congr go.passed, fun D p => let p' := go.pays D ⟨p.1, p.2, p.3, p.4, p.5⟩; ⟨p'.1, p'.2, p'.3, p'.4, p'.5⟩, go.entered, go.parted, go.runs⟩
theorem lookup (I : SessionId G) : ((world w Φ u).committed.lookup I).isSome = (w.committed.lookup I).isSome := lookup_isSome_fst I rids
theorem sane (s : w.Sane Task.plan) : (world w Φ u).Sane Task.plan := Tags.sane_passed s rids
theorem passing (ps : w.Passing tk w' a κ I) : (world w Φ u).Passing tk (world w' Φ u) a κ I := by
  refine ⟨goes ps.grows, ps.run, ps.fresh, ?_, ps.keyed⟩
  have s := ps.sane
  rw [lookup]
  split_ifs at s ⊢
  · exact sane s
  · exact fun v => Tags.sane_passed (p := (world w' Φ u).committed ++ [(I, v)]) (s v) (by
      simp only [World.with, List.map_append, rids, List.map_cons, List.map_nil])
omit [Bad] in
theorem trim_add (e : Entry G) (o o' : OutputShares) : (Entry.trim { e with out := o + o' }).out =
    (Entry.trim { e with out := o }).out + (Entry.trim { e with out := o' }).out := by
  obtain ⟨j, ⟨t, past⟩, no, of, told, out⟩ := e
  cases t with
  | reshare S key ρ =>
    funext x
    by_cases hj : j ∈ S <;> cases x <;> simp [Entry.trim, hj]
    abel
  | _ => rfl
omit [Bad] in
theorem trim_zero (e : Entry G) : (Entry.trim { e with out := 0 }).out = 0 := by
  have := trim_add e 0 0
  rw [add_zero] at this; exact left_eq_add.1 this
omit [Bad] in
/-- The entry of a member, before and after the trimming. -/
theorem entry_trim (e : Entry G) : Φ.entry u e.trim = Entry.trim { e with out := e.out + Φ.pre u e.runNo e.party } :=
  congrArg (fun o => ({ e with out := o } : Entry G)) (trim_add e _ _).symm
theorem pre_zero (base : ∀ no, Φ.Γ no 0 = 0) (n : ℕ) : Φ.pre 0 n = 0 := by
  unfold pre; split_ifs
  · rfl
  · rw [nth_of_zero rfl, base]
theorem member_zero (base : ∀ no, Φ.Γ no 0 = 0) (z : World G × Held G) : Φ.member 0 z = z := by
  obtain ⟨w, h⟩ := z
  refine Prod.ext ?_ ?_
  · refine congrArg (fun p => { w with committed := p }) (List.ext_getElem? fun n => (Tags.world_get ..).trans ?_)
    cases w.committed[n]?
    · rfl
    · exact congrArg (fun v => some (_, v)) ((congrArg _ (pre_zero base n)).trans (add_zero _))
  · show held w Φ 0 h = h
    have r : h.s.runs.map (gap w Φ 0).run = h.s.runs := (List.map_congr_left fun a _ =>
      Tags.gap_zero _ (congrFun (post_of_pre (pre_zero base _)) _)).trans (List.map_id _)
    have b : h.buf.map (Φ.entry 0) = h.buf := (List.map_congr_left fun e _ => by
      rw [entry, pre_zero base, Pi.zero_apply, trim_zero, add_zero]; rfl).trans (List.map_id _)
    rw [held, state_eq, r, b]
end Fam
theorem Members.pre_zero (M : Members g w ds Φ h) (hC : (w.crowds ds)[n]? = some C) (nb : ¬ C.t matches .reshare ..) : Φ.pre u n = 0 := by
  unfold Fam.pre; split_ifs
  · rfl
  · rw [M.zero n fun C' e => Option.some.inj (hC.symm.trans e) ▸ nb]; rfl
theorem Members.post_zero (M : Members g w ds Φ h) (hC : (w.crowds ds)[n]? = some C) (nb : ¬ C.t matches .reshare ..) : (Fam.gap w Φ u).post n = 0 :=
  Fam.post_of_pre (M.pre_zero hC nb)
/-- An honest party of a session holds in a member what the session of the member gives it. -/
theorem Members.post_eq (M : Members g w ds Φ h) (o : w.Owes ds) (hC : (w.crowds ds)[C.no]? = some C) (hj : j ∈ (C.t.parties ∪ C.t.receivers) \ G.corrupt) :
    (Fam.gap w Φ u).post C.no j = fill C.t j 0 (Φ.pre u C.no j) := by
  rw [Fam.post o hC]
  split_ifs with c
  · rfl
  by_cases nb : C.t matches .reshare ..
  swap
  · rw [M.pre_zero hC nb, Pi.zero_apply, Tags.fill_zero]
  by_cases s : C.no ∈ Φ.shut
  · rw [Fam.pre_shut s, Pi.zero_apply, Tags.fill_zero]
  · obtain ⟨h1, h2⟩ := mem_sdiff.1 hj
    rw [Fam.pre_open s]
    exact ((M.bumps C (List.mem_of_getElem? hC) nb s).1.old _ j (mem_sdiff.2 ⟨(mem_union.1 h1).resolve_right fun x => c (mem_sdiff.2 ⟨x, h2⟩), h2⟩)).symm
end MoulinHelped.Adaptive.Link
