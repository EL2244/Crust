import Refine.NunatakCores.Proof.Coordinator.Lists
import Refine.NunatakCores.Proof.Profile.Rows
/-! # Closing attempts -/
noncomputable section
namespace Refine.NunatakCores.Proof.Coord
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical
open nunatak_cores.coordinator (Coordinator)
open seed_engine (Abort)
open Common (Bytes)

theorem same_refl (c : Coordinator) : Same c c := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem _root_.Refine.NunatakCores.Same.trans {a b c : Coordinator} (h : Same a b) (k : Same b c) : Same a c := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8⟩ := k
  exact ⟨k1.trans h1, k2.trans h2, k3.trans h3, k4.trans h4, k5.trans h5, k6.trans h6, k7.trans h7, k8.trans h8⟩

/-- close changes the items and the list of attempts to close alone. -/
@[step] theorem close_spec (c : Coordinator) (f : coordinator.Live) (h : c.closing.val.length < Usize.max) :
    Coordinator.close c f ⦃ c' => c' = { c with items := c'.items, closing := c'.closing } ∧ board c' = (board c).close (live f) ∧
      c'.closing.val.length = c.closing.val.length + 1 ⦄ := by
  unfold Coordinator.close
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  step as ⟨s, hs⟩
  step as ⟨v, hv⟩
  refine ⟨?_, by simp [hv]⟩
  simp only [board, Board.close, live, due, hv, List.map_append, List.map_cons, List.map_nil]
  congr 1

theorem close_parts {b : Board} {f : Live} {n : ℕ} (h : ∀ x ∈ b.items, x.part ≤ n) : ∀ x ∈ (b.close f).items, x.part ≤ n := by
  intro x hx
  simp only [Board.close, List.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  split <;> exact h y hy

theorem _root_.Refine.NunatakCores.FitCoordinator.closed {c c' : Coordinator} {f : Live} (h : FitCoordinator c)
    (e : c' = { c with items := c'.items, closing := c'.closing }) (e' : board c' = (board c).close f) : FitCoordinator c' := by
  have hp : ∀ x ∈ (board c').items, x.part ≤ c.group.profile.stages.val := e' ▸ close_parts h.parts
  rw [e] at hp ⊢
  exact ⟨h.group, h.key, h.limits, h.roles, h.approvers, h.asked, hp, h.ready, h.current, h.ahead, h.macs, h.work, h.ended⟩

@[step] theorem close_becomes (c : Coordinator) (f : coordinator.Live) (hc : FitCoordinator c) (h : c.closing.val.length < Usize.max) :
    Coordinator.close c f ⦃ c' => Becomes c c' ((board c).close (live f)) ∧ c'.closing.val.length = c.closing.val.length + 1 ⦄ := by
  refine spec_mono (close_spec c f h) fun c' ⟨e, e', l⟩ => ⟨⟨?_, hc.closed e e', e'⟩, l⟩
  rw [e]; exact same_refl c

@[step] theorem list_unknown_spec (l : Slice coordinator.Known) (xs : Slice items.Name) (list : Names)
    (h : list.val.length + xs.val.length < Usize.max) : coordinator.list_unknown l xs list ⦃ r =>
      r.val.map nameId = list.val.map nameId ++ (xs.val.map nameId).filter (fun x => placeOf (l.val.map known) x = none) ∧
      list.val.length ≤ r.val.length ∧ r.val.length ≤ list.val.length + xs.val.length ⦄ := by
  unfold coordinator.list_unknown coordinator.list_unknown_loop
  refine index_loop _ (fun k (r : Names) => r.val.map nameId = list.val.map nameId ++
    ((xs.val.map nameId).take k).filter (fun x => placeOf (l.val.map known) x = none) ∧
    list.val.length ≤ r.val.length ∧ r.val.length ≤ list.val.length + k) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' r hi e ⟨h1, h2, h3⟩
    have hi : i.val < xs.val.length := by simpa using hi
    simp only [coordinator.list_unknown_loop.body, e, bind_tc_ok]
    step as ⟨n, hn⟩
    step as ⟨o, ho, _⟩
    rw [List.take_succ_eq_append_getElem (by simpa using hi), List.filter_append, ← List.append_assoc, ← h1, List.getElem_map, ← hn]
    rcases o with _ | j
    · simp only [Option.isNone_none, if_true]
      step as ⟨n', hn'⟩
      step as ⟨r', hr⟩
      exact ⟨_, rfl, by simp [hr, hn', ← hn, ← ho], by simp [hr]; omega, by simp [hr]; omega⟩
    · simp only [Option.isNone_some, Bool.false_eq_true, if_false]
      exact (spec_ok _).2 ⟨_, rfl, by simp [← ho], h2, by omega⟩
  · rintro it it' r e ⟨h1, h2, h3⟩
    simp only [coordinator.list_unknown_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [h1, List.take_of_length_le (by simp)], h2, by simpa using h3⟩

theorem names_le {c : Coordinator} (hc : FitCoordinator c) {f : coordinator.Live} (hf : FitLive c.group.profile f) : f.of.names.val.length ≤ 7 := by
  have := hc.group.row.block_eq
  have : f.of.names.val.length = 1 + c.group.profile.stages.val := by simpa [due] using hf.1.1
  omega

theorem give_up_spec (c : Coordinator) (f : coordinator.Live) (hc : FitCoordinator c) (hf : f.of.names.val.length ≤ 7)
    (h : c.closing.val.length < Usize.max) (hd : c.dropped.val.length < 2 ^ 31) :
    Coordinator.give_up c f ⦃ c' => Becomes c c' ((board c).giveUp (live f)) ∧ c'.closing.val.length = c.closing.val.length + 1 ⦄ := by
  have big := @usize_big
  unfold Coordinator.give_up
  step with list_unknown_spec c.items.deref f.of.names.deref c.dropped (by simp; omega) as ⟨v, e, l, _⟩
  have fd : FitCoordinator { c with dropped := v } := ⟨hc.group, hc.key, hc.limits, hc.roles, hc.approvers, ⟨hc.asked.1, hc.asked.2.trans l⟩,
    hc.parts, hc.ready, hc.current, hc.ahead, hc.macs, hc.work, hc.ended⟩
  refine spec_mono (close_becomes _ f fd h) fun d ⟨⟨a, b, k⟩, m⟩ => ⟨⟨a, b, ?_⟩, m⟩
  simp only [deref_val] at e
  rw [k, show board { c with dropped := v } = { board c with dropped := v.val.map nameId } from rfl, e]
  rfl

theorem _root_.Refine.NunatakCores.FitCoordinator.noCurrent {c : Coordinator} (h : FitCoordinator c) : FitCoordinator { c with current := none } :=
  ⟨h.group, h.key, h.limits, h.roles, h.approvers, h.asked, h.parts, h.ready, by simp, h.ahead, h.macs, h.work, h.ended⟩
theorem _root_.Refine.NunatakCores.FitCoordinator.noAhead {c : Coordinator} (h : FitCoordinator c) : FitCoordinator { c with ahead := none } :=
  ⟨h.group, h.key, h.limits, h.roles, h.approvers, h.asked, h.parts, h.ready, h.current, by simp, h.macs, h.work, h.ended⟩

@[step] theorem close_flights_spec (c : Coordinator) (hc : FitCoordinator c) (h : c.closing.val.length + 1 < Usize.max)
    (hd : c.dropped.val.length < 2 ^ 31) :
    Coordinator.close_flights c ⦃ c' => Becomes c c' (board c).closeFlights ∧ c'.closing.val.length ≤ c.closing.val.length + 2 ⦄ := by
  unfold Coordinator.close_flights
  simp only [core.option.Option.take]
  have first : (match c.current with
      | none => ok { c with current := none }
      | some f => Coordinator.give_up { c with current := none } f : Result Coordinator) ⦃ d =>
        Becomes c d ((board c).current.elim { board c with current := none } { board c with current := none }.giveUp) ∧ d.closing.val.length ≤ c.closing.val.length + 1 ⦄ := by
    rcases e : c.current with _ | f
    · simp only [spec_ok]
      exact ⟨⟨same_refl c, hc.noCurrent, by simp [board, e]⟩, by omega⟩
    · refine spec_mono (give_up_spec _ f hc.noCurrent (names_le hc (hc.current f e)) (by simp; omega) hd) fun d ⟨⟨a, b, k⟩, l⟩ =>
        ⟨⟨a, b, ?_⟩, by simp at l; omega⟩
      rw [k]; simp [board, e]
  refine spec_bind first fun d ⟨⟨a, b, k⟩, l⟩ => ?_
  have ha : (board d).ahead = (board c).ahead := by
    rw [k]; rcases (board c).current with _ | f <;> rfl
  rcases e : d.ahead with _ | f
  · refine (spec_ok _).mpr ⟨⟨a, b.noAhead, ?_⟩, by simp; omega⟩
    have h0 : (board c).ahead = none := by rw [← ha]; simp [board, e]
    have : board { d with ahead := none } = { board d with ahead := none } := rfl
    rw [this, k, Board.closeFlights, h0]
    rcases (board c).current with _ | f <;> rfl
  · refine spec_mono (close_becomes _ f b.noAhead (by simp; omega)) fun d' ⟨⟨a', b', k'⟩, l'⟩ => ⟨⟨a.trans a', b', ?_⟩, by simp at l'; omega⟩
    have h0 : (board c).ahead = some (live f) := by rw [← ha]; simp [board, e]
    have : board { d with ahead := none } = { board d with ahead := none } := rfl
    rw [k', this, k, Board.closeFlights, h0]
    rcases (board c).current with _ | f <;> rfl

@[step] theorem unapprove_spec (c : Coordinator) :
    Coordinator.unapprove c ⦃ c' => c' = { c with approved := none, macs := alloc.vec.Vec.new _ } ⦄ := by
  simp [Coordinator.unapprove, alloc.vec.Vec.clear]
theorem unapproved_becomes {c : Coordinator} (h : FitCoordinator c) :
    Becomes c { c with approved := none, macs := alloc.vec.Vec.new _ } (board c).unapprove :=
  ⟨same_refl c, ⟨h.group, h.key, h.limits, h.roles, h.approvers, h.asked, h.parts, h.ready, h.current, h.ahead, .inl rfl, h.work, h.ended⟩, rfl⟩

end Refine.NunatakCores.Proof.Coord
