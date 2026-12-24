import Refine.SeedEngine.Proof.After.Room
import Refine.SeedEngine.Proof.Draw
/-! # A run after the message: extend, open and grow -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.After
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.SeedEngine.Proof

theorem foldr_max (l : List ℕ) (a b : ℕ) : l.foldr max (max a b) = max (l.foldr max a) b := by
  induction l with
  | nil => rfl
  | cons c l ih => rw [List.foldr_cons, List.foldr_cons, ih, max_assoc]
theorem foldr_le {l : List ℕ} {a n : ℕ} (ha : a ≤ n) (h : ∀ b ∈ l, b ≤ n) : l.foldr max a ≤ n := by
  induction l with
  | nil => exact ha
  | cons c l ih => exact max_le (h c (by simp)) (ih fun b hb => h b (by simp [hb]))
theorem le_foldr (l : List ℕ) (a : ℕ) : a ≤ l.foldr max a := by
  induction l with
  | nil => rfl
  | cons c l ih => exact ih.trans (le_max_right ..)

theorem drawnOn_none (aes : Cipher) (P : Plan) (k : keys.Keys) (id : Bytes) {D : ℕ → Prop} (h : ∀ r, ¬ D r) (m : Mem) :
    drawnOn aes P k id D m = m := by
  obtain ⟨p, v, u, g, s⟩ := m
  simp only [drawnOn, h, false_and, if_false, Mem.mk.injEq, and_true]
  constructor <;> funext w <;> split <;> rfl

variable {X : seed_engine.Ext} {aes : Cipher} {k : keys.Keys} {P : Plan}

/-- Masks that are no copies are drawn as the machine draws them. -/
theorem drawsMasks (W : Words64) (A : Aes X aes) (L : Aligns X) (K : Keyed k) (h : Drawable P)
    (own : ∀ G ∈ P.regions.val, G.stream = .RunMask → G.copy = none) : DrawsMasks X aes k P := fun s x i a id ht _ S => by
  refine spec_mono (drawsAmong_holds W X aes A L P k s x .RunMask i a P.regions.len id h K ht S (by simp) fun r _ hr u _ c hc => ?_) fun s' hs => ?_
  · have hr : r < P.regions.val.length := by simpa using hr
    rw [own _ (by rw [region, getElem!_pos P.regions.val _ hr]; exact List.getElem_mem _) u] at hc
    cases hc
  · convert hs using 2
    funext r
    simp [Among, UScalar.eq_equiv]

theorem enlist_all (W : Words64) (h : Growing P) (r : run.Run) (x : Online) (hp : r.plan = P) (a : Usize)
    (first : a.val = x.plan.nodes.val.length) (le : a.val ≤ P.nodes.val.length) (dn : r.done.val = x.done) (hd : x.done ≤ rounds P)
    (wt : r.waiting.val.map (nats ·.val) = x.waiting) (wb : ∀ l ∈ x.waiting, l.length ≤ a.val)
    (gv : nats r.given.val = (List.range a.val).filter fun w => (node P w).op = .Given) :
    let new := List.range' a.val (P.nodes.val.length - a.val)
    run.after.Run.extend_loop0 ⟨a, P.nodes.len⟩ r ⦃ r' => r' = { r with waiting := r'.waiting, given := r'.given } ∧
      nats r'.given.val = givens P ∧ Lists r'.waiting ((new.map fun w => max (node P w).ready.val x.done + 1).foldr max x.waiting.length)
        fun j => x.waiting.getD j [] ++ new.filter fun w => Local (node P w).op ∧ max (node P w).ready.val x.done = j ⦄ := by
  obtain ⟨l1, l2⟩ := h.lengths
  unfold run.after.Run.extend_loop0
  refine range_loop _ P.nodes.val.length (fun n (r' : run.Run) => a.val ≤ n ∧ r' = { r with waiting := r'.waiting, given := r'.given } ∧
      nats r'.given.val = ((List.range n).filter fun w => (node P w).op = .Given) ∧
      Lists r'.waiting (((List.range' a.val (n - a.val)).map fun w => max (node P w).ready.val x.done + 1).foldr max x.waiting.length)
        fun j => x.waiting.getD j [] ++ (List.range' a.val (n - a.val)).filter fun w =>
          Local (node P w).op ∧ max (node P w).ready.val x.done = j) _ _ _ (by simp) le ⟨le_rfl, rfl, gv, ?_⟩ ?_ ?_
  · refine ⟨?_, fun i hi => by simpa using List.getElem?_eq_none (by simpa using hi) ▸ rfl⟩
    rw [wt]
    exact List.ext_getElem (by simp) fun i h1 h2 => by simp [h1]
  · rintro i it it' s hi e ⟨I0, I1, I2, I3⟩
    generalize s.waiting = w at *
    generalize s.given = g at *
    subst I1
    simp only [run.after.Run.extend_loop0.body, e, bind_tc_ok]
    have mem : node P i.val ∈ P.nodes.val := by rw [node, getElem!_pos P.nodes.val _ hi]; exact List.getElem_mem hi
    have gl : g.val.length ≤ i.val := by rw [← nats_length, I2]; exact (List.length_filter_le ..).trans (by simp)
    refine spec_bind (enlist_spec W { r with waiting := w, given := g } i (hp ▸ hi) (hp ▸ h.second _ hi) (hp ▸ h.ready _ mem)
      (by show r.done.val < _; omega)
      (by show g.val.length < _; omega) I3 fun j => ?_) fun s ⟨e1, e2, e3⟩ => (spec_ok _).2 ⟨_, rfl, by omega, e1, ?_, ?_⟩
    · have : (x.waiting.getD j []).length ≤ a.val := by
        rw [List.getD_eq_getElem?_getD]
        cases c : x.waiting[j]? with
        | none => simp
        | some l => exact wb l (List.mem_of_getElem? c)
      have := List.length_filter_le (fun w => decide (Local (node P w).op ∧ max (node P w).ready.val x.done = j)) (List.range' a.val (i.val - a.val))
      rw [List.length_range'] at this
      rw [List.length_append]; omega
    · rw [e2, I2, List.range_succ, List.filter_append, hp]
      by_cases c : (node P i.val).op = .Given <;> simp [c]
    · dsimp only at e3
      rw [hp, dn] at e3
      rw [Nat.succ_sub I0, List.range'_1_concat, Nat.add_sub_cancel' I0, List.map_append, List.foldr_append, List.map_singleton,
        List.foldr_cons, List.foldr_nil, max_comm _ x.waiting.length, foldr_max]
      convert e3 using 2 with j
      rw [List.filter_append, List.append_assoc]
      by_cases c : Local (node P i.val).op ∧ max (node P i.val).ready.val x.done = j <;> simp [c]
  · rintro it s e ⟨-, I⟩
    simp only [run.after.Run.extend_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I⟩

theorem draw_masks (S : DrawsMasks X aes k P) (ht : k.terms = P.terms) (s : store.Store) (m : Mem) (st : Stands P s m) (names : alloc.vec.Vec (Array U8 64#usize))
    (a : Usize) (ha : a.val ≤ P.regions.val.length) (u : alloc.vec.Vec Bool) (hu : u.val.length = names.val.length)
    (un : ∀ i < names.val.length, u.val[i]! = false → ∀ r, ¬ Among P .RunMask i a.val P.regions.val.length r) :
    run.after.Run.extend_loop1 ⟨0#usize, u.len⟩ P s names k a u ⦃ p s' => p = P ∧ Stands P s' ((List.range names.val.length).foldl (init := m)
      fun m i => drawnOn aes P k (names.val.map (bytes ·.val))[i]! (Among P .RunMask i a.val P.regions.val.length) m) ⦄ := by
  unfold run.after.Run.extend_loop1
  refine index_loop _ (fun n (s' : store.Store) => Stands P s' ((List.range n).foldl (init := m)
      fun m i => drawnOn aes P k (names.val.map (bytes ·.val))[i]! (Among P .RunMask i a.val P.regions.val.length) m)) _ _ _ _ (by simp) st ?_ ?_
  · intro i it it' s hi e I
    have hi : i.val < u.val.length := by simpa using hi
    simp only [run.after.Run.extend_loop1.body, e, bind_tc_ok]
    step as ⟨b, hb⟩
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    split
    · step as ⟨id, hid⟩
      refine spec_bind (S s _ i a id ht ha I) fun s' hs => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [getElem!_pos (names.val.map (bytes ·.val)) _ (by simpa using hu ▸ hi), List.getElem_map, ← hid]
      exact hs
    · rename_i c
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rwa [drawnOn_none _ _ _ _ (un _ (hu ▸ hi) (by rw [getElem!_pos u.val _ hi, ← hb]; simpa using c))]
  · intro it it' s e I
    simp only [run.after.Run.extend_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, by simpa [hu] using I⟩

theorem extend_spec (W : Words64) (h : Growing P) (S : DrawsMasks X aes k P) (ht : k.terms = P.terms) (r : run.Run) (x : Online) (a : Usize) (hp : r.plan = P)
    (ha : a.val ≤ P.regions.val.length) (first : r.store.points.val.length = x.plan.nodes.val.length)
    (le : x.plan.nodes.val.length ≤ P.nodes.val.length)
    (st : ∀ s : store.Store, s.points.val = r.store.points.val ++ List.replicate (P.nodes.val.length - r.store.points.val.length) .None →
      s.values.val = r.store.values.val ++ List.replicate (P.nodes.val.length - r.store.values.val.length) .None →
      s.publics.val = r.store.publics.val ++ List.replicate (P.publics.val.length - r.store.publics.val.length) .None →
      s.handed.val = r.store.handed.val ++ List.replicate (P.steps.val.length - r.store.handed.val.length) .None →
      s.stars.val = [] → Stands P s (x.room P).mem)
    (dn : r.done.val = x.done) (hd : x.done ≤ rounds P) (wt : r.waiting.val.map (nats ·.val) = x.waiting)
    (wb : ∀ l ∈ x.waiting, l.length ≤ x.plan.nodes.val.length)
    (dr : r.dropped.val.map (nats ·.val) = List.replicate x.waiting.length [])
    (gv : nats r.given.val = (List.range x.plan.nodes.val.length).filter fun w => (node P w).op = .Given)
    (nm : r.names.val.map (bytes ·.val) = x.names) : let y := (x.room P).masks aes k a.val
    run.after.Run.extend r k a ⦃ o r' => Matches Done o y.1 ∧
      r' = { r with store := r'.store, waiting := r'.waiting, dropped := r'.dropped, given := r'.given } ∧ Stands P r'.store y.2.mem ∧
      r'.waiting.val.map (nats ·.val) = (x.room P).waiting ∧
      r'.dropped.val.map (nats ·.val) = List.replicate (x.room P).waiting.length [] ∧ nats r'.given.val = givens P ⦄ := by
  intro y
  have M := umax W
  have l2 := h.lengths.2
  rw [cap_eq] at l2
  subst hp
  unfold run.after.Run.extend
  step with widen_spec as ⟨v, hv⟩
  step with widen_spec as ⟨v1, hv1⟩
  step with widen_spec as ⟨v2, hv2⟩
  step with widen_spec as ⟨v3, hv3⟩
  simp only [alloc.vec.Vec.clear, bind_tc_ok]
  have st := st ⟨v, v1, v2, v3, .new _⟩ (by simpa using hv) (by simpa using hv1) (by simpa using hv2) (by simpa using hv3) rfl
  generalize (⟨v, v1, v2, v3, .new _⟩ : store.Store) = s at *
  have ea : r.store.points.len.val = x.plan.nodes.val.length := by simpa using first
  refine spec_bind (enlist_all W h { r with store := s } x rfl _ ea (ea ▸ le) dn hd wt (ea ▸ wb) (ea ▸ gv)) fun r1 ⟨e1, g1, L⟩ => ?_
  generalize r1.waiting = w at *
  generalize r1.given = g at *
  subst e1
  step as ⟨n, hn⟩
  refine spec_bind (wait_until_spec _ n (by omega) L) fun r2 ⟨e2, L2⟩ => ?_
  generalize r2.waiting = w2 at *
  subst e2
  rw [← foldr_max, hn, ea] at L2
  have ew : w2.val.map (nats ·.val) = (x.room r.plan).waiting := L2.1
  have lw : w2.val.length = (x.room r.plan).waiting.length := by rw [← ew, List.length_map]
  have more : x.waiting.length ≤ w2.val.length := by
    rw [lw, Online.room, List.length_map, List.length_range]; exact (le_max_left ..).trans (le_foldr ..)
  step with alloc.vec.Vec.resize_spec _ _ _ _ clone_empty as ⟨d, hd⟩
  have ed : d.val.map (nats ·.val) = List.replicate (x.room r.plan).waiting.length [] := by
    have : r.dropped.val.length = x.waiting.length := by simpa using congrArg List.length dr
    rw [hd, List.resize, if_pos (Nat.zero_le _), List.take_of_length_le (by simpa [this] using more), List.map_append, dr, List.map_replicate, ← lw]
    simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length, this]
    rw [show nats (alloc.vec.Vec.new Usize).val = [] from rfl, List.replicate_append_replicate, Nat.add_sub_cancel' more]
  have ln : x.names.length = r.names.val.length := by rw [← nm, List.length_map]
  refine spec_bind (masking_spec r.plan a r.names.len) fun o ho => ?_
  rcases o with _ | u
  · have : y = (.error .Order, x.room r.plan) := if_pos (by simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length, ← ln] at ho; exact ho)
    rw [this]
    exact (spec_ok _).2 ⟨rfl, rfl, st, ew, ed, g1⟩
  · obtain ⟨h1, h2, h3⟩ := ho
    simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at h1 h2 h3
    refine spec_bind (draw_masks S ht s _ st r.names a ha u h2 h3) fun ⟨p, s'⟩ ⟨e, hs⟩ => ?_
    subst e
    have : y = _ := if_neg (by rw [← ln] at h1; exact h1)
    rw [this]
    refine (spec_ok _).2 ⟨trivial, rfl, ?_, ew, ed, g1⟩
    rw [nm, ← ln] at hs
    exact hs

end Refine.SeedEngine.Batch.Proof.After
