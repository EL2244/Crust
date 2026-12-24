import Refine.NunatakCores.Statement.Joined
import Refine.NunatakCores.Proof.Batch
import Refine.NunatakCores.Proof.Armed
import Refine.NunatakCores.Proof.Coordinator.Hosts
import Refine.NunatakCores.Proof.Coordinator.Round
/-! # The coordinator with its batches -/
noncomputable section
namespace Refine.NunatakCores.Proof.Joined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical
open seed_engine (Abort)
open Common (Bytes)
open nunatak_cores.coordinator (Coordinator)
variable {c c' : Coordinator} {b : Board}

/-! ## Signing leaves the batch in work alone -/
theorem closeIf_work (f : Option NunatakCores.Live) : (b.closeIf f).work = b.work := by cases f <;> rfl
theorem start_work (mu m) : (b.start c mu m).2.1.work = b.work := by unfold Board.start; split <;> rfl
theorem spend_work (x g) : (b.spend x g).1.work = b.work := by rw [Coord.spend_eq]
theorem look_work (mu m) : (b.look c mu m).2.work = b.work := by
  unfold Board.look; split
  · exact start_work mu m
  · rfl
theorem advance_work (mu f) : (b.advance c mu f).2.work = b.work := by
  unfold Board.advance; dsimp only; split
  · exact (look_work ..).trans (spend_work ..)
  · rfl
theorem goOn_work : (b.goOn c).2.work = b.work := by
  unfold Board.goOn; split
  · rfl
  · exact advance_work ..
  · exact advance_work ..
  · show (b.opens c _).2.work = _
    unfold Board.opens; split
    · rfl
    · split
      · rfl
      · exact start_work ..
theorem resume_work : (b.resume c).2.work = b.work := by
  unfold Board.resume; split
  · exact goOn_work.trans Armed.closeFlights_work
  · exact goOn_work
theorem begin_work (ctx M) : (b.begin c ctx M).2.work = b.work := by
  unfold Board.begin; split
  · rfl
  · exact goOn_work.trans Armed.closeFlights_work
theorem approve_work (m) : (b.approve c m).2.work = b.work := by
  unfold Board.approve; dsimp only; split
  · exact resume_work
  · rfl
theorem refuse_work (f e) : (b.refuse f e).2.work = b.work := by
  show (if _ then _ else _ : Board).work = _
  split
  · exact closeIf_work _
  · rfl
theorem takeAhead_work (m i) : (b.takeAhead c m i).work = b.work := by
  unfold Board.takeAhead; split
  · rfl
  · split <;> rfl
theorem answered_work (m) : (b.answered c m).2.work = b.work := by
  unfold Board.answered; split
  swap
  · rfl
  dsimp only
  generalize sentBytes _ _ + _ = n
  split
  · exact refuse_work ..
  split
  · split
    · rfl
    · exact goOn_work
    · exact refuse_work ..
  · split
    · refine goOn_work.trans ?_
      split <;> exact takeAhead_work ..
    · exact refuse_work ..
theorem round_work (m) : (b.round c m).2.work = b.work := by
  unfold Board.round
  dsimp only
  generalize b.closing.take _ = l
  have e : (Board.answered c { b with closing := l } m).2.work = b.work := answered_work _
  split <;> exact e
theorem sweep_work (n i : ℕ) (b : Board) : (Board.sweep n i b).work = b.work := by
  induction n generalizing i b with
  | zero => rfl
  | succ n ih => unfold Board.sweep; split <;> exact ih ..
theorem drops_work (l : List Ident) (b : Board) : (l.foldl Board.drop b).work = b.work := by
  induction l generalizing b with
  | nil => rfl
  | cons x l ih => rw [List.foldl_cons, ih, Coord.drop_eq]
theorem fail_work : b.fail.work = none := by
  unfold Board.fail
  refine (sweep_work ..).trans ?_
  cases b.ended
  · rfl
  · exact (drops_work ..).trans ((closeIf_work _).trans (closeIf_work _))
theorem pass_work (w s) : (b.pass w s).work = none := rfl

/-! ## Leading -/
variable [X : nunatak_cores.Ext]
/-- What Leading asks of the batch in work. -/
def Sound (c : Coordinator) (w : coordinator.Work) : Prop := ∀ v ∈ w.watch,
  ∃ y, Prep.Watches c.group.profile v y ∧ Prep.Sees c.group y ∧ y.order = w.order ∧ ∀ a ∈ y.g, a < 8
theorem leads (B : Becomes c c' b) (T : Tracked c b) (w : ∀ w ∈ b.work, Sound c w) : Leading c' := by
  obtain ⟨s, f, rfl⟩ := B
  refine ⟨f, ⟨T.apart, s.1 ▸ T.finds, s.1 ▸ T.nonces, s.1 ▸ T.work, T.ended⟩, fun x hx => ?_⟩
  rw [s.1]; exact w x hx
theorem stays (h : Leading c) (B : Becomes c c' b) (T : Follows c (board c) b) (w : b.work = (board c).work) : Leading c' :=
  leads B T.1 fun x hx => h.2.2 x (w.symm.trans hx)
theorem ends (B : Becomes c c' b) (T : Tracked c b) (w : b.work = none) : Leading c' := leads B T (by simp [w])

omit X in
theorem rounding_of {v : alloc.vec.Vec U8} (h : Rounding (bytes v.val)) : v.val.length = 1280 ∧ ∀ a ∈ v.val, a.val < 8 :=
  ⟨by simpa using h.1, fun a ha => h.2 (byte a) (List.mem_map_of_mem ha)⟩

theorem request_spec (W : Words64) (h : Leading c) (hr : Room (board c)) (m : Slice (alloc.vec.Vec U8)) (n : Usize) :
    Coordinator.request c n m ⦃ _ c' => Leading c' ⦄ := by
  have R := (Coord.hosts_holds W c h.1 hr).2.2.2.1 n m
  split at R
  · exact spec_mono R fun ⟨_, d⟩ x => (show d = c from x.2) ▸ h
  rename_i idle
  split at R
  · exact spec_mono R fun ⟨_, d⟩ x => (show d = c from x.2) ▸ h
  rename_i sz
  split at R
  · have w : (board c).cleared.work = none := (Armed.cleared_spec h.2.1).2.trans (by simpa [board] using (not_or.1 idle).1)
    exact spec_mono R fun ⟨_, d⟩ x => ends x.2 (Armed.shed_spec (Armed.cleared_spec h.2.1).1.1 w _)
      (by unfold Board.shed; dsimp only; split <;> exact w)
  obtain ⟨o, q, names, g, A, ok, bad⟩ := R
  have hs := h.1.group.row.block_eq
  obtain ⟨-, -, f3, f4, f5⟩ := Coord.carry_facts (1 + c.group.profile.stages.val) (board c).cleared.items n.val
  rw [← A.order.2.2] at f3 f4 f5
  have few : (named o).length ≤ 64 := by omega
  obtain ⟨T1, T2⟩ := Armed.request_spec h.2.1 n.val
  have locks := (Armed.carry_spec (1 + c.group.profile.stages.val) (board c).cleared.items n.val (Armed.cleared_spec h.2.1).1.1.apart.1).2.2
  rw [← A.order.2.2] at locks
  have gs : ∀ v ∈ g.val, Rounding (bytes v.val) := by
    intro v hv
    have : bytes v.val ∈ strings g.val := List.mem_map_of_mem hv
    rw [A.held.2] at this
    obtain ⟨a, ha, e⟩ := List.mem_filterMap.1 this
    obtain ⟨k, e, ek⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨x, ex, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨i, e1, e2⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨k', e3, e4⟩ := Armed.placeOf_some e1
    cases e2.symm.trans e3
    obtain ⟨z, mz, z1, z2, -⟩ := ((locks a ha).2 0 x (by rw [← List.head?_eq_getElem?]; exact Option.join_eq_some_iff.1 ex)).2
    have mk := List.mem_of_getElem? e2
    cases Armed.same_of_id T1.1.apart.1 mz mk (z1.trans e4.symm)
    exact ek ▸ T1.1.nonces.1 _ mk z2
  have lg : g.val.length ≤ 64 := by
    rw [← Coord.strings_length, A.held.2]; exact (List.length_filterMap_le ..).trans few
  have ho : attempts o ≤ 64 := by simpa [named, attempts] using few
  obtain ⟨r, er, l, el, M⟩ := spec_imp_exists ((Prep.onWatch_holds W c.group h.1.group).1 c.terms q o names g ho
    (by rw [← bytes_length, A.request.2.2.2.2.1]; have := Coord.body_le o few (fun a m => by rw [f4 a m]; omega) f5; omega)
    (by have := congrArg List.length A.request.2.2.2.2.2
        have := (not_not.1 sz).1
        have := h.1.group.row.preparing_le
        have := h.1.group.row.n_le
        simp only [List.length_map] at *; omega)
    (by have := congrArg List.length A.held.1
        simp only [rids, List.length_map] at this
        have : (batchesOf o).length ≤ 255 := f5
        omega)
    (by omega) fun v hv => ⟨by have := (rounding_of (gs v hv)).1; omega, (rounding_of (gs v hv)).2⟩)
  rw [A.request.2.2.1] at el
  rcases r with v | why
  · rcases ew : Prep.watch q o _ _ l with _ | y <;> rw [ew] at M <;> simp only [Matches] at M
    obtain ⟨id, ei, -⟩ := spec_imp_exists ((Prep.onWatch_holds W c.group h.1.group).2 v y M).1
    refine spec_mono (ok v id er ei) fun ⟨_, d⟩ x => leads x.2 (T2 _ A.order.2.2).1 fun w hw v' hv' => ?_
    cases hw; cases hv'
    refine ⟨y, M, .start c.terms q o _ _ l y ho (A.request.2.2.1 ▸ el) ew, ?_⟩
    unfold Prep.watch at ew
    split at ew
    · cases ew
    split at ew
    swap
    · cases ew
    cases ew
    refine ⟨rfl, fun a ha => ?_⟩
    obtain ⟨z, -, ha⟩ := List.mem_flatMap.1 ha
    split at ha
    · rw [List.eq_of_mem_replicate ha]; decide
    · rename_i x _
      by_cases k : x.val < g.val.length
      · rw [getElem!_pos _ _ (by simpa using k), List.getElem_map] at ha
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ha
        exact (rounding_of (gs _ (List.getElem_mem k))).2 u hu
      · rw [getElem!_neg _ _ (by simpa using k)] at ha
        cases ha
  · exact spec_mono (bad why er) fun ⟨_, d⟩ x => ends x.2 (Armed.fail_spec T1.1).1 fail_work

omit X in
theorem fresh_of {p v M} {y : Prep.Watching} {a s} (h : Prep.Watches p v y) (hg : ∀ a ∈ y.g, a < 8) (e : y.seen p M = .ok (some a))
    (hs : Prep.IsSeen s a) (old : ¬ b.Knows (bytes s.digest.val)) : Fresh b y.order s := by
  have new : (∀ x ∈ b.ids, x.1 ≠ bytes s.digest.val) ∧ ∀ a ∈ b.pending, a.1.key.1 ≠ bytes s.digest.val := by
    refine ⟨fun x hx e => old (.inl ?_), fun a ha e => old (.inr ?_)⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact ⟨y, hy, e⟩
    · simp only [Board.pending, Board.flights, List.mem_append, List.mem_map, Option.mem_toList] at ha
      rcases ha with ⟨x, hx, rfl⟩ | ⟨f, hf | hf, rfl⟩
      exacts [.inl ⟨x, hx, e⟩, .inr (.inl ⟨f, hf, e⟩), .inr (.inr ⟨f, hf, e⟩)]
  unfold Prep.Watching.seen at e
  split at e
  · cases e
  simp only [Prep.bind_ok, Prep.pure_ok] at e
  obtain ⟨g, eg, reply, -, listed, -, e⟩ := e
  obtain rfl := Option.some.inj e
  obtain ⟨lg, lt⟩ := Prep.rounded_lt h.layout.2 eg hg
  rw [h.rest.2.2.2] at lg
  obtain ⟨-, s1, -⟩ := hs
  refine ⟨new.1, new.2, fun z hz => ?_, fun a ha e => ?_⟩
  · have := s1 ▸ List.mem_map_of_mem (f := fun a : Usize × alloc.vec.Vec U8 => (a.1.val, nats a.2.val)) hz
    obtain ⟨k, hk, ek⟩ := List.mem_map.1 this
    have k1 := List.mem_range.1 (List.mem_filter.1 hk).1
    have ez : nats z.2.val = Prep.chunk g 1280 k := (congrArg Prod.snd ek).symm
    refine ⟨?_, fun x hx => ?_⟩
    · rw [bytes_length, ← nats_length, ez, Prep.chunk, List.length_take, List.length_drop, lg]; omega
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
      exact lt _ (List.mem_of_mem_drop (List.mem_of_mem_take (ez ▸ List.mem_map_of_mem hu : u.val ∈ Prep.chunk g 1280 k)))
  · obtain ⟨a, k⟩ := a
    have ea : (named y.order)[k]? = some a := by simpa using List.mem_zipIdx_iff_getElem?.1 ha
    simp only [named, List.getElem?_map] at ea
    obtain ⟨v, ev, rfl⟩ := Option.map_eq_some_iff.1 ea
    obtain ⟨hk, ev'⟩ := List.getElem?_eq_some_iff.1 ev
    have lv := h.layout.2.accepts.1.2.2.2.2 v (List.mem_of_getElem? ev)
    have ck : (carries y.order)[k]! = v.val.map (·.isSome) := by simp [carries, ev]
    have new : Prep.IsNew (Prep.sideOf y.order 0)[k]! = true := by
      rw [(Prep.Join.first_part h.layout.2 hk).2]
      have : ((origins y.order)[k]!)[0]! = origin y.order k 0 := by
        simp [origins, carries, hk, ev', lv]
      rw [this, Prep.isNew_origin, ck]
      simp only [List.getElem?_map] at e
      obtain ⟨n, en, e⟩ := Option.map_eq_some_iff.1 e
      simp [en, Option.map_eq_none_iff.1 e]
    have : (k * (1 + p.stages.val), Prep.chunk g 1280 k) ∈ s.g.val.map fun a => (a.1.val, nats a.2.val) :=
      s1 ▸ List.mem_map_of_mem (List.mem_filter.2 ⟨List.mem_range.2 hk, new⟩)
    obtain ⟨z, hz, ez⟩ := List.mem_map.1 this
    exact ⟨z, hz, by simpa [lv] using congrArg Prod.fst ez⟩

theorem batch_spec (W : Words64) {aes} (S : Prep.Safe) (A : Aes X.toExt aes) (L : Batch.Aligns X.toExt) (h : Leading c) (hr : Room (board c))
    (m : Slice (alloc.vec.Vec U8)) : Coordinator.batch c m ⦃ _ c' => Leading c' ⦄ := by
  have R := (Coord.hosts_holds W c h.1 hr).2.2.2.2 m
  split at R
  · exact spec_mono R fun ⟨_, d⟩ x => (show d = c from x.2) ▸ h
  rename_i w v e
  obtain ⟨w', hw, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨v', hv, e⟩ := Option.map_eq_some_iff.1 e
  cases e
  obtain ⟨y, wy, sy, oy, gy⟩ := h.2.2 w hw v hv
  have O := (Prep.onWatch_holds W c.group h.1.group).2
  obtain ⟨⟨r, v'⟩, er, -, wy'⟩ := spec_imp_exists ((O v y wy).2.1 m)
  have R := R r v' er
  have K := ((staysArmed_holds c).2 _ h.2.1).2.2.2.2.2.2.2.2 w hw
  rcases r with out | why
  swap
  · exact spec_mono R fun ⟨_, d⟩ x => ends x.2 (Armed.fail_spec h.2.1).1 fail_work
  have sy' := Prep.Sees.round y (owned m.val) sy
  obtain ⟨a, ea⟩ := (S W aes A L).2 c.group _ h.1.group sy'
  obtain ⟨s, es, rel⟩ := spec_imp_exists ((O v' _ wy').2.2 a ea)
  have R := R s es
  rcases rel with @⟨s, a, rel⟩ | _
  swap
  · exact spec_mono R fun ⟨_, d⟩ x => leads x.2 (K.1 (some v')).1 fun z hz u hu => by
      cases hz; cases hu; exact ⟨_, wy', sy', oy, gy⟩
  · have fit : FitSeen w.order s := oy ▸ (show FitSeen y.order s from (Prep.leaves_holds W).2 c.group v' (y.round (owned m.val)).2 s a h.1.group wy' ea rel)
    dsimp only at R
    split at R
    · exact spec_mono R fun ⟨_, d⟩ x => ends x.2 (Armed.fail_spec h.2.1).1 fail_work
    · exact spec_mono (R fit) fun ⟨r, d⟩ x => ends x.2 (K.2 s fit (oy ▸ (show Fresh _ y.order s from
        fresh_of (y := (y.round (owned m.val)).2) wy' gy ea rel ‹_›))).1 rfl

theorem leadsOn_of (S : Prep.Safe) : LeadsOn := by
  intro W aes A L
  refine ⟨fun g terms setup s p a hg => spec_mono (Coord.founds_holds W g terms setup s p a hg) fun r hr c e => ?_, fun c h hr => ?_⟩
  · split at hr
    · obtain ⟨d, e', f, -, -, -, -, -, -, -, eb⟩ := hr
      cases e.symm.trans e'
      exact ⟨f, eb ▸ (staysArmed_holds _).1, fun w hw => by have := congrArg Board.work eb; simp only [board] at this; rw [this] at hw; cases hw⟩
    · cases e.symm.trans hr
  obtain ⟨armed, t1, t2, t3, t4, t5, t6, -⟩ := (staysArmed_holds c).2 _ h.2.1
  obtain ⟨h1, h2, h3, -⟩ := Coord.hosts_holds W c h.1 hr
  obtain ⟨k1, k2, k3⟩ := Coord.coordinates_holds W c h.1 hr
  exact ⟨spec_mono h1 fun ⟨_, d⟩ x => stays h x.2 t4 rfl, spec_mono h2 fun d x => ends x t5.1 fail_work, spec_mono h3 fun d x => ends x t6.1 rfl,
    spec_mono k2 fun ⟨_, d⟩ x => stays h x.2 t2 resume_work, fun ctx M => spec_mono (k1 ctx M) fun ⟨_, d⟩ x => stays h x.2 (t1 ..) (begin_work ..),
    fun m => ⟨spec_mono (k3 m).1 fun ⟨_, d⟩ x => stays h x.2 (t3 _).1 (approve_work _),
      spec_mono ((k3 m).2 armed) fun ⟨_, d⟩ x => stays h x.2 (t3 _).2 (round_work _), request_spec W h hr m, batch_spec W S A L h hr m⟩⟩

end Refine.NunatakCores.Proof.Joined
