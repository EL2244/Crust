import Refine.FrazilRobust.Proof.Coordinator.StartPure
import Refine.FrazilRobust.Proof.Coordinator.Books
import Refine.FrazilRobust.Proof.Story
/-! # The loops of start -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Bureau
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group)
open frazil.view (Name)
open seed_engine (Abort)
open seed_engine.keys (Terms)
open seed_engine.firm.claims (Roster)
open Common (Bytes Vec)
open frazil_robust.watch (Watch Next Inquiry Kept Stored)
open frazil_robust.coordinator (Coordinator Choice Blame Job Turn)
open frazil_robust.coordinator.run (Run Signer)
open frazil_robust.coordinator.trial (Exhibit)
open Refine.SeedEngineFirm (Board)
open Refine.Frazil.Script (word vec)

variable [X : frazil_robust.Ext] {g : Group} {t : Terms} {B : Board} {R : Roster} {a : ℕ} {β : Option (Course × Got)} {C : Coordinator}
  {O : Office} {E : Tagged} {r : Run} {c : Course}

omit X in
theorem vecTo_spec {α : Type} (v : alloc.vec.Vec α) (n : Usize) (h : n.val ≤ v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice α) v ⟨n⟩ ⦃ s => s.val = v.val.take n.val ⦄ :=
  spec_mono (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨n⟩ v.slice h) fun _ k => k.1
omit X in
theorem vecFrom_spec {α : Type} (v : alloc.vec.Vec α) (n : Usize) (h : n.val ≤ v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice α) v ⟨n⟩ ⦃ s => s.val = v.val.drop n.val ⦄ :=
  spec_mono (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨n⟩ v.slice h) fun _ k => k.1
omit X in
theorem count_up (x : U64) (h : x.val < 2 ^ 63) : (x + 1#u64 : Result U64) ⦃ r => r.val = x.val + 1 ⦄ := by step*
omit X in
theorem name_eq (x y : Name) : Name.Insts.CoreCmpPartialEqName.eq x y ⦃ b => (b = true ↔ ident x = ident y) ⦄ := by
  unfold Name.Insts.CoreCmpPartialEqName.eq
  rw [array_eq, bind_tc_ok]
  rw [ident_inj.eq_iff]
  cases x; cases y
  split <;> simp_all
omit X in
theorem has_name_spec (l : Slice Name) (x : Name) : coordinator.run.has_name l x ⦃ b => (b = true ↔ ident x ∈ l.val.map ident) ⦄ := by
  unfold coordinator.run.has_name coordinator.run.has_name_loop
  refine over_loop l.val _ (fun k (b : Bool) => b = true ↔ ident x ∈ k.map ident) _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' b hi e h
    simp only [coordinator.run.has_name_loop.body, e, bind_tc_ok]
    step as ⟨y, hy⟩
    step with name_eq y x as ⟨c, hc⟩
    exact ⟨_, rfl, by rw [Bool.or_eq_true, h, hc, ← hy, List.map_append, List.mem_append, List.map_singleton, List.mem_singleton, eq_comm]⟩
  · intro it it' b e h
    simp only [coordinator.run.has_name_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, h⟩
omit X in
theorem without_spec (l u : Slice Name) : coordinator.run.without l u ⦃ v => v.val.map ident = (l.val.map ident).filter (· ∉ u.val.map ident) ⦄ := by
  unfold coordinator.run.without coordinator.run.without_loop
  have := l.property
  refine over_loop l.val _ (fun k (v : alloc.vec.Vec Name) => v.val.map ident = (k.map ident).filter (· ∉ u.val.map ident) ∧ v.val.length ≤ k.length)
    _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' v hi e ⟨h, n⟩
    simp only [coordinator.run.without_loop.body, e, bind_tc_ok]
    rw [List.length_take] at n
    step as ⟨y, hy⟩
    step with has_name_spec u y as ⟨c, hc⟩
    rw [← hy, List.map_append, List.filter_append, ← h, List.map_singleton]
    split
    · exact (spec_ok _).2 ⟨_, rfl, by rw [List.filter_cons_of_neg (by simpa using hc.1 ‹_›)]; simp, by simp; omega⟩
    · step as ⟨y', hy'⟩
      step as ⟨w, hw⟩
      exact ⟨_, rfl, by rw [List.filter_cons_of_pos (by simpa using mt hc.2 ‹_›), hw, hy', ← hy]; simp, by simp [hw]; omega⟩
  · intro it it' b e h
    simp only [coordinator.run.without_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, h.1⟩
omit X in
theorem pairs_spec (u v : Slice Name) (n : Usize) (hu : n.val ≤ u.val.length) (hv : n.val ≤ v.val.length) :
    coordinator.run.pairs u v n ⦃ w => Desk.pairs w.val = ((u.val.map ident).zip (v.val.map ident)).take n.val ⦄ := by
  unfold coordinator.run.pairs coordinator.run.pairs_loop
  have := u.property
  refine index_loop _ (fun k (w : alloc.vec.Vec (Name × Name)) => w.val = (u.val.zip v.val).take k) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' w hi e h
    simp only [coordinator.run.pairs_loop.body, e, bind_tc_ok]
    have : w.val.length ≤ i.val := by simp [h]
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    step as ⟨z, hz⟩
    exact ⟨_, rfl, by rw [hz, h, take_step _ (by simp; omega), List.getElem_zip, hx, hy]⟩
  · intro it it' b e h
    simp only [coordinator.run.pairs_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by rw [h, List.zip_map, ← List.map_take]; rfl⟩
theorem silent_spec (W : Words64) (n : Usize) :
    coordinator.run.silent n ⦃ v => List.Forall₂ IsVoice v.val (.replicate n.val ⟨.replicate 5 ⟨[], []⟩, [], none, [], []⟩) ⦄ := by
  unfold coordinator.run.silent coordinator.run.silent_loop
  refine index_loop _ (fun k (v : alloc.vec.Vec Signer) => List.Forall₂ IsVoice v.val (.replicate k ⟨.replicate 5 ⟨[], []⟩, [], none, [], []⟩))
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' v hi e h
    simp only [coordinator.run.silent_loop.body, e, bind_tc_ok, Signer.new, bind_assoc]
    have : v.val.length = i.val := by simpa using h.length_eq
    have lt : v.val.length < Usize.max := by scalar_tac
    step with (opens_holds W).1 as ⟨s, hs⟩
    step with alloc.vec.Vec.push_spec v _ lt as ⟨w, hw⟩
    refine ⟨_, rfl, ?_⟩
    rw [hw, List.replicate_succ']
    refine List.rel_append h (.cons ⟨fun x m => (hs x m).2, ?_⟩ .nil)
    have : s.val.map both = .replicate 5 ⟨[], []⟩ := List.eq_replicate_iff.2 ⟨by simp, fun x m => by
      obtain ⟨y, my, rfl⟩ := List.mem_map.1 m; exact (hs y my).1⟩
    simp [this, nats]
  · intro it it' b e h
    simp only [coordinator.run.silent_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, h⟩
omit X in
theorem has_set_spec (l : Slice U32) (x : U32) : coordinator.run.has_set l x ⦃ b => (b = true ↔ x ∈ l.val) ⦄ := by
  unfold coordinator.run.has_set coordinator.run.has_set_loop
  refine over_loop l.val _ (fun k (b : Bool) => b = true ↔ x ∈ k) _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' b hi e h
    simp only [coordinator.run.has_set_loop.body, e, bind_tc_ok]
    step as ⟨y, hy⟩
    exact ⟨_, rfl, by rw [Bool.or_eq_true, h, ← hy, List.mem_append, List.mem_singleton, decide_eq_true_iff, eq_comm]⟩
  · intro it it' b e h
    simp only [coordinator.run.has_set_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, h⟩

/-- The free items of a kind. -/
theorem free_spec (h : St g t B R a β C O E) (k : Usize) (hk : k.val < 3) :
    Array.index_usize C.free k ⦃ v => v.val.map ident = O.free[k.val]! ∧ v.val.length < 2 ^ 41 ⦄ := by
  step as ⟨v, hv⟩
  have e : v.val.map ident = O.free[k.val]! := hv ▸ map_at! (f := fun x : alloc.vec.Vec Name => x.val.map ident) h.fields.free _ (by simpa using hk)
  have := h.inv.few
  have l := congrArg List.length e
  simp only [loose, List.length_append, List.length_map] at this l
  refine ⟨e, ?_⟩
  obtain c | c | c : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 := by omega
  all_goals rw [c] at l; omega
omit X in
abbrev digestsOf (v : alloc.vec.Vec (Digest × Name)) : List (Bytes × Ident) := v.val.map fun x => (bytes x.1.val, ident x.2)
theorem enter_spec (h : St g t B R a β C O E) {S i k} (hk : k < 2 ^ 20) (x : Name × Name) (s : story.Story) (d) (hy : Entered g O S i k (tale s, digestsOf d))
    (m : ident x.1 ∈ O.usable 0 S ∧ ident x.2 ∈ O.usable 1 S) : coordinator.run.Coordinator.enter C x s d ⦃ b s' d' =>
      b = true ∧ O.enter (tale s, digestsOf d) (ident x.1, ident x.2) = some (tale s', digestsOf d') ⦄ := by
  obtain ⟨u, v⟩ := x
  obtain ⟨i0, b, eb, has, fit, -⟩ := h.inv.usable (by omega) m.1
  obtain ⟨-, c, ec, has', fit', -⟩ := h.inv.usable (by omega) m.2
  obtain ⟨w, ew, -⟩ := h.inv.kept i0
  have W := h.ground.words; have M := h.ground.max
  unfold coordinator.run.Coordinator.enter Office.enter
  dsimp only at eb ec ew has has' ⊢
  simp only [eb, ec, ew, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq]
  step with stored_spec h u as ⟨o, ho⟩
  simp only [ho, eb, Option.map_some]
  step with stored_spec h v as ⟨o1, ho1⟩
  simp only [ho1, ec, Option.map_some]
  have ea : b.1.attempts.val[u.index.val]? = some (some w) := by
    rw [Office.kept, eb] at ew
    exact Option.join_eq_some_iff.1 ew
  obtain ⟨lt, ea⟩ := List.getElem?_eq_some_iff.1 ea
  have lt' : v.index.val < c.1.kits.val.length := fit'.2.2.2.1 ▸ (show (ident v).2 < _ by simpa using has'.2)
  step as ⟨o2, ho2⟩
  simp only [ho2, ea]
  have n1 := hy.sources.1; have n2 := hy.seats
  dsimp only at n1 n2
  step with ((tales_holds W).2.2 s).2.1 b.1.source (by omega) as ⟨j, s1, h1⟩
  obtain ⟨l, e1, n3, -⟩ := enter_sources (tale s) b.1.source
  have t1 : tale s1 = ((tale s).enter b.1.source).2 := congrArg (·.2) h1
  step with ((tales_holds W).2.2 s1).2.1 c.1.source (by rw [t1, e1]; simp; omega) as ⟨j', s2, h2⟩
  obtain ⟨l', e2, -⟩ := enter_sources (tale s1) c.1.source
  have t2 : tale s2 = ((tale s1).enter c.1.source).2 := congrArg (·.2) h2
  have : s2.positions.val.length = k := by
    have := congrArg (·.seats.length) (t2.trans e2)
    rw [t1, e1] at this
    simpa [tale, ← n2.1] using this
  have : d.val.length = k := by simpa using n2.2.1
  rw [clone_vec _ fun _ => rfl, bind_tc_ok]
  step as ⟨z, hz⟩
  step as ⟨p, hp⟩
  step as ⟨d', hd⟩
  rw [← h1, ← h2]
  simp [tale, hp, digestsOf, hd, pairIn, ident, List.getElem?_eq_getElem lt', hz]
theorem enter_all_spec (h : St g t B R a β C O E) {S i} (l : Slice (Name × Name)) (hl : l.val.length < 2 ^ 20) (s : story.Story) (d)
    (hy : Entered g O S i 0 (tale s, digestsOf d)) (m : ∀ x ∈ Desk.pairs l.val, x.1 ∈ O.usable 0 S ∧ x.2 ∈ O.usable 1 S) :
    coordinator.run.Coordinator.enter_all C l s d ⦃ b s' d' =>
      b = true ∧ (Desk.pairs l.val).foldlM O.enter (tale s, digestsOf d) = some (tale s', digestsOf d') ⦄ := by
  unfold coordinator.run.Coordinator.enter_all coordinator.run.Coordinator.enter_all_loop
  refine over_loop l.val _ (fun k (x : story.Story × _ × Bool) => x.2.2 = true ∧ Entered g O S i k.length (tale x.1, digestsOf x.2.1) ∧
    (Desk.pairs k).foldlM O.enter (tale s, digestsOf d) = some (tale x.1, digestsOf x.2.1)) _ _ _ (by simp) ⟨rfl, hy, rfl⟩ ?_ ?_
  · rintro j it it' ⟨s1, d1, _⟩ hj e ⟨rfl, h1, h2⟩
    simp only [coordinator.run.Coordinator.enter_all_loop.body, e, bind_tc_ok, if_true]
    step as ⟨x, hx⟩
    have mx := m (ident x.1, ident x.2) (List.mem_map.2 ⟨x, hx ▸ List.getElem_mem _, rfl⟩)
    step with enter_spec h (by simp; omega) x s1 d1 h1 mx as ⟨b, s2, d2, hb, h3⟩
    obtain ⟨z, ez, hz⟩ := h.inv.enter h1 mx
    rw [h3, Option.some.injEq] at ez
    exact ⟨_, rfl, hb, by rw [List.length_append, ez]; exact hz, by
      rw [← hx, Desk.pairs, List.map_append, List.foldlM_append, ← Desk.pairs, h2]; simpa using h3⟩
  · rintro it it' ⟨s1, d1, _⟩ e ⟨rfl, -, h2⟩
    simp only [coordinator.run.Coordinator.enter_all_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, rfl, h2⟩
theorem story_spec (h : St g t B R a β C O E) (S : U32) (coin : Name) (l : Slice (Name × Name)) (hl : l.val.length < 2 ^ 20)
    (mc : ident coin ∈ O.usable 2 S.val) (m : ∀ x ∈ Desk.pairs l.val, x.1 ∈ O.usable 0 S.val ∧ x.2 ∈ O.usable 1 S.val) {b}
    (e : O.stored (ident coin) = some b) : coordinator.run.Coordinator.story C S coin l ⦃ o => ∃ x, o = some x ∧
      (Desk.pairs l.val).foldlM O.enter (startTale S.val b.1.source (ident coin)) = some (tale x.1, digestsOf x.2) ⦄ := by
  unfold coordinator.run.Coordinator.story
  have W := h.ground.words
  step with (tales_holds W).2.1 S as ⟨s, hs⟩
  step with stored_spec h coin as ⟨o, ho⟩
  simp only [ho, e, Option.map_some, core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok]
  step with ((tales_holds W).2.2 s).2.1 b.1.source (by simp [hs, Tale.empty]) as ⟨j, s1, h1⟩
  have e1 : (tale { s1 with coin := (j, coin.index) }, digestsOf (.new _)) = startTale S.val b.1.source (ident coin) := by
    rw [startTale, ← hs, ← h1]; rfl
  step with enter_all_spec h l hl _ _ (e1 ▸ h.inv.entered mc e) m as ⟨c, s2, d, hc, h2⟩
  rw [if_pos hc, spec_ok, ← e1]
  exact ⟨_, rfl, h2⟩

end Refine.FrazilRobust.Proof.Bureau
