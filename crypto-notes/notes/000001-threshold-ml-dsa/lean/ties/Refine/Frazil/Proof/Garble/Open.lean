import Refine.Frazil.Proof.Garble.Open.Keys
/-! # The coordinator's calls -/
noncomputable section
namespace Refine.Frazil.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Classical
open Common (Bytes)
open Refine.Mldsa (read Gives)
open frazil.profile (Profile)
open frazil.key (Group Share)
open frazil.small (Modulus)
open seed_engine (Abort)
attribute [-step] Proof.late_spec Proof.signs_spec Proof.all_spec Proof.folds_spec Proof.small_spec Proof.slot_spec
attribute [-step] Proof.held_spec Proof.primes_spec Proof.modulus_spec Proof.lanes_spec Proof.stored_lanes_spec Proof.bundles_spec
attribute [-step] Proof.first_cell_spec Proof.arc_spec Proof.piece_spec Proof.panel_spec Proof.garblers_spec Proof.row_panel_spec
attribute [-step] Proof.in_slot_spec Proof.order_fits_spec
attribute [local step] Proof.all_served Proof.folds_served Proof.small_served Proof.slot_served Proof.held_served Proof.primes_served Proof.modulus_served
attribute [local step] Proof.lanes_served Proof.bundles_served Proof.first_cell_served Proof.arc_served Proof.piece_served Proof.in_slot_served Proof.order_fits_served
set_option linter.unusedSectionVars false
variable [X : Ext] {p : Profile} {w : garble.Walk}

theorem open_spec (W : Words64) (g : Group) (h : InTwo g.profile) (l : garble.Left) (hl : FitTables g.profile (tablesOf l)) (batch : Digest)
    (a : Usize) (terms : Slice (alloc.vec.Vec U8)) (without : U64) {y}
    (e : openKeys g (bytes batch.val, a.val) (tablesOf l) (asBytes terms.val) = some y) :
    garble.open g (batch, a) l terms without ⦃ r => r.map (·.val.map (asKeys ·.val)) = y.map fun k => [k.1, k.2] ⦄ := by
  have := usize_big
  have sz := h.sizes
  have ⟨l4, l0, l1, l2, _⟩ := hl
  simp only [tablesOf, List.length_map] at l0 l1 l2 l4
  unfold garble.open garble.open_loop
  dsimp only
  step with walk_new_spec W h as ⟨w, hw⟩
  step as ⟨all, ha⟩
  have la : all.val.length = late g.profile + 1 := by rw [← l0, ← ha, nats_length]
  step with sums_spec W h hw terms as ⟨o, ho⟩
  unfold openKeys at e
  dsimp only at e
  rw [← ho] at e
  cases o with
  | none =>
    obtain rfl : none = y := by simpa using e
    simp
  | some s =>
  obtain ⟨v, labels⟩ := s
  obtain ⟨s1, s2⟩ := sumTerms_facts h ho.symm
  simp only [Option.map_some, Option.elim_some, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
  obtain ⟨K, hK, rfl⟩ := e
  obtain ⟨lK, hK⟩ := mapM_some hK
  have lK : K.length = late g.profile + 1 := by simpa [tablesOf, l0] using lK
  simp only [branch_some, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (index_loop _ (fun k (s : alloc.vec.Vec (Array U8 32#usize) × Bool) => s.1.val.length ≤ k ∧
      (if s.2 then some (asKeys s.1.val) else none) = (K.take k).mapM id)
    (fun s => (if s.2 then some (asKeys s.1.val) else none) = K.mapM id) _ _ _ (by simp) ⟨by simp, by simp⟩ ?_ ?_) ?_
  · rintro j it it' ⟨keys, good⟩ hj e ⟨h1, h2⟩
    dsimp only at h1 h2
    have hj : j.val < late g.profile + 1 := by simpa [la] using hj
    have ll : labels.val.length = 5 * (late g.profile + 1) := by simpa using s1
    simp only [garble.open_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨i, ei⟩
    step as ⟨t, et⟩
    have lt : t.val.length = garbledBytes g.profile := by simpa using l2 (bytes t.val) (List.mem_map_of_mem (et ▸ List.getElem_mem _))
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨x, ex, lx⟩
    have lx : x.val.length = 5 := by have : x.val.length = i3.val - i1.val := lx; omega
    have key := hK j.val (by simp [tablesOf, l0, hj])
    have k1 : i.val = (rising l.garblers.val)[j.val] := by simp [← ha, nats, ei]
    have k2 : (asBytes l.garbled.val)[j.val]! = bytes t.deref.val := by rw [asBytes_get _ (by omega), ← et, deref_val]
    have k3 : ((labels.val.map (nats ·.val)).drop (5 * j.val)).take 5 = x.val.map (nats ·.val) := by
      rw [ex, List.slice, ← e1, show i3.val - i1.val = 5 by omega, List.map_take, List.map_drop]
    simp only [tablesOf, List.getElem_zipIdx, Nat.zero_add, ← k1, k3] at key
    rw [k2] at key
    have small : ∀ z ∈ x.val, ∀ c ∈ z.val, c.val < 2 ^ 32 := fun z hz c hc => by
      have : z ∈ labels.val := by rw [ex, List.slice] at hz; exact List.mem_of_mem_drop (List.mem_of_mem_take hz)
      have := s2 _ (List.mem_map_of_mem this) _ (List.mem_map_of_mem hc)
      omega
    refine spec_bind (walk_to_spec W h hw ⟨g.kid, batch, a⟩ i t.deref v x (by rw [deref_val, lt, garbledBytes]; omega) lx.ge small key)
      fun r hr => ?_
    have cut : K.take (j.val + 1) = K.take j.val ++ [r.map (bytes ·.val)] := by
      rw [hr, List.take_add_one, List.getElem?_eq_getElem (by omega), getElem!_pos K _ (by omega)]; rfl
    rw [cut, List.mapM_append, ← h2]
    unfold garble.put_key
    cases r with
    | none => cases good <;> simp <;> omega
    | some k =>
      simp only [bind_assoc_eq]
      step as ⟨keys', ek⟩
      refine ⟨_, rfl, by simp [ek]; omega, ?_⟩
      cases good <;> simp [ek]
  · rintro it it' ⟨keys, good⟩ e ⟨-, h2⟩
    simp only [garble.open_loop.body, e, bind_tc_ok]
    rw [List.take_of_length_le (by simp [la, lK])] at h2
    exact (spec_ok _).2 ⟨_, rfl, h2⟩
  rintro ⟨keys, good⟩ hk
  dsimp only at hk
  rw [← hk]
  cases good with
  | false => simp
  | true =>
  have lk : keys.val.length = late g.profile + 1 := by
    have := (mapM_some hk.symm).1
    simpa [lK] using this
  simp only [uncurry_apply_pair, if_true]
  step with end_spec h hw v as ⟨d, hd⟩
  have lt := endOf_lt h v.val
  have lr : w.arcs.val.length = lastPrime g.profile := by simpa using congrArg List.length hw.arcs
  step as ⟨i, ei⟩
  have ei : i.val = arcOf g.profile (endOf g.profile v.val) := by
    have := congrArg (·[d.val]?) hw.arcs
    simpa [ei, hd, lt, lr, nats] using this
  step with uncover_spec W h l hl ⟨g.kid, batch, a⟩ i keys.deref without (ei ▸ arcOf_lt h _) (by simpa using lk) as ⟨seeds, e1, e2⟩
  step with keys_of_spec W h l hl ⟨g.kid, batch, a⟩ seeds.deref 0#usize (by decide) (by simp [e2]) as ⟨k0, e3⟩
  step with keys_of_spec W h l hl ⟨g.kid, batch, a⟩ seeds.deref 1#usize (by decide) (by simp [e2]) as ⟨k1, e4⟩
  simp only [deref_val, e1, ei] at e3 e4
  simp [e3, e4, nameOf]
/-- Each list of keys has one key of 64 bytes for each holder. -/
theorem openKeys_sizes {g x L terms k} (e : openKeys g x L terms = some (some k)) : k.1.length = g.profile.n.val ∧
    k.2.length = g.profile.n.val ∧ ∀ b ∈ k.1 ++ k.2, b.length = 64 := by
  unfold openKeys at e
  dsimp only at e
  cases c : sumTerms g.profile terms with
  | none => simp [c] at e
  | some s =>
    simp only [c, Option.elim_some, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Option.map_eq_some_iff] at e
    obtain ⟨_, -, _, -, rfl⟩ := e
    refine ⟨by simp [keysOf], by simp [keysOf], fun b hb => ?_⟩
    rcases List.mem_append.1 hb with hb | hb <;> obtain ⟨l, -, rfl⟩ := List.mem_map.1 hb <;> simp [keyOf]
theorem opens_holds : Opens := fun W _ h => ⟨fun τ a parts => keep_spec W h τ a parts, fun _ terms hw => sums_spec W h hw terms,
  fun l hl => ⟨left_bytes_spec h l hl, fun _ n g table v labels _ hw ht h5 hx e => walk_to_spec W h hw n g table v labels ht h5 hx e,
    fun n i keys without hi hk => spec_mono (uncover_spec W h l hl n i keys without hi hk) fun _ x => x.1,
    fun n seeds b => keys_of_spec W h l hl n seeds b,
    fun g batch a terms without _ hg e => by subst hg; exact open_spec W g h l hl batch a terms without e⟩⟩

end Refine.Frazil.Proof
