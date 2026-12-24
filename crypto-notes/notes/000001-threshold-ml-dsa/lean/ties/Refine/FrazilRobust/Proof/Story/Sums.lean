import Refine.FrazilRobust.Proof.Story.Opens
import Refine.SeedEngine.Proof.Fq.Ring
import Refine.SeedEngine.Proof.Hash.Residues
/-! Bytes and sums of open elements, and the sums on lanes. -/
namespace Refine.FrazilRobust.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open Refine.Frazil.Shelf (index_eq index_mut_eq push_eq slice_index_eq)
open Refine.SeedEngine.Proof (oracle_spec encodeK_spec dotK_spec plusF_spec scaleF_spec drawF_spec isF_zero)
open frazil_robust.story (Open Bunch)
open frazil.key (Group)
open Refine.Mldsa (Gives)
open Common (Bytes Vec)

theorem flatMap_length {α β : Type} (f : α → List β) (n : ℕ) (h : ∀ a, (f a).length = n) (l : List α) : (l.flatMap f).length = n * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, List.length_append, h, ih, List.length_cons]; ring
theorem kBytes_length (y : K) : (kBytes y).length = 32 := le_length ..
theorem open_put (W : Words64) {o y} (h : IsBoth o y) (hl : y.k.length + y.p.length < 2 ^ 32) (out : alloc.vec.Vec U8) (ho : out.val.length < 2 ^ 50) :
    Open.put o out ⦃ r => bytes r.val = bytes out.val ++ y.bytes ⦄ := by
  have := size_max W
  have := IsBoth.lengths h
  unfold Open.put Open.put_loop0 Open.put_loop1 Both.bytes
  rw [← IsBoth.k h, ← IsBoth.p h, elsK, Large.elsSix, List.flatMap_map, List.flatMap_map]
  refine spec_bind (put_loop o.k.val (fun a => kBytes (elK a)) _ (by simp) _ _ (fun i it it' x hi e l => ?_)
    fun it it' o e => by simp [Open.put_loop0.body, e]) fun a ha => ?_
  · rw [flatMap_length _ 32 (fun _ => kBytes_length _), kBytes_length] at l
    simp only [Open.put_loop0.body, e, bind_tc_ok, uncurry_apply_pair, index_eq _ _ hi]
    exact spec_bind (encodeK_spec _ _ (by omega)) fun w hw => (spec_ok _).2 ⟨_, rfl, hw⟩
  have la := congrArg List.length ha
  rw [List.length_append, flatMap_length _ 32 (fun _ => kBytes_length _), bytes_length, bytes_length] at la
  refine spec_mono (put_loop o.p.val (fun a => sixBytes (elSix a)) _ (by simp) _ _ (fun i it it' x hi e l => ?_)
    fun it it' o e => by simp [Open.put_loop1.body, e]) fun b hb => by rw [hb, ha, List.append_assoc]
  rw [flatMap_length _ 37 (fun _ => Large.sixBytes_length _)] at l
  simp only [Open.put_loop1.body, e, bind_tc_ok, uncurry_apply_pair, index_eq _ _ hi]
  exact spec_bind (Large.encodeSix_spec W _ _ (by omega) (h.2 _ (List.getElem_mem hi))) fun w hw => (spec_ok _).2 ⟨_, rfl, hw⟩
theorem dot_take {R : Type} [CommRing R] (a b : List R) (i : ℕ) (h : i < a.length) (h' : i < b.length) :
    dot (a.take (i + 1)) b = dot (a.take i) b + a[i] * b[i] := by
  induction i generalizing a b with
  | zero => rcases a with _ | ⟨x, a⟩ <;> rcases b with _ | ⟨y, b⟩ <;> first | exact absurd ‹_ < 0› (Nat.not_lt_zero _) | simp [dot]
  | succ i ih =>
    rcases a with _ | ⟨x, a⟩ <;> rcases b with _ | ⟨y, b⟩ <;> try exact absurd ‹_ < 0› (Nat.not_lt_zero _)
    have := ih a b (by simpa using h) (by simpa using h')
    simp only [dot, List.take_succ_cons, List.zipWith_cons_cons, List.sum_cons, List.getElem_cons_succ] at this ⊢
    rw [this, add_assoc]
theorem open_under {o y o' y'} (h : IsBoth o y) (h' : IsBoth o' y') (hk : y.k.length = y'.k.length) (hp : y.p.length ≤ y'.p.length) :
    Open.under o o' ⦃ a b => elK a = (y.under y').1 ∧ IsSix b (y.under y').2 ⦄ := by
  have := IsBoth.lengths h
  have := IsBoth.lengths h'
  unfold Open.under Open.under_loop Both.under
  step with Large.defaultSix_spec as ⟨z, hz⟩
  refine spec_bind (index_loop _ (fun k (x : seed_engine.large.Six) => IsSix x (dot (y.p.take k) y'.p)) (fun r => r.1 = o' ∧ IsSix r.2 (dot y.p y'.p)) _ _ _
    (by simp) (by simpa [dot] using hz) ?_ ?_) ?_
  · intro i it it' x hi e hx
    have hi : i.val < o.p.val.length := by simpa using hi
    have hi' : i.val < o'.p.val.length := by omega
    simp only [Open.under_loop.body, e, bind_tc_ok, uncurry_apply_pair, index_eq _ _ hi, index_eq _ _ hi']
    refine spec_bind (Large.timesSix_spec _ _ (h.2 _ (List.getElem_mem hi)) (h'.2 _ (List.getElem_mem hi'))) fun a ha =>
      spec_bind (Large.plusSix_spec _ _ hx.1 ha.1) fun b hb => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [dot_take _ _ _ (by omega) (by omega), ← hx.2]
    simpa [ha.2, ← IsBoth.p h, ← IsBoth.p h', Large.elsSix] using hb
  · intro it it' x e hx
    rw [List.take_of_length_le (by simp; omega)] at hx
    simp only [Open.under_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, rfl, hx⟩
  · rintro ⟨o2, x⟩ ⟨e, hx⟩
    obtain rfl : o' = o2 := e.symm
    simp only [uncurry_apply_pair]
    refine spec_bind (dotK_spec _ _ (by simp; omega)) fun k hk => (spec_ok _).2 ⟨?_, hx⟩
    simpa [IsBoth.k h, IsBoth.k h'] using hk
theorem open_add (W : Words64) {o y o' y'} (h : IsBoth o y) (hl : y.k.length + y.p.length < 2 ^ 32) (h' : IsBoth o' y') (hl' : y'.k.length + y'.p.length < 2 ^ 32)
    (b : Bunch) (i : Usize) (hb : OverP b.kind.val → i.val + b.count.val ≤ y'.p.length) : Open.add o o' b i ⦃ r =>
      IsBoth r (y ++ if OverP b.kind.val then ⟨[], (y'.p.drop i.val).take b.count.val⟩ else ⟨y'.k, []⟩) ⦄ := by
  have := size_max W
  have := IsBoth.lengths h
  have := IsBoth.lengths h'
  unfold Open.add
  by_cases c : OverP b.kind.val <;> simp only [over_eq, bind_tc_ok, c, decide_true, decide_false, if_true, if_false, Bool.false_eq_true]
  · have := hb c
    step as ⟨j, hj⟩
    step as ⟨s, hs, ls⟩
    replace hs : s.val = (o'.p.val.drop i.val).take b.count.val := by rw [hs, List.slice, hj]; simp
    refine spec_bind (extend_spec' _ (fun _ => rfl) _ _ (by simp only [Slice.length] at ls; omega)) fun v hv => (spec_ok _).2 ⟨both_ext (by simp [both, IsBoth.k h]) ?_, fun a ha => ?_⟩
    · simp [both, hv, hs, ← IsBoth.p h, ← IsBoth.p h', Large.elsSix, List.map_take, List.map_drop]
    · rcases List.mem_append.1 (hv ▸ ha) with m | m
      exacts [h.2 a m, h'.2 a (List.mem_of_mem_drop (List.mem_of_mem_take (hs ▸ m)))]
  · refine spec_bind (extend_spec' _ (fun _ => rfl) _ _ (by simp; omega)) fun v hv => (spec_ok _).2 ⟨both_ext ?_ (by simp [both, IsBoth.p h]), h.2⟩
    simp [both, hv, ← IsBoth.k h, ← IsBoth.k h', elsK]

theorem manyQ_split {t a b i l j} (e : manyBelowQ t (a + b) i = some (l, j)) :
    ∃ k, manyBelowQ t a i = some (l.take a, k) ∧ manyBelowQ t b k = some (l.drop a, j) := by
  induction a generalizing i l with
  | zero => exact ⟨i, rfl, by simpa using e⟩
  | succ a ih =>
    rw [Nat.add_right_comm, manyBelowQ] at e
    obtain ⟨x, e1, e2⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨⟨l', _⟩, e3, h⟩ := Option.map_eq_some_iff.1 e2
    cases h
    obtain ⟨k', e4, e5⟩ := ih e3
    exact ⟨k', by simp [manyBelowQ, e1, e4], e5⟩
theorem bundle_weights (W : Words64) (g : Group) (hp : Robust g.profile) (d : Digest) (i : Usize) (v : Slice U8) (χ)
    (e : chi g.profile (bytes d.val) i.val (bytes v.val) = some χ) : story.bundle_weights g d i v ⦃ r => elsF r.val = χ ∧ RedF r.val ⦄ := by
  have := size_max W
  have := hp.tabled.bundles_le
  obtain ⟨_, e1, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨⟨l, j⟩, e2, rfl⟩ := Option.map_eq_some_iff.1 e1
  clear e e1
  unfold story.bundle_weights story.bundle_weights_loop
  simp only [lift, bind_tc_ok]
  refine spec_bind (oracle_spec _ _ (by unfold Label; decide)) fun s hs => spec_bind (Proof.bundles_on hp.tabled) fun n hn => ?_
  replace hs : Gives s (oracle "frazil-robust/sums" (le 1 1 ++ bytes d.val ++ le 1 i.val ++ bytes v.val)) 0 := by
    rw [low8, show le 1 1 = [byte 1#u8] from rfl]; simpa [joined, parts] using hs
  generalize oracle _ _ = t at *
  rw [← hn] at e2 ⊢
  refine index_loop _ (fun k (x : mldsa.keccak.Stream × alloc.vec.Vec seed_engine.fq.F) => ∃ a, Gives x.1 t a ∧
    manyBelowQ t (11 * (n.val - k)) a = some (l.drop (11 * k), j) ∧ elsF x.2.val = (List.range k).map (fun n => fOf ((l.drop (11 * n)).take 11)) ∧ RedF x.2.val)
    _ _ _ _ (by simp) ⟨0, hs, e2, rfl, nofun⟩ ?_ ?_
  · rintro k it it' ⟨s, x⟩ hk e ⟨a, h1, h2, h3, h4⟩
    rw [show n.val - k.val = n.val - (k.val + 1) + 1 by omega, Nat.mul_succ, Nat.add_comm] at h2
    obtain ⟨a', d1, d2⟩ := manyQ_split h2
    obtain ⟨⟨f, s'⟩, ef, hf, g'⟩ := spec_imp_exists (drawF_spec s h1 d1)
    obtain ⟨w, ew, hw⟩ := push_eq x f (by have := congrArg List.length h3; simp [elsF] at this; omega)
    simp only [story.bundle_weights_loop.body, e, ef, ew, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, a', g', by rwa [List.drop_drop, ← Nat.mul_succ] at d2, ?_, fun y hy => ?_⟩
    · rw [hw, List.range_succ, List.map_append, ← h3]; simp [elsF, elF, hf]
    · rcases List.mem_append.1 (hw ▸ hy) with m | m
      · exact h4 y m
      · exact fun z hz => (SeedEngine.Proof.manyBelowQ_facts d1).2.1 _ (hf ▸ List.mem_map.2 ⟨z, List.mem_singleton.1 m ▸ hz, rfl⟩)
  · rintro it it' ⟨s, x⟩ e ⟨a, -, -, h3, h4⟩
    simp only [story.bundle_weights_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h3, h4⟩
theorem lane_sums (g : Group) (hp : Robust g.profile) (χ : Slice seed_engine.fq.F) (z : Slice U32) (hχ : RedF χ.val) (lχ : χ.val.length = bundles g.profile)
    (hz : Sized 1280 q z.val) : story.lane_sums g χ z ⦃ r => elsF r.val = laneSums g.profile (elsF χ.val) (nats z.val) ∧ RedF r.val ⦄ := by
  have := hp.tabled.bundles_le
  have := hp.tabled.lanes_le
  obtain ⟨n, en, hn⟩ := spec_imp_exists (Proof.lanes_on hp.tabled)
  unfold story.lane_sums story.lane_sums_loop laneSums
  simp only [en, bind_tc_ok, nats_length]
  simp only [← hn] at *
  refine spec_bind (alloc.vec.from_elem_spec _ _ n rfl) fun o ⟨ho, _⟩ => ?_
  refine index_loop _ (fun k (x : alloc.vec.Vec seed_engine.fq.F) => elsF x.val = (List.range n.val).map (fun s =>
    ∑ i ∈ Finset.range k with i % n.val = s, (elsF χ.val).getD (i / n.val) 0 * ((nats z.val)[i]! : ℕ)) ∧ RedF x.val) _ _ _ _ (by simp)
    ⟨by simp [ho, elsF, isF_zero.2], fun a ha => List.eq_of_mem_replicate (ho ▸ ha) ▸ isF_zero.1⟩ ?_ ?_
  · intro i it it' x hi e ⟨h1, h2⟩
    have hi : i.val < z.val.length := by simpa using hi
    have lx : x.val.length = n.val := by simpa [elsF] using congrArg List.length h1
    simp only [story.lane_sums_loop.body, e, bind_tc_ok, uncurry_apply_pair, slice_index_eq _ _ hi]
    obtain ⟨a, ea, ha⟩ := spec_imp_exists (Usize.rem_spec i (y := n) (by omega))
    obtain ⟨b, eb, hb⟩ := spec_imp_exists (Usize.div_spec i (y := n) (by omega))
    have la : a.val < x.val.length := by rw [ha, lx]; exact Nat.mod_lt _ (by omega)
    have lb : b.val < χ.val.length := by rw [hb, lχ, Nat.div_lt_iff_lt_mul (by omega), Nat.mul_comm]; have := hz.1; omega
    simp only [ea, eb, bind_tc_ok, index_eq _ _ la, slice_index_eq _ _ lb, index_mut_eq _ _ la, uncurry_apply_pair]
    refine spec_bind (scaleF_spec _ _ (hχ _ (List.getElem_mem lb)) (hz.2 _ (List.getElem_mem hi))) fun u hu =>
      spec_bind (plusF_spec _ _ (h2 _ (List.getElem_mem la)) hu.1) fun v hv => (spec_ok _).2 ⟨_, rfl, ?_, fun y hy => ?_⟩
    · rw [alloc.vec.Vec.set_val_eq, elsF, List.map_set, hv.2, hu.2, ← List.getElem_map elF (h := by simpa using la)]
      simp only [show x.val.map elF = _ from h1]
      refine List.ext_getElem (by simp) fun s s1 s2 => ?_
      simp only [List.getElem_set, List.getElem_map, List.getElem_range, Finset.range_add_one, Finset.filter_insert, ha]
      split_ifs with c
      · rw [Finset.sum_insert (by simp), add_comm, c]
        simp only [← hb]
        simp [elsF, lb, nats, hi, inF, res]
      · rfl
    · rcases List.mem_or_eq_of_mem_set (alloc.vec.Vec.set_val_eq .. ▸ hy) with m | rfl
      exacts [h2 y m, hv.1]
  · intro it it' x e h
    simpa [story.lane_sums_loop.body, e] using h

theorem opens : Opens := fun W => ⟨unsent_spec, fun l h => ⟨counts_spec W l h, open_pads W l h⟩, weights_spec W,
  fun _ _ h hl => ⟨open_put W h hl, fun _ _ h' hl' => ⟨open_under h h', open_add W h hl h' hl'⟩⟩, fun g hp => ⟨bundle_weights W g hp, lane_sums g hp⟩⟩

theorem lanesJoined : LanesJoined := by
  intro π Y p φ χ w z hl hφ hχ
  refine List.ext_getElem (by simp only [laneSums, hl, List.length_ofFn, List.length_map, List.length_range]) fun s h1 h2 => ?_
  simp only [List.getElem_ofFn, RobustTables.Firm.laneSums, laneSums, List.getElem_map, List.getElem_range, hl, map_sum, asList,
    List.length_ofFn, Finset.sum_filter]
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · rw [hχ, map_mul, hφ, getElem!_pos _ i.val (by simp only [List.length_ofFn]; exact i.isLt), List.getElem_ofFn, ZMod.natCast_zmod_val]
  · exact (map_zero φ).symm

end Refine.FrazilRobust.Proof
