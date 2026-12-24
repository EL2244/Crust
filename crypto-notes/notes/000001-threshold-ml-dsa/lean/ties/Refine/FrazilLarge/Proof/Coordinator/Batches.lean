import Refine.FrazilLarge.Proof.Coordinator.Fields
import Refine.FrazilLarge.Proof.Coordinator.Ends
import Refine.FrazilLarge.Proof.Commit
import Refine.LargeEngine.Proof.Keys
import Refine.SeedEngine.Proof.Wire
/-! # Batches -/
noncomputable section
namespace Refine.FrazilLarge.Desk
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.items (Order Seat)
open frazil_large.key (Group)
open frazil_large.coordinator (Coordinator)
open large_engine.relay (Relay)
open seed_engine (Abort)
open Common (Bytes Vec)
open Refine.Frazil (Ident nameBytes)
open Refine.LargeEngine.Proof (bang nats_getD!)
open Refine.LargeEngine.Proof.Gauss (sget vget vput aget aput bang_set bang_replicate)
open View (vat vlend)
open large_engine.keys (Request)
variable [W : Fact Words64] {c : Coordinator}

omit W in
theorem arr_bytes (a : Digest) : arr 64#usize (fix _ (bytes a.val)) = a := bytes_eq.1 (by rw [bytes_arr, ofFn_fix _ _ (by simp)])
theorem seat_of_spec (h : FitDesk c) (o : Order) : Coordinator.seat_of c o ⦃ r => r = ((board c).seat c.group o).elim (.Err .Order) .Ok ⦄ := by
  unfold Coordinator.seat_of Board.seat
  refine spec_bind (load_spec h) fun l hl => spec_bind (Calls.Order.attempts_spec o) fun b hb => ?_
  split <;> rename_i k
  · rw [if_pos (hb.1 k), ← hl]
    cases l <;> simp [arr_bytes, board]
  · rw [if_neg (mt hb.2 k), ← zero_digest]
    simp only [Option.map_some, arr_bytes]; exact (spec_ok _).2 rfl
omit W in
theorem salts_loop (m : Messages) (v : alloc.vec.Vec Digest) (hv : v.val.length = m.val.length) :
    Coordinator.request_loop ⟨0#usize, m.len⟩ m v true ⦃ r g => (g = true ↔ ∀ x ∈ m.val, x.val.length = 64) ∧ (g = true → digests r = owned m.val) ⦄ := by
  unfold Coordinator.request_loop
  refine index_loop _ (fun k (s : alloc.vec.Vec Digest × Bool) => s.1.val.length = m.val.length ∧ (s.2 = true ↔ ∀ x ∈ m.val.take k, x.val.length = 64) ∧
    (s.2 = true → (digests s.1).take k = owned (m.val.take k))) _ _ _ _ (by simp) (by simp [hv, owned]) ?_ ?_
  · rintro j it it' ⟨o, g⟩ hj e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    have hj : j.val < m.val.length := by simpa using hj
    simp only [Coordinator.request_loop.body, e, bind_tc_ok, uncurry_apply_pair, slice_at m j hj, lend_eq o j (by omega), lift, Array.to_slice_mut]
    rw [take_succ _ hj, List.forall_mem_append, List.forall_mem_singleton, ← h2]
    split <;> rename_i k
    · have k : g = true ∧ m.val[j.val].val.length = 64 := by simpa [UScalar.eq_equiv] using k
      refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ _ (by simp [k.2])) ?_
      rintro _ rfl
      refine (spec_ok _).2 ⟨_, rfl, by simp [h1], by simp [k], fun _ => ?_⟩
      rw [take_succ _ (by simp [digests]; omega), owned, List.map_append, ← owned, ← h3 k.1]
      simp [digests, List.take_set_of_le, Array.from_slice_val o.val[j.val] m.val[j.val].deref (by simp [k.2])]
    · exact (spec_ok _).2 ⟨_, rfl, h1, by simpa [UScalar.eq_equiv] using k, nofun⟩
  · rintro it it' ⟨o, g⟩ e ⟨h1, h2, h3⟩
    simp only [Coordinator.request_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    rw [List.take_of_length_le (l := m.val) (by simp)] at h2 h3
    exact (spec_ok _).2 ⟨_, rfl, h2, fun u => by rw [← h3 u, List.take_of_length_le (by simpa [digests] using h1.le)]⟩
theorem whole_spec (p : Profile) (hp : Seated p) (n : Usize) (hn : n.val ≤ 576) (m : Messages) (hm : m.val.length = p.terms.n.val) :
    coordinator.whole p n m ⦃ r => (r = true ↔ ∀ j < p.terms.n.val, (owned m.val)[j]!.length = ∑ a ∈ Finset.range n.val, commitBytes p a j) ⦄ := by
  have := usize_big
  unfold coordinator.whole coordinator.whole_loop0
  refine spec_mono (all_loop _ (fun j => (owned m.val)[j]!.length = ∑ a ∈ Finset.range n.val, commitBytes p a j) _ _ _ (by simp) ?_ ?_) fun r hr => by simpa using hr
  · intro j it it' x _ hj e
    simp only [coordinator.whole_loop0.body, e, bind_tc_ok, uncurry_apply_pair, slice_at m j (by omega)]
    unfold coordinator.whole_loop0_loop0
    refine spec_bind (index_loop _ (fun k (l : Usize) => l.val = ∑ a ∈ Finset.range k, commitBytes p a j.val ∧ l.val ≤ 2 ^ 13 * k)
      (fun l => l.val = ∑ a ∈ Finset.range n.val, commitBytes p a j.val) _ _ _ (by simp) (by simp) ?_ ?_) fun l hl => ?_
    · rintro a it it' l ha e ⟨h1, h2⟩
      have := Commit.commitBytes_lt (Commit.sizes hp) a.val j.val
      simp only [coordinator.whole_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
      refine spec_bind (Commit.sent_bytes_spec p a j hp (by omega) hj) fun s hs => spec_bind (Usize.add_spec (by omega)) fun l' hl => ?_
      exact (spec_ok _).2 ⟨_, rfl, by rw [hl, h1, hs, Finset.sum_range_succ], by omega⟩
    · rintro it it' l e h
      simp only [coordinator.whole_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, h.1⟩
    · exact (spec_ok _).2 ⟨_, rfl, by rw [owned_at (by omega), ← hl]; simp [UScalar.eq_equiv]⟩
  · intro it it' x e
    simp [coordinator.whole_loop0.body, e]
/-- The place of attempt a in the message of holder j. -/
abbrev startAt (p : Profile) (a j : ℕ) : ℕ := ∑ i ∈ Finset.range a, commitBytes p i j
theorem cut_loop (p : Profile) (hp : Seated p) (x : view.Name) (hx : x.index.val < 2 ^ 32) (m : Messages) (hm : m.val.length = p.terms.n.val)
    (room : ∀ j < p.terms.n.val, startAt p (x.index.val + 1) j ≤ (owned m.val)[j]!.length) (s : Slice Usize)
    (hs : nats s.val = (List.range p.terms.n.val).map (startAt p x.index.val)) :
    Coordinator.sum_loop0 ⟨0#usize, p.terms.n⟩ m s p.t p.terms.n p.terms.f p.terms.slots p.terms.base p.terms.numbers p.panels p.digits p.chain
      p.groups p.absent p.few x (alloc.vec.Vec.new _) ⦃ s' y v => y = x ∧ nats s'.val = (List.range p.terms.n.val).map (startAt p (x.index.val + 1)) ∧
        owned v.val = (owned m.val).mapIdx fun j y => cutAt y (startAt p x.index.val j) (commitBytes p x.index.val j) ⦄ := by
  have := usize_big
  have := hp.sizes
  unfold Coordinator.sum_loop0
  refine index_loop _ (fun k (z : Slice Usize × alloc.vec.Vec (alloc.vec.Vec U8)) =>
    nats z.1.val = (List.range p.terms.n.val).map (fun j => startAt p (if j < k then x.index.val + 1 else x.index.val) j) ∧
    owned z.2.val = (List.range k).map fun j => cutAt (owned m.val)[j]! (startAt p x.index.val j) (commitBytes p x.index.val j))
    _ _ _ _ (by simp) ⟨by simpa using hs, rfl⟩ ?_ ?_
  · rintro j it it' ⟨u, v⟩ hj e ⟨h1, h2⟩
    dsimp only at h1 h2
    have lu : u.val.length = p.terms.n.val := by simpa using congrArg List.length h1
    have lv : v.val.length = j.val := by simpa using congrArg List.length h2
    have old : (u.val[j.val]'(by omega)).val = startAt p x.index.val j.val := by
      simpa [nats] using List.getElem_of_eq h1 (i := j.val) (by simp; omega)
    have r := room _ hj
    have := m.val[j.val].property
    rw [startAt, Finset.sum_range_succ, owned_at (by omega), bytes_length, ← startAt, ← old] at r
    simp only [Coordinator.sum_loop0.body, e, bind_tc_ok, uncurry_apply_pair, slice_at m j (by omega), slice_at u j (by omega), to_vec_eq]
    refine spec_bind (Commit.sent_bytes_spec p x.index j hp hx hj) fun l hl => ?_
    obtain ⟨b, eb, hb⟩ := spec_imp_exists (Usize.add_spec (x := u.val[j.val]) (y := l) (by omega))
    simp only [eb, bind_tc_ok, LargeEngine.Proof.Gauss.sput u j b (by omega)]
    refine spec_bind (cut_range _ _ b hb (by omega)) fun w ⟨w1, _⟩ => spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun v' hv => ?_
    refine (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · rw [nats, Slice.set_val_eq, List.map_set, ← nats, h1]
      refine List.ext_getElem (by simp) fun i a _ => ?_
      simp only [List.getElem_set, List.getElem_map, List.getElem_range]
      split
      · subst i; rw [if_pos (by omega), hb, old, hl, startAt, startAt, Finset.sum_range_succ]
      · rw [if_congr (show i < j.val + 1 ↔ i < j.val by omega) rfl rfl]
    · rw [List.range_succ, List.map_append, ← h2, hv, List.map_singleton, owned_at (by omega), ← old, ← hl, ← w1]; simp [owned, alloc.vec.Vec.val]
  · rintro it it' ⟨u, v⟩ e ⟨h1, h2⟩
    simp only [Coordinator.sum_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, rfl, h1.trans (List.map_congr_left fun j hj => by rw [if_pos (List.mem_range.1 hj)]), h2.trans ?_⟩
    exact List.ext_getElem (by simp [hm]) fun j a b => by simp only [List.getElem_mapIdx, List.getElem_map, List.getElem_range]; rw [bang]
omit W in
theorem widen_loop (w : alloc.vec.Vec U16) (v : alloc.vec.Vec U32) (hv : v.val = []) :
    Coordinator.sum_loop1 ⟨0#usize, w.len⟩ w v ⦃ r => nats r.val = nats w.val ⦄ := by
  have := w.property
  unfold Coordinator.sum_loop1
  refine spec_mono (push_loop (·.val) (fun i => (w.val[i]!).val) _ _ _ ?_ fun it it' o e => by simp [Coordinator.sum_loop1.body, e]) fun r hr => ?_
  · intro i it it' o hi e lo _
    have hi : i.val < w.val.length := by simpa using hi
    simp only [Coordinator.sum_loop1.body, e, bind_tc_ok, uncurry_apply_pair, vget w i hi, lift]
    exact spec_bind (alloc.vec.Vec.push_spec _ _ (by simp [hv] at lo; omega)) fun o' ho => (spec_ok _).2 ⟨_, _, rfl, ho, by scalar_tac⟩
  · rw [nats, hr, hv, nats]
    conv_rhs => rw [← map_range w.val, List.map_map]
    simp [Function.comp_def]
omit W in
variable [X : frazil.Ext] in
theorem sum_spec (hX : Real X) (c : Coordinator) (hg : FitGroup c.group) (p : Profile) (hp : Part c.group.profile p) (x : view.Name)
    (hx : x.index.val < 2 ^ 32) (m : Messages) (hm : m.val.length = p.terms.n.val)
    (room : ∀ j < p.terms.n.val, startAt p (x.index.val + 1) j ≤ (owned m.val)[j]!.length) (s : Slice Usize)
    (hs : nats s.val = (List.range p.terms.n.val).map (startAt p x.index.val)) (made : alloc.vec.Vec (view.Name × coordinator.Kept))
    (lm : made.val.length < 2 ^ 16) (out : alloc.vec.Vec U8) (lo : out.val.length < 2 ^ 40) :
    Coordinator.sum c (p, x) m s made out ⦃ r s' made' out' => nats s'.val = (List.range p.terms.n.val).map (startAt p (x.index.val + 1)) ∧
      match keptAt c.group p (bytes x.batch.val) (owned m.val) x.index.val with
      | .ok y => r = .Ok () ∧ (∃ k, made'.val = made.val ++ [(x, k)] ∧ (ident x, held k) = y ∧ FitKept c.group.profile y.2) ∧
        bytes out'.val = bytes out.val ++ pack 14 y.2.w ∧ out'.val.length = out.val.length + 2688
      | .error e => r = .Err e ⦄ := by
  have : Fact Words64 := ⟨hX.words⟩
  have := usize_big
  simp only [Coordinator.sum, uncurry_apply_pair]
  refine spec_bind (cut_loop p (hp.seated hg.row) x hx m hm room s hs) ?_
  rintro ⟨s', _, v⟩ ⟨rfl, h1, h2⟩
  refine spec_bind (sums_holds hX c.group p _ v.deref hg hp hx (by simpa [hm] using congrArg List.length h2)) fun r hr => ?_
  rw [deref_val, h2] at hr
  rw [keptAt]
  generalize addParts _ _ _ _ = y at hr
  rcases r with ⟨e, w⟩ | a <;> rcases y with a' | ⟨E, D⟩ <;> try exact hr.elim
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    exact (spec_ok _).2 ⟨h1, congrArg _ hr⟩
  obtain ⟨he, hw⟩ : nats e.val = List.ofFn (fun i => (E i).val) ∧ nats w.val = List.ofFn fun i => (D i).val := hr
  have lw : w.val.length = 1536 := by rw [← nats_length, hw, List.length_ofFn]
  have low : ∀ x ∈ List.ofFn fun i => (D i).val, x < 2 ^ 14 := List.forall_mem_ofFn_iff.2 fun i => ZMod.val_lt _
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (widen_loop w _ (by simp)) fun z hz => ?_
  have lz := congrArg List.length hz
  refine spec_bind (SeedEngine.Proof.put_values_spec hX.words out _ _ (by omega) (by simp at lz ⊢; omega) (by simp)
    fun u hu => low _ (hw ▸ hz ▸ List.mem_map_of_mem (by simpa using hu))) fun o ho => ?_
  rw [deref_val, hz, hw] at ho
  have ho : bytes o.val = bytes out.val ++ pack 14 (List.ofFn fun i => (D i).val) := ho
  have lo' : o.val.length = out.val.length + 2688 := by
    rw [← bytes_length, ho, List.length_append, bytes_length, pack, le_length, List.length_ofFn]
  refine spec_bind (cut_from o _ (by simp; omega)) fun t ht => spec_bind (View.attempt_spec _ t) fun d hd => ?_
  rw [ht, bytes_drop, ho, List.drop_left' (by simp)] at hd
  refine spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun made' hmade => (spec_ok _).2 ⟨h1, rfl, ⟨_, hmade, ?_, ?_⟩, by dsimp only; exact ho, lo'⟩
  · simp only [held, he, hw, hd]; rfl
  · unfold FitKept
    dsimp only
    exact ⟨⟨by rw [List.length_ofFn], List.forall_mem_ofFn_iff.2 fun i => ZMod.val_lt _⟩, ⟨by rw [List.length_ofFn], low⟩, hp.slots_le hg.row⟩

end Refine.FrazilLarge.Desk
