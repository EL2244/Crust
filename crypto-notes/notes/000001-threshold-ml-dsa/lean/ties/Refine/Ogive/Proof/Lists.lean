import Refine.Ogive.Proof.Blocks.Keeper
import Refine.Ogive.Proof.Lists.Free
import Refine.Ogive.Proof.Lists.Hashes
import Refine.Ogive.Proof.Lists.Pick
import Refine.Ogive.Proof.Lists.Read
import Refine.Ogive.Proof.Sets.Parts
import Refine.Ogive.Proof.Sets.Sets
/-! # The calls of list.rs -/
noncomputable section
namespace Refine.Ogive
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed part
open Fips204 (part)
open Refine.Mldsa (Poly SignedPoly AllRed)
open Rime.Tie (vz In)
variable [X : ogive.Ext] {φ : Fns}

namespace Lists
theorem halves_spec (hX : Computes φ) (i : U16) (v : alloc.vec.Vec link.Link) {l : List Link} (h : List.Forall₂ IsLink v.val l)
    (hl : l.length ≤ 2) (d1 : Array U8 64#usize) :
    list.Keeper.listed_loop0 ⟨0#usize, alloc.vec.Vec.len v⟩ i v d1 (alloc.vec.Vec.with_capacity U8 64#usize) ⦃ r =>
      bytes r.val = l.flatMap (half φ · (bytes d1.val) i.val) ∧ r.val.length ≤ 64 ⦄ := by
  have e := h.length_eq; have := usize_big
  unfold list.Keeper.listed_loop0
  refine index_loop _ (fun k (r : alloc.vec.Vec U8) => bytes r.val = (l.take k).flatMap (half φ · (bytes d1.val) i.val) ∧
    r.val.length = 32 * k) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro k it it' out hk e' ⟨h1, h2⟩
    replace hk : k.val < v.val.length := by simpa using hk
    simp only [list.Keeper.listed_loop0.body, e', bind_tc_ok]
    step as ⟨g, hg⟩
    refine spec_bind (half_spec hX (hg ▸ rel_at h k.val hk) d1 i) fun w hw => ?_
    simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
      core.slice.index.SliceIndexRangeFullSlice.index, bind_tc_ok]
    refine spec_bind (extend_spec out _ (by simp; omega)) fun o ho => (spec_ok _).2 ⟨_, rfl, ?_, by rw [ho]; simp; omega⟩
    rw [ho, bytes_append, h1, List.take_add_one, List.getElem?_eq_getElem (e ▸ hk), List.flatMap_append, to_slice_val, hw]
    simp
  · rintro it it' out e' ⟨h1, h2⟩
    simp only [list.Keeper.listed_loop0.body, e', bind_tc_ok]
    rw [show (alloc.vec.Vec.len v).val = l.length by simp [e]] at h1 h2
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h1, by omega⟩
theorem listed_spec (hX : Computes φ) {x K y a} (h : IsKeeper x K) (hy : IsAsked y a) (hf : a.Fits) (hm : a.msg.length ≤ cap) :
    list.Keeper.listed x y ⦃ r x' => Moves IsKeeper Same (K.unlessRefused (K.listed φ a)) r x' ⦄ := by
  have refuse (hl : K.listed φ a = .error .refused) : (ok (.Err .Refused, x) : Result (Res (alloc.vec.Vec U8) × keeper.Keeper)) ⦃ r x' =>
      Moves IsKeeper Same (K.unlessRefused (K.listed φ a)) r x' ⦄ := by
    rw [hl]; exact (spec_ok _).2 ⟨rfl, h⟩
  have hy' := hy
  obtain ⟨y1, y2, y3, y4, y5, y6, y7⟩ := hy'
  have hg := h.s.group
  have ht := hg.terms
  have := usize_big
  unfold list.Keeper.listed
  refine spec_bind (pool_spec h y.pool) fun r hr => ?_
  rw [y5] at hr
  rcases hr.cases with ⟨n, m, rfl, hp, rfl⟩ | ⟨e, rfl, hp⟩
  swap
  · simp only [branch_err, bind_tc_ok, residual_err]
    obtain rfl : e = .Refused := why_inj.1 (Keeper.pool_error hp)
    exact refuse (by simp only [Keeper.listed, hp, step_err]; rfl)
  simp only [branch_ok, bind_tc_ok]
  refine spec_bind (pools_index h n (Keeper.pool_ok hp).1) fun p ⟨hq, _⟩ => ?_
  generalize hP : K.pools[n.val]! = P at hq
  have no1 (c : ¬ (a.set = P.set ∧ (∀ i, has a.approvers i → has a.set i) ∧ size a.approvers = K.s.g.τ.T ∧
      (if K.s.g.τ.form = .slots then 1 ≤ a.slots ∧ a.slots ≤ 8 else a.slots = 0) ∧ (K.s.g.τ.form = .three ∨ P.link.isSome))) :=
    refuse (by simp only [Keeper.listed, hp, step_ok, hP]; rw [need_neg c]; rfl)
  rw [form_eq, bind_tc_ok, ht.form]
  refine spec_bind (Pₘ := fun b => b = true ↔ if K.s.g.τ.form = .slots then 1 ≤ a.slots ∧ a.slots ≤ 8 else a.slots = 0) ?_ fun slots hs => ?_
  · have e8 : params.SLOTS.val = 8 := by unfold params.SLOTS; rfl
    rw [← y6]
    by_cases c : K.s.g.τ.form = .slots
    · simp only [form_slots, c, decide_true, if_true]
      split <;> refine (spec_ok _).2 ?_ <;> scalar_tac
    · simp only [form_slots, c, decide_false, if_false, Bool.false_eq_true]
      refine (spec_ok _).2 ?_
      scalar_tac
  rw [form_eq, bind_tc_ok, ht.form]
  refine spec_bind (Pₘ := fun z => z.1 = p ∧ (z.2 = true ↔ K.s.g.τ.form = .three ∨ P.link.isSome)) ?_ ?_
  · by_cases c : K.s.g.τ.form = .three
    · simp [c]
    · simp only [form_three, c, decide_false, if_false, Bool.false_eq_true, false_or, ← hq.link.1]
      exact (spec_ok _).2 ⟨rfl, by simp⟩
  rintro ⟨p', linked⟩ ⟨rfl, hk⟩
  dsimp only at hq hk
  simp only [Std.uncurry_apply_pair, lift, bind_tc_ok]
  refine spec_bind (Pₘ := fun b => b = true ↔ (∀ i, has a.approvers i → has a.set i) ∧ size a.approvers = K.s.g.τ.T) ?_ fun app ha => ?_
  · rw [← y1, ← y2, ← and_not_zero]
    split
    · rename_i c
      refine spec_bind (size_spec _) fun z hz => ?_
      simp only [group.Group.approvers, bind_tc_ok]
      refine (spec_ok _).2 ?_
      rw [← hz, ← ht.T]; simp [c, UScalar.eq_equiv]
    · rename_i c
      exact (spec_ok _).2 (by simp [c])
  split
  · rename_i c
    refine no1 fun k => ?_
    simp only [bne_iff_ne, ne_eq] at c
    exact c (UScalar.eq_of_val_eq (by rw [y1, hq.set.2.1, k.1]))
  rename_i c1
  replace c1 : a.set = P.set := by
    simp only [bne_iff_ne, ne_eq, not_not] at c1
    rw [← y1, c1, hq.set.2.1]
  split
  swap
  · rename_i c; exact no1 fun k => c (hk.2 k.2.2.2.2)
  rename_i c2
  split
  swap
  · rename_i c; exact no1 fun k => c (ha.2 ⟨k.2.1, k.2.2.1⟩)
  rename_i c3
  split
  swap
  · rename_i c; exact no1 fun k => c (hs.2 k.2.2.2.1)
  rename_i c4
  have yes1 := need_pos (And.intro c1 (And.intro (ha.1 c3).1 (And.intro (ha.1 c3).2 (And.intro (hs.1 c4) (hk.1 c2))))) Why.refused
  have lc : y.ctx.val.length = a.ctx.length := by rw [← y3]; simp
  have lm : y.msg.val.length = a.msg.length := by rw [← y4]; simp
  have := hf.ctx
  refine message_hash_then hX _ _ _ (by simp [lc]; omega) (by simp [lc, lm]; unfold cap at hm; omega) fun mu hmu => ?_
  rw [deref_val, deref_val, hg.names.2.2.2.2, show bytes y.ctx.val = a.ctx from y3, show bytes y.msg.val = a.msg from y4] at hmu
  refine spec_bind (contents_spec x h.free hy) fun r hr => ?_
  rcases r with cts | e
  swap
  · obtain ⟨rfl, k⟩ := hr
    simp only [branch_err, bind_tc_ok, residual_err]
    refine refuse ?_
    simp only [Keeper.listed, hp, step_ok, hP, yes1]
    by_cases c : a.attempts.Nodup
    · rw [need_pos c, step_ok, mapM_must, if_neg (by exact fun k' => k ⟨c, k'⟩)]; rfl
    · rw [need_neg c]; rfl
  obtain ⟨n1, n2, n3⟩ := hr
  simp only [branch_ok, bind_tc_ok]
  have lt : cts.val.length = a.attempts.length := by simpa using congrArg List.length n3
  have := hf.slots
  refine spec_bind (digest_spec hX hg _ hy (by omega) mu _ (by simp [lt])) fun d1 hd => ?_
  refine spec_bind (name_of_spec d1) fun nm hnm => spec_bind (room_for_list_spec h nm) fun b hb => ?_
  generalize hA : (a.attempts.map fun z => (found K.free a.set z).getD default) = A
  have eA : a.attempts.mapM (fun z => must .refused (K.free.find? (Names a.set z ·))) = .ok A := by
    rw [mapM_must, if_pos (by exact n2), ← hA]; rfl
  rw [deref_val, n3, hq.names.2.1, hmu, show (a.attempts.map fun z => ((found K.free a.set z).getD default).ct) = A.map (·.ct) by
    rw [← hA, List.map_map]; rfl] at hd
  rw [hnm] at hb
  split
  swap
  · rename_i c
    refine refuse ?_
    simp only [Keeper.listed, hp, step_ok, hP, yes1, need_pos n1, eA, ← hd]
    rw [need_neg fun k => c (hb.2 k)]; rfl
  rename_i c5
  have two : P.links.length ≤ 2 := by rw [hq.links.2.1]; split <;> omega
  refine spec_bind (halves_spec hX x.s.i _ hq.links.1 two d1) fun o1 ⟨g1, g2⟩ => ?_
  refine spec_bind (Pₘ := fun o => bytes o.val = bytes o1.val ++ P.link.elim [] (across φ K.s.g.τ.form · (bytes d1.val))) ?_ fun o2 g3 => ?_
  · rw [← hq.link.1]
    split
    · rename_i e; rw [e]; simp
    · rename_i k e
      rw [e]
      refine spec_bind (across_spec hX _ k d1) fun w hw => ?_
      simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
        core.slice.index.SliceIndexRangeFullSlice.index, bind_tc_ok]
      refine spec_mono (extend_spec o1 _ (by simp; omega)) fun o ho => ?_
      rw [ho, bytes_append, to_slice_val, hw, ht.form]; rfl
  replace y7 : y.attempts.val.map entryOf = a.attempts := y7
  refine spec_bind (take_named_spec x y.set y.attempts h.free (y7 ▸ n1) (by rw [y7, y1]; exact n2)) ?_
  rintro ⟨fr, att⟩ ⟨t1, t2, t3⟩
  simp only [Std.uncurry_apply_pair]
  rw [y7, y1] at t1 t2
  rw [hA] at t2
  refine spec_bind (stage_new_spec K.s.g.τ d1) fun st hst => spec_bind (chain_new_spec K.s.g.τ) fun ch hch => ?_
  have room := (hb.1 c5).1
  have ll := h.lists.1.length_eq
  step as ⟨ls, hls⟩
  have la : A.length = a.attempts.length := by rw [← hA]; simp
  have ly : y.attempts.val.length = a.attempts.length := by rw [← y7]; simp
  have l1 := t1.length_eq
  have load := h.load
  have s8 : a.slots ≤ 8 := by have := hs.1 c4; split at this <;> omega
  simp only [Keeper.listed, hp, step_ok, hP, yes1, need_pos n1, eA, ← hd, need_pos (hb.1 c5), step_pure]
  refine ⟨by rw [Keeper.unlessRefused, gave_ok, Same, g3, g1, h.s.party.1], ?_⟩
  dsimp only at t3 l1
  refine (h.setFree t1 (by omega)).pushList (l := ⟨_, _, _, _, _, A, .listed, [], _, 0, _, _⟩) ?_ room ?_ hls
  · exact ⟨⟨hnm, y5, rfl, hmu, rfl, rfl, rfl⟩, ⟨y6, s8⟩, ⟨t2, la ▸ hf.places.2⟩, ⟨rfl, Nat.zero_le _⟩, ⟨hst, by simp [Stage.new], by simp⟩,
      ⟨hch, by simp [Chain.new], by simp [Chain.new]⟩, by simp [Chain.new]⟩
  simp only [Keeper.load] at load ⊢
  omega
end Lists
omit X in
theorem Lists.vec_ne_slice (v : alloc.vec.Vec U8) (s : Slice U8) :
    alloc.vec.Vec.Insts.CoreCmpPartialEqShared0Slice.ne Global core.cmp.PartialEqU8 v s = ok (decide (bytes v.val ≠ bytes s.val)) := by
  unfold alloc.vec.Vec.Insts.CoreCmpPartialEqShared0Slice.ne core.cmp.sameList
  split
  · rw [core.cmp.listEq_lawful _ (by simp)]; simp [Functor.map]
  · rename_i c
    have : v.val ≠ s.val := fun e => c (by rw [e])
    simp [this, Functor.map]
theorem lists_claims (hX : Computes φ) : ListClaims φ IsKeeper where
  read := read_list_spec
  places _ _ := asked_places_spec
  approve x K b did gid i S ctx msg h hb := by
    unfold list.Keeper.list Keeper.list
    refine spec_bind (read_list_spec b) fun r hr => ?_
    rcases hr.cases with ⟨y, a, rfl, e, hy⟩ | ⟨w, rfl, e⟩
    swap
    · simp only [branch_err, bind_tc_ok, residual_err, e]
      exact (spec_ok _).2 ⟨rfl, h⟩
    obtain ⟨f, l⟩ := readList_fits e
    have no (c : ¬ (bytes did.val = K.s.g.did ∧ bytes gid.val = K.s.g.gid ∧ i.val = K.s.i ∧ a.set = S.val ∧ a.ctx = bytes ctx.val ∧
        a.msg = bytes msg.val)) :
        (ok (.Err .Refused, x) : Result (Res (alloc.vec.Vec U8) × keeper.Keeper)) ⦃ r y => Moves IsKeeper Same (K.unlessRefused (do
          need (bytes did.val = K.s.g.did ∧ bytes gid.val = K.s.g.gid ∧ i.val = K.s.i ∧ a.set = S.val ∧ a.ctx = bytes ctx.val ∧
            a.msg = bytes msg.val) .refused
          K.listed φ a)) r y ⦄ := by
      rw [need_neg c]; exact (spec_ok _).2 ⟨rfl, h⟩
    simp only [branch_ok, bind_tc_ok, e, step_ok, name_ne, Lists.vec_ne_slice, h.s.group.names.1, h.s.group.names.2.1, show bytes y.ctx.val = a.ctx from hy.2.2.1,
      show bytes y.msg.val = a.msg from hy.2.2.2.1, decide_eq_true_eq, bne_iff_ne]
    split
    · rename_i c; exact no fun k => c k.1
    rename_i c0
    split
    · rename_i c; exact no fun k => c k.2.1
    rename_i c1
    split
    · rename_i c; exact no fun k => c (UScalar.eq_of_val_eq (k.2.2.1.trans h.s.party.1.symm))
    rename_i c5
    split
    · rename_i c; exact no fun k => c (UScalar.eq_of_val_eq (hy.1.trans k.2.2.2.1))
    rename_i c2
    split
    · rename_i c; exact no fun k => c k.2.2.2.2.1
    rename_i c3
    split
    · rename_i c; exact no fun k => c k.2.2.2.2.2
    rename_i c4
    rw [need_pos ⟨not_not.1 c0, not_not.1 c1, by rw [not_not.1 c5, h.s.party.1], by rw [← hy.1, not_not.1 c2], not_not.1 c3, not_not.1 c4⟩,
      step_ok]
    exact Lists.listed_spec hX h hy f (l.trans (by simpa using hb))
  help x K b h hb := by
    unfold list.Keeper.help Keeper.help
    refine spec_bind (read_list_spec b) fun r hr => ?_
    rcases hr.cases with ⟨y, a, rfl, e, hy⟩ | ⟨w, rfl, e⟩
    swap
    · simp only [branch_err, bind_tc_ok, residual_err, e]
      exact (spec_ok _).2 ⟨rfl, h⟩
    obtain ⟨f, l⟩ := readList_fits e
    simp only [branch_ok, bind_tc_ok, e, step_ok]
    refine spec_bind (has_spec _ _) fun c hc => ?_
    rw [hy.2.1, h.s.party.1] at hc
    split
    · rename_i k
      rw [need_neg (not_not.2 (hc.1 k))]; exact (spec_ok _).2 ⟨rfl, h⟩
    · rename_i k
      rw [need_pos fun k' => k (hc.2 k'), step_ok]
      exact Lists.listed_spec hX h hy f (l.trans (by simpa using hb))
  decline x K b h := by
    unfold list.Keeper.decline Keeper.decline
    refine spec_bind (read_list_spec b) fun r hr => ?_
    rcases hr.cases with ⟨y, a, rfl, e, hy⟩ | ⟨w, rfl, e⟩
    swap
    · simp only [branch_err, bind_tc_ok, residual_err, e]
      exact (spec_ok _).2 ⟨rfl, h⟩
    simp only [branch_ok, bind_tc_ok, e, step_ok, step_pure]
    refine spec_bind (Lists.drop_named_spec x y.set y.attempts h.free) fun x' ⟨g1, g2⟩ => (spec_ok _).2 ⟨trivial, ?_⟩
    rw [show y.attempts.val.map Lists.entryOf = a.attempts from hy.2.2.2.2.2.2, hy.1] at g2
    rw [g1]
    have := Lists.less_le K.free a.set a.attempts
    have := h.load
    exact h.setFree g2 (by omega)
end Refine.Ogive
