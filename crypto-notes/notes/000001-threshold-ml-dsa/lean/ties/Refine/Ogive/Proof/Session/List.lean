import Refine.Ogive.Proof.Session.Base
import Refine.Ogive.Proof.Session.Request
import Refine.Ogive.Proof.Lists.Read
import Refine.Ogive.Proof.Lists.Hashes
import Refine.Ogive.Proof.Bytes.Lists
/-! # The List request -/
noncomputable section
namespace Refine.Ogive.Sess
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed part
open Fips204 (part)
open Desk (vec_index vec_at rel_get)
variable [X : ogive.Ext] {φ : Fns} {y : coordinator.Coordinator} {c : Coordinator}

abbrev Names := alloc.vec.Vec (Array U8 16#usize)
def names (v : Names) : List Bytes := v.val.map (bytes ·.val)
theorem byte_le (x : U8) {k : ℕ} (h : x.val = k) : bytes [x] = le 1 k := by rw [← h, le_one]; rfl
theorem cast_byte (x : Usize) (h : x.val < 256) : (UScalar.cast .U8 x).val = x.val := by
  rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt h
theorem number_spec (pools : Names) (p : Array U8 16#usize) (h : pools.val.length < 255) (o : Opened) (ho : bytes p.val = o.pool) :
    session.number pools p ⦃ i r => names r = addName (names pools) o ∧ i.val = (addName (names pools) o).idxOf o.pool ⦄ := by
  have ln : (names pools).length = pools.val.length := by simp [names]
  have top := List.idxOf_le_length (a := o.pool) (l := names pools)
  have get (k : ℕ) (hk : k < pools.val.length) : (names pools)[k]'(by omega) = bytes (pools.val[k]!).val := by
    simp [names, getElem!_pos pools.val k hk]
  unfold session.number session.number_loop
  refine spec_bind (Pₘ := fun a : Usize => a.val = (names pools).idxOf o.pool) (loop.spec_decr_nat (fun x => pools.val.length - x.val)
    (fun x => x.val ≤ (names pools).idxOf o.pool) _ _ _ (fun a ha => ?_) (by simp)) fun a ha => ?_
  · unfold session.number_loop.body
    dsimp only
    split
    · rename_i k
      have k : a.val < pools.val.length := by scalar_tac
      refine spec_bind (vec_index _ a k) fun u hu => ?_
      rw [name_ne, ho, hu, ← get _ k, bind_tc_ok]
      split
      · rename_i n
        have n : (names pools)[a.val]'(by omega) ≠ o.pool := by simpa using n
        have : a.val ≠ (names pools).idxOf o.pool := fun e => n (by simp only [e]; exact List.getElem_idxOf _)
        step as ⟨b, hb⟩
        exact ⟨by omega, by omega⟩
      · rename_i n
        have n : (names pools)[a.val]'(by omega) = o.pool := by simpa using n
        refine (spec_ok _).2 (le_antisymm ha ?_)
        by_contra q
        exact List.not_of_lt_findIdx (p := (· == o.pool)) (xs := names pools) (i := a.val) (not_le.1 q) |> fun q => by simp [n] at q
    · rename_i k
      have k : ¬ a.val < pools.val.length := by scalar_tac
      exact (spec_ok _).2 (by omega)
  have := usize_big
  simp only [lift, bind_tc_ok]
  have ec := cast_byte a (by omega)
  unfold addName
  by_cases m : o.pool ∈ names pools
  · have := List.idxOf_lt_length_of_mem m
    rw [if_neg (by scalar_tac), if_pos m, bind_tc_ok]
    exact (spec_ok _).2 ⟨rfl, ec.trans ha⟩
  · have e := List.idxOf_eq_length m
    rw [if_pos (by scalar_tac), if_neg m]
    refine spec_bind (alloc.vec.Vec.push_spec pools p (by omega)) fun r hr => (spec_ok _).2 ⟨by simp [names, hr, ho], ?_⟩
    rw [ec, ha, List.idxOf_append, if_neg m, e]; simp
theorem slots_fit_spec (f : params.Form) (w : Usize) :
    session.slots_fit f w ⦃ b => (b = true ↔ if form f = .slots then 1 ≤ w.val ∧ w.val ≤ 8 else w.val = 0) ⦄ := by
  have : params.SLOTS.val = 8 := consts.2.2.2.2.2.2.2.1
  unfold session.slots_fit
  simp only [form_eq, form_slots, bind_tc_ok]
  by_cases k : form f = .slots
  · simp only [k, decide_true, if_true]
    split
    · exact (spec_ok _).2 (by simp only [decide_eq_true_eq]; scalar_tac)
    · exact (spec_ok _).2 (by simp only [Bool.false_eq_true, false_iff]; scalar_tac)
  · simp only [k, decide_false, Bool.false_eq_true, if_false]
    exact (spec_ok _).2 (by simp only [decide_eq_true_eq]; scalar_tac)
theorem most_spec (h : IsDesk y c) (pool : Array U8 16#usize) {n : ℕ} (hn : c.pool (bytes pool.val) = .ok n) :
    session.Coordinator.most y pool ⦃ r => ∃ m, r = .Ok m ∧
      m.val = if c.g.τ.form = .three then min ((c.pools[n]!).seen.kits - (c.pools[n]!).counter) 64 else 64 ⦄ := by
  have : params.PLACES.val = 64 := consts.2.2.2.2.2.2.1
  unfold session.Coordinator.most group.Group.form
  simp only [bind_tc_ok, three_is h]
  by_cases k : c.g.τ.form = .three
  · simp only [k, decide_true, if_true]
    refine spec_bind (desk_left_spec h pool) fun r hr => ?_
    rw [Coordinator.left, hn] at hr
    obtain ⟨⟨a, b⟩, _, rfl, e, hr⟩ | ⟨_, _, e⟩ := hr.cases
    · cases e
      simp only [branch_ok, bind_tc_ok, Std.uncurry_apply_pair]
      refine spec_bind (min_spec _ _) fun m hm => (spec_ok _).2 ⟨m, rfl, ?_⟩
      rw [hm, this, show b.val = _ from congrArg Prod.snd hr]
    · cases e
  · simp only [k, decide_false, Bool.false_eq_true, if_false]
    exact (spec_ok _).2 ⟨_, rfl, this⟩
theorem admits_spec (h : IsDesk y c) (approvers : U16) (p : session.Plan) (taken : Slice U8) :
    session.Coordinator.admits y approvers p taken ⦃ b => (b = true ↔ (c.g.τ.form = .three ∨ bytes taken.val ≠ []) ∧
      approvers.val &&& c.set = approvers.val ∧ size approvers.val = c.g.τ.T ∧
      (if c.g.τ.form = .slots then 1 ≤ p.slots.val ∧ p.slots.val ≤ 8 else p.slots.val = 0) ∧ p.first.val ≠ 0 ∧ p.later.val ≠ 0) ⦄ := by
  unfold session.Coordinator.admits group.Group.form group.Group.approvers
  simp only [bind_tc_ok, lift, three_is h]
  refine spec_bind (Pₘ := fun b => b = true ↔ approvers.val &&& c.set = approvers.val ∧ size approvers.val = c.g.τ.T) ?_ fun listed h1 => ?_
  · rw [← h.set.1, ← and_not_zero', ← h.g.terms.T]
    split
    · rename_i k
      exact spec_bind (size_spec _) fun i hi => (spec_ok _).2 (by simp [k, ← hi, UScalar.eq_equiv])
    · rename_i k
      exact (spec_ok _).2 (by simp [k])
  refine spec_bind (Pₘ := fun b => b = true ↔ (c.g.τ.form = .three ∨ bytes taken.val ≠ [])) ?_ fun linked h2 => ?_
  · by_cases k : c.g.τ.form = .three
    · simp [k]
    · simp [k, core.slice.Slice.is_empty, bytes]
  rw [← h2, ← and_assoc (a := _ = _) (b := size _ = _), ← h1, ← h.g.terms.form]
  cases linked
  · simp
  cases listed
  · simp
  simp only [if_true, true_and]
  refine spec_bind (slots_fit_spec _ _) fun b hb => ?_
  rw [← hb]
  cases b
  · simp
  simp only [if_true, true_and]
  split
  · exact (spec_ok _).2 (by scalar_tac)
  · exact (spec_ok _).2 (by scalar_tac)
theorem named_spec (v : alloc.vec.Vec coordinator.Opened) {l : List Opened} (hv : List.Forall₂ IsOpened v.val l) (hl : l.length ≤ 64)
    (e : Usize) (he : e.val = l.length) (pools : Names) {pool : Bytes} (hp : names pools = [pool]) (out : alloc.vec.Vec U8)
    (ho : out.val.length = 1) : session.Coordinator.list_loop0 ⟨0#usize, e⟩ v pools out (alloc.vec.Vec.new _) ⦃ a b d =>
      names a = poolNames pool l ∧ bytes b.val = bytes out.val ++ l.flatMap (fun x => le 1 ((poolNames pool l).idxOf x.pool) ++ le 2 x.j) ∧
      d.val.map (bytes ·.val) = l.map (·.ct) ⦄ := by
  have := usize_big
  have lv := hv.length_eq
  unfold session.Coordinator.list_loop0
  refine index_loop _ (fun k (z : Names × alloc.vec.Vec U8 × alloc.vec.Vec (Array U8 64#usize)) =>
    names z.1 = (l.take k).foldl addName [pool] ∧ z.2.1.val.length = 1 + 3 * k ∧
    bytes z.2.1.val = bytes out.val ++ (l.take k).flatMap (fun x => le 1 ((poolNames pool l).idxOf x.pool) ++ le 2 x.j) ∧
    z.2.2.val.map (bytes ·.val) = (l.take k).map (·.ct)) _ _ _ _ (by simp) ⟨hp, ho, by simp, rfl⟩ ?_ ?_
  · rintro k it it' ⟨a, b, d⟩ hi e' inv
    dsimp only at inv
    obtain ⟨h1, h2, h3, h4⟩ := inv
    have hk : k.val < l.length := by omega
    have next : l.take (k.val + 1) = l.take k.val ++ [l[k.val]!] := by rw [getElem!_pos l k.val hk, List.take_succ_eq_append_getElem]
    have la : a.val.length ≤ 1 + k.val := by
      obtain ⟨⟨t, et, lt, -⟩, -⟩ := names_grow (l.take k.val) [pool]
      have := congrArg List.length (h1.trans et)
      simp only [names, List.length_map, List.length_append, List.length_singleton, List.length_take] at this lt
      omega
    have ld : d.val.length = k.val := by simpa [hk.le] using congrArg List.length h4
    unfold session.Coordinator.list_loop0.body
    simp only [e', bind_tc_ok, Std.uncurry_apply_pair, lift]
    obtain ⟨o, eo, ho'⟩ := spec_imp_exists (vec_at v k (by omega))
    have ho' := rel_get hv ho'
    simp only [eo, bind_tc_ok]
    refine spec_bind (number_spec a o.pool (by omega) _ ho'.names.1) ?_
    rintro ⟨i, a'⟩ ⟨g1, g2⟩
    simp only [Std.uncurry_apply_pair]
    refine spec_bind (alloc.vec.Vec.push_spec b i (by omega)) fun b1 q1 => spec_bind (extend_spec b1 _ (by simp [q1]; omega)) fun b2 q2 => ?_
    refine spec_bind (alloc.vec.Vec.push_spec d o.ct (by omega)) fun d1 q3 => (spec_ok _).2 ⟨_, rfl, ?_, by simp [q2, q1]; omega, ?_, ?_⟩
    · rw [next, List.foldl_append, ← h1]; exact g1
    · have idx : (poolNames pool l).idxOf (l[k.val]!).pool = i.val := by
        obtain ⟨⟨t, et, -⟩, -⟩ := names_grow (l.drop (k.val + 1)) (addName (names a) l[k.val]!)
        have whole : poolNames pool l = (l.drop (k.val + 1)).foldl addName (addName (names a) l[k.val]!) := by
          rw [poolNames_eq, h1, ← List.foldl_concat addName, ← next, ← List.foldl_append, List.take_append_drop]
        rw [whole, et, g2, List.idxOf_append, if_pos (by unfold addName; split; assumption; exact List.mem_append_right _ (List.mem_singleton_self _))]
      dsimp only
      rw [q2, q1, bytes_append, bytes_append, h3, next, List.flatMap_append, List.flatMap_singleton, idx, to_slice_val, u16_to_le,
        ho'.names.2.1, byte_le i rfl]
      simp only [List.append_assoc]
    · dsimp only
      rw [q3, next, List.map_append, List.map_append, h4, List.map_singleton, List.map_singleton, ho'.names.2.2]
  · rintro it it' ⟨a, b, d⟩ e' inv
    dsimp only at inv
    rw [he, List.take_length] at inv
    unfold session.Coordinator.list_loop0.body
    simp only [e', bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, inv.1, inv.2.2.1, inv.2.2.2⟩
theorem further_spec (pools : Names) (h1 : 1 ≤ pools.val.length) (h : pools.val.length ≤ 65) (out : alloc.vec.Vec U8) (ho : out.val.length = 22) :
    session.Coordinator.list_loop1 ⟨1#usize, pools.len⟩ pools out ⦃ r =>
      r.val.length ≤ 1100 ∧ bytes r.val = bytes out.val ++ (names pools).tail.flatten ⦄ := by
  have := usize_big
  unfold session.Coordinator.list_loop1
  refine index_loop _ (fun k (z : alloc.vec.Vec U8) => 1 ≤ k ∧ z.val.length = 6 + 16 * k ∧
    bytes z.val = bytes out.val ++ ((names pools).take k).tail.flatten) _ _ _ _ (by simpa using h1) ⟨le_rfl, ho, ?_⟩ ?_ ?_
  · cases names pools <;> simp
  · rintro k it it' z hi e ⟨k1, k2, k3⟩
    have hi : k.val < pools.val.length := by simpa using hi
    unfold session.Coordinator.list_loop1.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair, lift]
    refine spec_bind (vec_index _ k hi) fun a ha => spec_bind (extend_spec z _ (by simp; omega)) fun r hr =>
      (spec_ok _).2 ⟨r, rfl, by omega, by simp [hr]; omega, ?_⟩
    have ln : (names pools).length = pools.val.length := by simp [names]
    rw [hr, bytes_append, k3, List.take_succ_eq_append_getElem (by omega), List.tail_append_of_ne_nil
      (List.ne_nil_of_length_pos (by rw [List.length_take]; omega)), List.flatten_append, List.append_assoc, to_slice_val, ha]
    simp [names, getElem!_pos pools.val k.val hi]
  · rintro it it' z e ⟨k1, k2, k3⟩
    unfold session.Coordinator.list_loop1.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨z, rfl, by simp at k2; omega, ?_⟩
    rwa [List.take_of_length_le (by simp [names])] at k3

theorem list_spec (hX : Computes φ) (h : IsDesk y c) (pool : Array U8 16#usize) (approvers : U16) (p : session.Plan) (ctx msg : Slice U8)
    (hm : msg.length ≤ cap) : session.Coordinator.list y pool approvers p ctx msg ⦃ r y' => Moved IsDesk (Sends (IsSession c.g.τ)) c
      (c.list φ (bytes pool.val) approvers.val (plan p) (bytes ctx.val) (bytes msg.val)) r y' ⦄ := by
  have big := usize_big
  simp only [cap, Slice.length] at hm
  unfold session.Coordinator.list Coordinator.list
  refine spec_bind (desk_pool_spec h pool) fun r hr => ?_
  obtain ⟨n, m, rfl, en, rfl, ln⟩ | ⟨e, rfl, en⟩ := hr.cases
  swap
  · simp only [en, branch_err, residual_err, bind_tc_ok, step_err]
    exact (spec_ok _).2 ⟨rfl, h⟩
  simp only [en, branch_ok, bind_tc_ok, step_ok, vec_clone]
  refine spec_bind (vec_at _ n (by rw [h.pools.length_eq]; exact ln)) fun known hk => ?_
  replace hk := rel_get h.pools hk
  refine spec_bind (min_spec _ _) fun i1 e1 => spec_bind (most_spec h pool en) ?_
  rintro _ ⟨most, rfl, e2⟩
  simp only [branch_ok, bind_tc_ok]
  refine spec_bind (min_spec _ _) fun count e3 => ?_
  have lf := h.free.length_eq
  have m64 : most.val ≤ 64 := by rw [e2]; split <;> omega
  rw [← e2]
  set l := c.free.take (min (plan p).places most.val) with el
  have ll : l.length = count.val := by rw [el, List.length_take, e3, e1, ← lf]; simp only [plan, alloc.vec.Vec.len_val, alloc.vec.Vec.length]; omega
  have refuse {q : Prop} {rest : Unit → Step (Coordinator × Session × Bytes)} (k : ¬ q) :
      (ok (core.result.Result.Err Abort.Refused, y) : Result (Res (session.Session × alloc.vec.Vec U8) × coordinator.Coordinator)) ⦃ r y' =>
        Moved IsDesk (Sends (IsSession c.g.τ)) c (need q .refused >>= rest) r y' ⦄ := by
    rw [need_neg k]; exact (spec_ok _).2 ⟨rfl, h⟩
  split
  · rename_i k
    exact refuse fun q => q.1 (List.eq_nil_of_length_eq_zero (by scalar_tac))
  rename_i k0
  split
  · rename_i k
    exact refuse fun q => by have := q.2.1; rw [bytes_length] at this; scalar_tac
  rename_i k1
  have c0 : 1 ≤ count.val := by scalar_tac
  have c1 : ctx.val.length ≤ 255 := by scalar_tac
  refine spec_bind (admits_spec h approvers p _) fun b hb => ?_
  rw [deref_val, show bytes known.taken.val = _ from hk.taken.1] at hb
  cases b
  · exact refuse fun q => Bool.false_ne_true (hb.2 q.2.2)
  replace hb := hb.1 rfl
  rw [if_pos rfl, need_pos ⟨List.ne_nil_of_length_pos (by omega), by simpa using c1, hb⟩]
  have s8 : p.slots.val ≤ 8 := by have := hb.2.2.2.1; split at this <;> omega
  have cf : count.val ≤ y.free.val.length := by rw [← ll, el, List.length_take]; omega
  refine spec_bind (split_off_spec _ _ count cf) ?_
  rintro ⟨later, v⟩ ⟨g1, g2⟩
  simp only [Std.uncurry_apply_pair, core.mem.replace, lift, bind_tc_ok, step_ok, step_pure]
  have hv : List.Forall₂ IsOpened v.val l := by
    rw [g2, show l = c.free.take count.val by rw [← ll, el, List.length_take, List.take_eq_take_min]]
    exact List.forall₂_take _ h.free
  refine spec_bind (named_spec v hv (by omega) count ll.symm _ (pool := bytes pool.val) (by simp [names, alloc.slice.Slice.into_vec]) _
    (by simp [alloc.slice.Slice.into_vec])) ?_
  rintro ⟨pools, named, contents⟩ ⟨n1, n2, n3⟩
  simp only [Std.uncurry_apply_pair]
  obtain ⟨⟨t, et, lt, -⟩, -⟩ := names_grow l [bytes pool.val]
  have lp : pools.val.length = (poolNames (bytes pool.val) l).length := by rw [← n1]; simp [names]
  have lp' : 1 ≤ pools.val.length ∧ pools.val.length ≤ 65 := by rw [lp, poolNames_eq, et]; simp; omega
  have lnamed : named.val.length = 1 + 3 * l.length := by
    rw [← bytes_length, n2, List.length_append, flat_length _ _ (m := 3) fun _ _ => by simp]; simp [alloc.slice.Slice.into_vec]
  refine spec_bind (join_spec _ _ (by simp; omega)) fun v2 q2 => spec_bind (join_spec _ _ (by simp [q2]; omega)) fun out q3 => ?_
  have ecast := cast_byte pools.len (by simp; omega)
  step as ⟨i7, e7⟩
  refine spec_bind (extend_spec out _ (by simp [q3, q2]; omega)) fun out1 q4 => ?_
  refine spec_bind (further_spec pools lp'.1 lp'.2 out1 (by simp [q4, q3, q2])) fun out2 ⟨l2, q5⟩ => ?_
  refine spec_bind (extend_spec out2 _ (by simp; omega)) fun out3 q6 => ?_
  have l3 : out3.val.length ≤ 1300 := by simp [q6]; omega
  refine spec_bind (alloc.vec.Vec.push_spec out3 _ (by omega)) fun out4 q7 => ?_
  refine spec_bind (join_spec _ _ (by simp [q7]; omega)) fun v3 q8 => spec_bind (join_spec _ _ (by simp [q8, q7]; omega)) fun out5 q9 => ?_
  have request : bytes out5.val = listRequest (bytes pool.val) c.set approvers.val (plan p).slots l (bytes ctx.val) (bytes msg.val) := by
    have b1 := byte_le _ (cast_byte p.slots (by omega))
    have b2 := byte_le i7 (k := (poolNames (bytes pool.val) l).length - 1) (by rw [e7, ecast, ← lp]; simp)
    have b3 := byte_le _ ((cast_byte count (by omega)).trans ll.symm)
    have b4 := byte_le _ (cast_byte ctx.len (by simp; omega))
    simp only [q9, q8, q7, q6, deref_val, bytes_append, q5, q4, q3, q2, n2, n1, to_slice_val, u16_to_le, h.set.1, listRequest, plan,
      ← b1, ← b2, ← b3, bytes_length, alloc.slice.Slice.into_vec]
    rw [b4]
    simp
  refine message_hash_then hX _ ctx msg (by simp; omega) (by simp; omega) fun mu hmu => ?_
  rw [h.g.names.2.2.2.2] at hmu
  refine spec_bind (read_list_spec _) fun r2 h2 => ?_
  have N16 := h.g.terms.fit.N
  rw [deref_val, request, readList_request _ _ _ _ _ _ _ (by simp) (by rw [← h.set.1]; exact y.set.hBounds) approvers.hBounds
    (by simp only [plan]; omega) (by omega) (fun o ho => by
      obtain ⟨j, hj, rfl⟩ := Rime.Tie.mem_get ho
      have := (Tools.rel_get (R := fun (a : Option coordinator.Opened) b => ∀ u ∈ a, IsOpened u b)
        (u := v.val.map some) (by rw [List.forall₂_map_left_iff]; exact hv.imp fun _ _ k u hu => by cases hu; exact k) hj) (v.val[j]'(by
          rw [hv.length_eq]; exact hj)) (by simp [hv.length_eq, hj])
      exact ⟨by rw [← this.names.1]; simp, by rw [← this.names.2.1]; exact UScalar.hBounds _⟩) (by simpa using c1)] at h2
  obtain ⟨asked, _, rfl, e, h2⟩ | ⟨_, _, e⟩ := h2.cases
  swap
  · cases e
  cases e
  simp only [branch_ok, bind_tc_ok]
  refine spec_bind (digest_spec hX h.g _ h2 (by simp only [plan]; omega) mu _ (by
    rw [deref_val, ← List.length_map (f := fun a : Array U8 64#usize => bytes a.val), n3]; simp)) fun d1 hd => ?_
  rw [deref_val, n3, hmu, hk.seen.names.2] at hd
  refine spec_bind (to_vec_spec ctx) fun ctx1 t1 => spec_bind (to_vec_spec msg) fun msg1 t2 => ?_
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ (array_clone _)) fun ds ⟨t3, _⟩ => (spec_ok _).2 ⟨⟨?_, request⟩, ?_⟩
  · exact ⟨⟨h.g.names.2.1, rfl, hmu, hd⟩, ⟨congrArg bytes t1, congrArg bytes t2, rfl⟩, ⟨rfl, s8⟩, rfl, ⟨hv, show l.length ≤ 64 by omega⟩, ⟨rfl, Nat.zero_le _⟩,
      ⟨.nil, Nat.zero_le _, fun _ k => by cases k⟩, ⟨rfl, fun k => by cases k⟩, ⟨by simp [t3, hd, List.replicate], rfl⟩,
      hk.taken.1, fun k => hk.taken.2.resolve_left (hb.1.resolve_left k)⟩
  · exact ⟨h.g, h.set, h.places, h.pools, by dsimp only; rw [g1, ll]; exact List.forall₂_drop _ h.free, h.named⟩
end Refine.Ogive.Sess
