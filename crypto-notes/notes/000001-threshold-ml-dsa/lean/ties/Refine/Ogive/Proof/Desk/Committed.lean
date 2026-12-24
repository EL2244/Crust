import Refine.Ogive.Proof.Desk.Adding
import Refine.Ogive.Proof.Blocks.Public
/-! # The Open requests of a block -/
noncomputable section
namespace Refine.Ogive.Desk
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed part
open Fips204 (part)
variable [X : ogive.Ext] {y : coordinator.Coordinator} {c : Coordinator} {u : coordinator.Stocking} {x : Stocking}

theorem known_spec (h : IsDesk y c) (hu : IsStocking u x) :
    coordinator.Stocking.known u y ⦃ r => Gave (fun _ _ => True) r (x.known c) ⦄ := by
  unfold coordinator.Stocking.known Stocking.known
  refine spec_bind (name_of_eq _) fun a ha => spec_bind (desk_pool_spec h a) fun r hr => ?_
  rw [ha, hu.names.1] at hr
  refine try_bind hr (fun e => passed_on e) ?_
  rintro n m - ⟨rfl, lt⟩
  refine spec_bind (vec_at _ _ (h.pools.length_eq ▸ lt)) fun k hk => ?_
  rw [name_eq, (rel_get h.pools hk).seen.names.2, hu.names.1, bind_tc_ok]
  split
  · rename_i e
    rw [need_pos (of_decide_eq_true e)]
    exact (spec_ok _).2 trivial
  · rename_i e
    rw [need_neg fun k => e (decide_eq_true k)]
    exact (spec_ok _).2 rfl
theorem cms_spec (replies : Slice (alloc.vec.Vec U8)) (v : alloc.vec.Vec U8) (hv : v.val = []) (hn : replies.val.length ≤ 4)
    (hl : ∀ p < replies.val.length, 64 ≤ (owned replies.val)[p]!.length) :
    coordinator.Stocking.committed_loop0 ⟨0#usize, replies.len⟩ v replies ⦃ r =>
      bytes r.val = (owned replies.val).flatMap (·.take 64) ∧ r.val.length = 64 * replies.val.length ⦄ := by
  have := usize_big
  unfold coordinator.Stocking.committed_loop0
  refine index_loop _ (fun k (w : alloc.vec.Vec U8) => bytes w.val = ((owned replies.val).take k).flatMap (·.take 64) ∧
    w.val.length = 64 * k) _ _ _ _ (by simp) (by simp [hv]) ?_ ?_
  · rintro i it it' w hi e ⟨g1, g2⟩
    have hi : i.val < replies.val.length := by simpa using hi
    have l := hl _ hi
    rw [owned_get _ hi, bytes_length] at l
    unfold coordinator.Stocking.committed_loop0.body
    simp only [e, bind_tc_ok]
    refine spec_bind (slice_index _ _ hi) fun a ha => spec_bind (vec_to a 64#usize (by rw [ha]; simpa using l)) fun s hs => ?_
    have ls : s.val.length = 64 := by rw [hs, ha, List.length_take]; exact Nat.min_eq_left l
    refine spec_bind (extend_spec _ _ (by omega)) fun w' hw => (spec_ok _).2 ⟨_, rfl, ?_, by rw [hw, List.length_append]; omega⟩
    have li : i.val < (owned replies.val).length := by rwa [owned_length]
    rw [hw, bytes_append, g1, List.take_add_one, List.getElem?_eq_getElem li, ← getElem!_pos (owned replies.val) _ li, owned_get _ hi, hs, ha, bytes_take]
    simp
  · rintro it it' w e ⟨g1, g2⟩
    unfold coordinator.Stocking.committed_loop0.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_, by simpa using g2⟩
    rw [g1, List.take_of_length_le (by simp [owned_length])]
theorem links_spec (replies : Slice (alloc.vec.Vec U8)) (v : alloc.vec.Vec U8) (hv : v.val = []) (len : Usize)
    (out : alloc.vec.Vec (alloc.vec.Vec U8)) (all : Bytes) (ho : owned out.val = List.replicate 4 all) (ha : all.length < 2 ^ 21)
    (hn : replies.val.length = 4) (hl : ∀ p < 4, (owned replies.val)[p]!.length = len.val + 32) :
    coordinator.Stocking.committed_loop1 ⟨0#usize, replies.len⟩ v replies len out ⦃ t o =>
      bytes t.val = (upTo 4 fun p => (owned replies.val)[p ^^^ 2]!.drop len.val).flatten ∧ t.val.length = 128 ∧
      owned o.val = upTo 4 fun p => all ++ (owned replies.val)[p ^^^ 2]!.drop len.val ⦄ := by
  have := usize_big
  unfold coordinator.Stocking.committed_loop1
  refine index_loop _ (fun k (w : alloc.vec.Vec U8 × alloc.vec.Vec (alloc.vec.Vec U8)) =>
    bytes w.1.val = (upTo k fun p => (owned replies.val)[p ^^^ 2]!.drop len.val).flatten ∧ w.1.val.length = 32 * k ∧
    w.2.val.length = 4 ∧ ∀ p < 4, (owned w.2.val)[p]! = all ++ if p < k then (owned replies.val)[p ^^^ 2]!.drop len.val else [])
    _ _ _ _ (by simp) ⟨by simp [hv, upTo], by simp [hv], by rw [← owned_length, ho]; rfl, fun p hp => ?_⟩ ?_ ?_
  · rw [ho, getElem!_pos _ _ (by simpa using hp), List.getElem_replicate]; simp
  · rintro i it it' ⟨w, o⟩ hi e ⟨g1, g2, g3, g4⟩
    have hi : i.val < 4 := by simpa [hn] using hi
    dsimp only at g1 g2 g3 g4
    show coordinator.Stocking.committed_loop1.body replies len it w o ⦃ _ ⦄
    unfold coordinator.Stocking.committed_loop1.body
    simp only [e, bind_tc_ok, lift]
    have ex : (i ^^^ 2#usize).val = i.val ^^^ 2 := by simp
    have lx : i.val ^^^ 2 < 4 := Nat.xor_lt_two_pow (n := 2) hi (by decide)
    have l := hl _ lx
    rw [owned_get _ (by omega), bytes_length] at l
    refine spec_bind (vec_index_mut _ _ (by omega)) ?_
    rintro ⟨a, back⟩ ⟨ea, hb⟩
    have ea' : bytes a.val = all := by rw [show a = _ from ea, ← owned_get _ (by omega), g4 _ hi]; simp
    have la : a.val.length < 2 ^ 21 := by rw [← bytes_length, ea']; exact ha
    refine spec_bind (slice_index _ _ (by omega)) fun b eb => spec_bind (vec_from b len (by rw [eb, ex]; omega)) fun s hs => ?_
    have ls : s.val.length = 32 := by rw [hs, eb, ex, List.length_drop]; omega
    have es : bytes s.val = (owned replies.val)[i.val ^^^ 2]!.drop len.val := by rw [hs, eb, ex, bytes_drop, owned_get _ (by omega)]
    refine spec_bind (extend_spec _ _ (by omega)) fun a' ha' => spec_bind (slice_index _ _ (by omega)) fun b' eb' =>
      spec_bind (vec_from b' len (by rw [eb', ex]; omega)) fun s' hs' => ?_
    have : s'.val = s.val := by rw [hs', hs, eb', eb]
    refine spec_bind (extend_spec _ _ (by rw [this]; omega)) fun w' hw => (spec_ok _).2 ⟨_, rfl, ?_, ?_, ?_, fun p hp => ?_⟩
    · show bytes w'.val = _
      rw [hw, bytes_append, g1, this, es, upTo_succ]; simp
    · show w'.val.length = _
      rw [hw, List.length_append, this]; omega
    · show (back a').val.length = _
      rw [hb]; simpa using g3
    · show (owned (back a').val)[p]! = _
      rw [owned_get _ (by rw [hb]; simpa [g3] using hp), hb, get_set _ _ _ _ (by omega)]
      split
      · rename_i k
        rw [ha', bytes_append, ea', es, k, if_pos (by omega)]
      · rw [← owned_get _ (by omega), g4 p hp]
        congr 1
        split_ifs <;> first | rfl | omega
  · rintro it it' ⟨w, o⟩ e ⟨g1, g2, g3, g4⟩
    show coordinator.Stocking.committed_loop1.body replies len it w o ⦃ _ ⦄
    unfold coordinator.Stocking.committed_loop1.body
    simp only [e, bind_tc_ok]
    have e4 : replies.len.val = 4 := by simpa using hn
    rw [e4] at g1 g2 g4
    refine (spec_ok _).2 ⟨_, rfl, g1, g2, List.ext_getElem (by simp [owned_length, g3]) fun p h1 h2 => ?_⟩
    have hp : p < 4 := by simpa using h2
    have := g4 p hp
    rw [if_pos hp, getElem!_pos (owned o.val) _ h1] at this
    rw [this]; simp [upTo]
theorem committed_spec (h : IsDesk y c) (hu : IsStocking u x) (fit : x.Fits c) (replies : Slice (alloc.vec.Vec U8)) :
    coordinator.Stocking.committed u y replies ⦃ r =>
      Gave (fun a b => IsStocking a.1 b.1 ∧ Sames a.2 b.2) r (x.committed c (owned replies.val)) ⦄ := by
  have := usize_big
  obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := hu.names
  have hc := hu.count
  have hb := Row.h_bounds h.g.terms.row.1
  have hw := c.g.τ.width_cases
  have lp : c.places.length = c.g.τ.width := h.set.2.length
  unfold coordinator.Stocking.committed Stocking.committed
  refine spec_bind (known_spec h hu) fun r hr => try_bind hr (fun e => passed_on e) fun _ _ kn _ => ?_
  have ef := fit kn
  refine spec_bind (alloc.vec.Vec.is_empty_spec _ _) fun b eb => ?_
  split
  swap
  · rename_i e
    rw [need_neg fun k => e (by rw [eb, List.isEmpty_iff, ← bytes_inj, show bytes u.cms.val = _ from n5, k]; rfl)]
    exact (spec_ok _).2 rfl
  rename_i e
  have e0 : u.cms.val = [] := by rw [eb] at e; exact List.isEmpty_iff.1 e
  have e1 : x.cms = [] := by rw [← show bytes u.cms.val = _ from n5, e0]; rfl
  obtain ⟨e2, e3⟩ := hu.fresh e1
  rw [need_pos e1, ok_bind]
  unfold group.Group.row
  simp only [bind_tc_ok, lift]
  refine spec_bind (half_len_spec h.g.terms.row) fun i hi => ?_
  have b2 : x.count * c.g.τ.row.h ≤ 64 * 960 := Nat.mul_le_mul hc.2.1 hb.2.1
  refine spec_bind (Usize.mul_spec (by rw [n3, hi]; omega)) fun i1 hi1 => spec_bind (Usize.add_spec (by rw [hi1, n3, hi]; simp; omega))
    fun len hlen => ?_
  have el : len.val = 64 + x.count * c.g.τ.row.h := by rw [hlen, hi1, n3, hi]; rfl
  have eb : (core.convert.num.FromUsizeBool.from u.links).val = if x.links then 1 else 0 := by
    rw [n4]; cases x.links <;> rfl
  refine spec_bind (Usize.mul_spec (by rw [eb]; split <;> simp <;> omega)) fun i3 hi3 => ?_
  have e3' : i3.val = if x.links then 32 else 0 := by rw [hi3, eb]; split <;> rfl
  refine spec_bind (Usize.add_spec (by rw [el, e3']; split <;> omega)) fun i4 hi4 =>
    spec_bind (desk_lengths_spec h replies i4) fun r hr => ?_
  rw [hi4, el, e3'] at hr
  refine try_bind hr (fun e => passed_on e) fun _ _ ln _ => ?_
  obtain ⟨l1, l2⟩ := lengths_ok ln
  have lr : replies.val.length = c.g.τ.width := by rw [← owned_length, l1, lp]
  have long : Long c (owned replies.val) x.count := ⟨hc.2.1, l1.trans lp, lp, fun p hp => by rw [l2 p hp]; omega⟩
  refine spec_bind (sums_spec h replies long u.count n3) fun r hr => ?_
  change _ ⦃ r => Gave _ r ((List.range x.count).mapM (bothAt c (owned replies.val)) >>= _) ⦄
  generalize (List.range x.count).mapM (bothAt c (owned replies.val)) = s at hr ⊢
  rcases hr.cases with ⟨v, b, rfl, eb', hv, lv⟩ | ⟨w, rfl, ew⟩
  swap
  · cases s with
    | ok _ => cases ew
    | error _ => cases ew; simp only [branch_err, residual_err, bind_tc_ok]; exact (spec_ok _).2 rfl
  cases s with
  | error _ => cases eb'
  | ok s =>
  cases eb'
  simp only [branch_ok, bind_tc_ok, ok_bind]
  have e4 : u.sums.val = [] := by rw [← bytes_inj, show bytes u.sums.val = _ from n6, e2]; rfl
  have e5 : u.taken.val = [] := by rw [← bytes_inj, show bytes u.taken.val = _ from n7, e3]; rfl
  refine spec_bind (extend_spec _ _ (by rw [e4, deref_val, List.length_nil]; omega)) fun sm hsm => spec_bind (name_of_eq _) fun a ha =>
    spec_bind (put_head_spec a u.first u.count (by omega)) fun hd hhd => spec_bind (cms_spec replies u.cms e0 (by omega)
      fun p hp => by rw [l2 p (by rwa [owned_length])]; omega) fun cm ⟨c1, c2⟩ => ?_
  rw [e4, deref_val, List.nil_append] at hsm
  rw [ha, n1, n2, n3] at hhd
  have lh : hd.val.length ≤ 19 := by
    rw [← bytes_length, show bytes hd.val = _ from hhd, blockHead, nameOf]; simp
  refine spec_bind (extend_spec _ _ (by rw [deref_val]; omega)) fun a1 ha1 => spec_bind (extend_spec _ _
    (by rw [deref_val, ha1, deref_val, hsm, List.length_append]; omega)) fun a2 ha2 => ?_
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ (vec_clone a2)) fun out ⟨ho, _⟩ => ?_
  have ea : bytes a2.val = blockHead (nameOf x.pid) x.first x.count ++ (owned replies.val).flatMap (·.take 64) ++ s.flatten := by
    rw [ha2, ha1, deref_val, deref_val, hsm, bytes_append, bytes_append, c1, show bytes hd.val = _ from hhd, show bytes v.val = _ from hv]
  have la : a2.val.length < 2 ^ 21 := by rw [ha2, ha1, deref_val, deref_val, hsm, List.length_append, List.length_append]; omega
  have eo : owned out.val = List.replicate replies.val.length (bytes a2.val) := by rw [ho]; simp [owned]
  have lc : ((owned replies.val).flatMap (·.take 64)).length = 64 * c.g.τ.width := by rw [← c1, bytes_length, c2, lr]
  have ne : (owned replies.val).flatMap (·.take 64) ≠ [] := fun k => by rw [k] at lc; simp at lc; omega
  have ls : s.flatten.length < 2 ^ 20 := by rw [← show bytes v.val = _ from hv, bytes_length]; exact lv
  have es : Same sm s.flatten := by unfold Same; rw [hsm]; exact hv
  have wd : c.g.τ.width = if x.form = .three then 3 else 4 := by rw [ef]; rfl
  rw [n4]
  cases lk : x.links with
  | true =>
    have w4 : replies.val.length = 4 := by rw [lr, wd, if_neg (hu.links lk)]
    rw [lk] at l2
    simp only [if_true]
    refine spec_bind (links_spec replies u.taken e5 len out _ (w4 ▸ eo) (by rwa [bytes_length]) w4
      fun p hp => by rw [l2 p (by rw [owned_length]; omega), el]; rfl) ?_
    rintro ⟨t, o⟩ ⟨t1, t2, t3⟩
    refine (spec_ok _).2 ⟨⟨⟨n1, n2, n3, rfl, c1, es, ?_⟩, hc, fun _ => hu.links lk, fun k => absurd k ne,
      fun _ => ⟨lc.trans (by rw [wd]), ls, fun _ => ?_⟩⟩, ?_⟩
    · show bytes t.val = _
      rw [t1, owned_length, w4, el]
    · show (List.flatten _).length = _
      rw [owned_length, w4, ← el, ← t1, bytes_length, t2]
    · show owned o.val = _
      rw [t3, owned_length, w4, el, ea]
  | false =>
    simp only [Bool.false_eq_true, if_false]
    refine (spec_ok _).2 ⟨⟨⟨n1, n2, n3, rfl, c1, es, ?_⟩, hc, nofun, fun k => absurd k ne,
      fun _ => ⟨lc.trans (by rw [wd]), ls, nofun⟩⟩, ?_⟩
    · show bytes u.taken.val = _
      rw [e5]; simp [upTo]
    · show owned out.val = _
      rw [eo, ea, owned_length]; simp [upTo]
end Refine.Ogive.Desk
