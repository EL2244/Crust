import Refine.Ogive.Proof.Desk.Committed
import Refine.Ogive.Proof.Desk.Gates
/-! # The Take request of a block -/
noncomputable section
namespace Refine.Ogive.Desk
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed part
open Fips204 (part)
open Refine.Mldsa (Poly)
variable [X : ogive.Ext] {φ : Fns} {y : coordinator.Coordinator} {c : Coordinator} {u : coordinator.Stocking} {x : Stocking}

theorem free_spec (first : U16) (K : Usize) (hK : first.val + K.val ≤ 4096) (v : alloc.vec.Vec coordinator.Opened) {l : List Opened}
    (hv : List.Forall₂ IsOpened v.val l) (room : l.length < cap) (pool : Array U8 16#usize) (w : alloc.vec.Vec (alloc.vec.Vec Poly))
    {W : List (Vec 6 Fq)} (hw : List.Forall₂ (fun y w => IsImage y.val w) w.val W) (lw : W.length = K.val) (ct : Array U8 64#usize) :
    coordinator.Stocking.opened_loop1 ⟨0#usize, K⟩ first v pool w ct ⦃ r =>
      List.Forall₂ IsOpened r.val (l ++ upTo K.val fun m => ⟨bytes pool.val, first.val + m, bytes ct.val, W[m]!⟩) ⦄ := by
  have := usize_big
  unfold coordinator.Stocking.opened_loop1
  refine index_loop _ (fun k (s : alloc.vec.Vec coordinator.Opened × alloc.vec.Vec (alloc.vec.Vec Poly)) =>
    List.Forall₂ IsOpened s.1.val (l ++ upTo k fun m => ⟨bytes pool.val, first.val + m, bytes ct.val, W[m]!⟩) ∧
    List.Forall₂ (fun y w => IsImage y.val w) s.2.val (W.drop k)) _ _ _ _ (by simp) ⟨by simpa [upTo] using hv, hw⟩ ?_ ?_
  · rintro m it it' ⟨a, b⟩ hm e ⟨g1, g2⟩
    dsimp only at g1 g2
    show coordinator.Stocking.opened_loop1.body first pool ct it a b ⦃ _ ⦄
    unfold coordinator.Stocking.opened_loop1.body
    simp only [e, bind_tc_ok, lift]
    have em : (UScalar.cast .U16 m).val = m.val := by scalar_tac
    refine spec_bind (U16.add_spec (by rw [em]; scalar_tac)) fun j hj =>
      spec_bind (remove_at b 0#usize (by rw [g2.length_eq]; simp; omega)) ?_
    rintro ⟨z, b'⟩ ⟨z1, z2⟩
    have la := g1.length_eq
    simp only [List.length_append, upTo_length] at la
    refine spec_bind (alloc.vec.Vec.push_spec _ _ (by unfold cap at room; omega)) fun a' ha => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · show List.Forall₂ _ a'.val _
      rw [ha, upTo_succ, ← List.append_assoc]
      refine rel_concat g1 ⟨⟨rfl, by rw [← em]; exact hj, rfl⟩, ?_⟩
      have := rel_get g2 z1
      simpa [List.getElem!_eq_getElem?_getD] using this
    · show List.Forall₂ _ b'.val _
      have := rel_erase g2 0
      rw [show b'.val = _ from z2]
      simpa using this
  · rintro it it' ⟨a, b⟩ e ⟨g1, -⟩
    show coordinator.Stocking.opened_loop1.body first pool ct it a b ⦃ _ ⦄
    unfold coordinator.Stocking.opened_loop1.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g1⟩
theorem opened_spec (hX : Computes φ) (h : IsDesk y c) (hu : IsStocking u x) (fit : x.Fits c) (room : c.free.length < cap)
    (replies : Slice (alloc.vec.Vec U8)) : coordinator.Stocking.opened u y replies ⦃ r y' =>
      Moved IsDesk Same c (x.opened φ c (owned replies.val)) r y' ⦄ := by
  have := usize_big
  have s48 := sizes.1
  obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := hu.names
  have hc := hu.count
  have hw := c.g.τ.width_cases
  have lp : c.places.length = c.g.τ.width := h.set.2.length
  have ef := h.g.terms.form
  unfold coordinator.Stocking.opened Stocking.opened group.Group.form
  refine spec_bind (known_spec h hu) fun r hr => ?_
  rcases hr.cases with ⟨_, _, rfl, kn, -⟩ | ⟨w, rfl, ew⟩
  swap
  · simp only [branch_err, residual_err, bind_tc_ok, ew, step_err]
    exact (spec_ok _).2 ⟨rfl, h⟩
  have fx := fit kn
  simp only [branch_ok, bind_tc_ok, kn, step_ok]
  refine spec_bind (partners_spec _ 0#usize (by simp)) fun L hL => ?_
  rw [ef] at hL
  have lL : L.len.val = (partners c.g.τ.form 0).length := by rw [vec_len_val, ← nats_length, hL]; rfl
  have l2 : (partners c.g.τ.form 0).length ≤ 2 := by unfold partners; split <;> simp
  refine spec_bind (Usize.add_spec (by rw [lL]; simp; omega)) fun i1 hi1 =>
    spec_bind (Usize.mul_spec (by rw [s48, hi1, lL]; simp; omega)) fun i2 hi2 => spec_bind (desk_lengths_spec h replies i2) fun r hr => ?_
  rw [hi2, hi1, s48, lL, show (1#usize).val = 1 from rfl] at hr
  rcases hr.cases with ⟨_, _, rfl, ln, -⟩ | ⟨w, rfl, ew⟩
  swap
  · simp only [branch_err, residual_err, bind_tc_ok, ew, step_err]
    exact (spec_ok _).2 ⟨rfl, h⟩
  simp only [branch_ok, bind_tc_ok, ln, step_ok]
  obtain ⟨l1, l3⟩ := lengths_ok ln
  have lr : replies.val.length = c.g.τ.width := by rw [← owned_length, l1, lp]
  refine spec_bind (alloc.vec.Vec.is_empty_spec _ _) fun b eb => ?_
  split
  · rename_i e
    rw [eb, List.isEmpty_iff] at e
    rw [need_neg fun k => k (by rw [← show bytes u.cms.val = _ from n5, e]; rfl)]
    exact (spec_ok _).2 ⟨rfl, h⟩
  rename_i e
  have ne : x.cms ≠ [] := fun k => e (by rw [eb, List.isEmpty_iff, ← bytes_inj, show bytes u.cms.val = _ from n5, k]; rfl)
  obtain ⟨f1, f2, f3⟩ := hu.filled ne
  rw [need_pos ne, ok_bind]
  refine spec_bind (Usize.mul_spec (by rw [s48]; simp; omega)) fun i4 hi4 =>
    spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun z ⟨hz, _⟩ => ?_
  refine spec_bind (seeds_spec replies lr (by omega) (fun p hp => l3 p (by rw [l1, lp]; exact hp)) _ (by rw [ef]; rfl) (by rw [ef]) z
    (by rw [hz, hi4, s48]; simp [lr])) fun sds ⟨d1, d2⟩ => spec_bind (name_of_eq _) fun id hid => ?_
  rw [ef, ← lr, ← owned_length] at d2
  rw [n1] at hid
  refine spec_bind (read_sums_spec h.g _ u.count (by omega)) fun r hr => ?_
  rw [deref_val, show bytes u.sums.val = _ from n6, n3] at hr
  rcases hr.cases with ⟨sm, S, rfl, es, hs⟩ | ⟨w, rfl, ew⟩
  swap
  · simp only [branch_err, residual_err, bind_tc_ok, ew, step_err]
    exact (spec_ok _).2 ⟨rfl, h⟩
  simp only [branch_ok, bind_tc_ok, es, step_ok]
  obtain ⟨s1, s2⟩ := readSums_ok h.g.terms.row.1 es
  refine spec_bind (opened_sums_spec hX h.g u.pid _ u.first u.count _ _ _ (by omega)
    (by rw [Slice.length, deref_val, ← nats_length, h.places, lp])
    (by rw [Slice.length, deref_val, ← bytes_length, show bytes u.cms.val = _ from n5, f1, fx]; rfl)
    (by rw [Slice.length, deref_val, d1]) (by rw [Slice.length, deref_val, ← nats_length, hs, s1, n3])
    (by rw [deref_val, hs]; exact s2)) fun r hr => ?_
  simp only [deref_val] at hr
  rw [n1, h.places, n2, n3, show bytes u.cms.val = _ from n5, hs, d2] at hr
  rcases hr.cases with ⟨w, W, rfl, eo, hW⟩ | ⟨w, rfl, ew⟩
  swap
  · rw [ew]
    exact (spec_ok _).2 ⟨rfl, h⟩
  have lW := openedSums_ok eo
  obtain ⟨n, en⟩ : ∃ n, c.pool (nameOf x.pid) = .ok n := by
    unfold Stocking.known at kn
    cases k : c.pool (nameOf x.pid) with
    | ok n => exact ⟨n, rfl⟩
    | error _ => rw [k] at kn; cases kn
  simp only [eo, Except.toOption, must, step_ok, en, step_pure]
  have tail (P : alloc.vec.Vec coordinator.Known) (Q : List Known) (hP : List.Forall₂ (IsKnown c.g.τ) P.val Q)
      (lQ : Q.length = c.pools.length) (ct : Array U8 64#usize)
      (hct : bytes ct.val = content φ c.g x.pid c.set x.first x.count x.cms x.sums) : (do
        let v2 ← coordinator.Stocking.opened_loop1 ⟨0#usize, u.count⟩ u.first y.free id w ct
        let v3 ← block.put_head id u.first u.count
        let v4 ← pack.join v3.deref sds.deref
        ok (core.result.Result.Ok v4, ({ y with pools := P, free := v2 } : coordinator.Coordinator))) ⦃ r y' => Moved IsDesk Same c
          (.ok ({ c with pools := Q, free := c.free ++ upTo x.count fun m =>
            ⟨nameOf x.pid, x.first + m, content φ c.g x.pid c.set x.first x.count x.cms x.sums, W[m]!⟩ },
            blockHead (nameOf x.pid) x.first x.count ++
              (upTo (owned replies.val).length (Stocking.ungated (owned replies.val) c.g.τ.form)).flatten)) r y' ⦄ := by
    refine spec_bind (free_spec u.first u.count (by omega) y.free h.free room id w hW (by omega) ct) fun v hv =>
      spec_bind (put_head_spec id u.first u.count (by omega)) fun hd hhd => ?_
    rw [hid, n2, n3] at hhd
    rw [hid, n2, n3, hct] at hv
    have lh : hd.val.length ≤ 19 := by rw [← bytes_length, show bytes hd.val = _ from hhd, blockHead, nameOf]; simp
    refine spec_bind (join_spec _ _ (by simp only [Slice.length, deref_val]; omega)) fun o ho =>
      (spec_ok _).2 ⟨?_, h.g, h.set, h.places, hP, hv, h.named.1, lQ.trans_le h.named.2⟩
    show bytes o.val = _
    rw [ho, deref_val, deref_val, bytes_append, show bytes hd.val = _ from hhd, d2]
  have ct' := content_spec hX h.g u.pid y.set u.first u.count u.cms.deref u.sums.deref (by omega)
  simp only [deref_val] at ct'
  rw [n1, h.set.1, n2, n3, show bytes u.cms.val = _ from n5, show bytes u.sums.val = _ from n6] at ct'
  rw [n4]
  cases lk : x.links with
  | false =>
    simp only [Bool.false_eq_true, if_false]
    exact spec_bind ct' fun ct hct => tail y.pools c.pools h.pools rfl ct hct
  | true =>
    simp only [if_true]
    refine spec_bind (desk_pool_spec h id) fun r hr => ?_
    rw [hid, en] at hr
    cases r with
    | Err _ => exact hr.elim
    | Ok m =>
      obtain ⟨rfl, lt⟩ := hr
      simp only [branch_ok, bind_tc_ok]
      refine spec_bind (vec_at_mut _ _ (h.pools.length_eq ▸ lt)) ?_
      rintro ⟨k, back⟩ ⟨hk, hb⟩
      have g := rel_get h.pools hk
      refine spec_bind ct' fun ct hct => tail _ _ ?_ List.length_set ct hct
      rw [hb]
      exact rel_set h.pools _ ⟨g.seen, g.next, g.counter, n7, .inr (f3 lk)⟩
end Refine.Ogive.Desk
