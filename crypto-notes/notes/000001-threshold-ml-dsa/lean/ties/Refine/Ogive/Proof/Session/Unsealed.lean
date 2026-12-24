import Refine.Ogive.Proof.Session.Test
import Refine.Ogive.Proof.Session.Seals
import Refine.Ogive.Proof.Session.Base
import Refine.Ogive.Proof.Stage.Public
/-! # The sealed parts of three signers -/
noncomputable section
namespace Refine.Ogive.Sess
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed part
open Fips204 (part)
variable [X : ogive.Ext] {φ : Fns} {y : coordinator.Coordinator} {c : Coordinator} {x : session.Session} {s : Session}

/-- The parts without their seals. -/
def unsealedParts (φ : Fns) (c : Coordinator) (s : Session) (r : List Bytes) : Step (List (List ℕ)) := do
  c.lengths r 1664
  (List.range 3).mapM fun p => do
    let m ← must .malformed (unpack20 ((r[p]!).take 1600))
    pure (minus P m (sealing φ s.digests[p]! c.places[p]! (Session.sealOf r p)))
omit X in
theorem unsealed_eq (r : List Bytes) : s.unsealed φ c r =
    unsealedParts φ c s r >>= fun parts => pure (s.finish c parts (upTo 3 fun p => s.id ++ Session.sealOf r p)) := by
  unfold Session.unsealed unsealedParts
  exact (LawfulMonad.bind_assoc _ _ _).symm
omit X in
theorem mapM_snoc {α : Type} (f : ℕ → Step α) (k : ℕ) : (List.range (k + 1)).mapM f =
    (List.range k).mapM f >>= fun l => f k >>= fun a => pure (l ++ [a]) := by
  rw [List.range_succ, List.mapM_append]; simp
omit X in
theorem mapM_stop {α : Type} (f : ℕ → Step α) {k n : ℕ} {w : Why} (h : (List.range k).mapM f = .error w) (hk : k ≤ n) :
    (List.range n).mapM f = .error w := by
  induction hk with
  | refl => exact h
  | step _ ih => rw [mapM_snoc, ih]; rfl
theorem unsealed_spec (hX : Computes φ) (h : IsDesk y c) (hs : IsSession c.g.τ x s) (h3 : c.g.τ.form = .three)
    (replies : Slice (alloc.vec.Vec U8)) : session.Session.unsealed x y replies ⦃ r => Gave (fun a l => Parts a.1.val l 3 ∧
      owned a.2.val = upTo 3 fun p => s.id ++ Session.sealOf (owned replies.val) p) r (unsealedParts φ c s (owned replies.val)) ⦄ := by
  have := usize_big
  have w3 : c.g.τ.width = 3 := by simp [Terms.width, h3]
  unfold session.Session.unsealed unsealedParts
  refine spec_bind part_len_spec fun n hn => ?_
  step as ⟨m, hm⟩
  refine lengths_bind h replies m (m := 1664) (by omega) (post := fun st r => Gave (fun (a : alloc.vec.Vec (alloc.vec.Vec U32) × alloc.vec.Vec (alloc.vec.Vec U8)) l => Parts a.1.val l 3 ∧
      owned a.2.val = upTo 3 fun p => s.id ++ Session.sealOf (owned replies.val) p) r st) (fun e => ?_) fun sh => ?_
  · simp only [branch_err, bind_tc_ok, residual_err]
    exact (spec_ok _).2 rfl
  rw [w3] at sh
  simp only [branch_ok, bind_tc_ok]
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ (clone_array _ (fun _ => rfl) _)) fun v ⟨hv, _⟩ => ?_
  refine spec_bind (seals_spec replies sh v ⟨by simp [hv], fun l hl => ?_⟩) fun u hu => ?_
  · rw [hv, List.getElem!_eq_getElem?_getD, List.getElem?_replicate, if_pos (by exact hl), Option.getD_some, Array.repeat_val, bytes_zeros]; rfl
  generalize hf : (fun p => (do
    let m ← must .malformed (unpack20 (((owned replies.val)[p]!).take 1600))
    pure (minus P m (sealing φ s.digests[p]! c.places[p]! (Session.sealOf (owned replies.val) p))) : Step (List ℕ))) = f
  unfold session.Session.unsealed_loop1
  refine span_loop stepsSize _ (fun k (z : alloc.vec.Vec (alloc.vec.Vec U32) × alloc.vec.Vec (alloc.vec.Vec U8)) =>
    (∃ l, (List.range k).mapM f = .ok l ∧ Parts z.1.val l k) ∧
      owned z.2.val = upTo k fun p => s.id ++ Session.sealOf (owned replies.val) p) _ _ _ _ ⟨⟨[], rfl, rfl, rfl, by simp⟩, rfl⟩ ?_ ?_
  · rintro i it it' ⟨ps, out⟩ - hi e ⟨⟨l, e1, p1, p2, p3⟩, e2⟩
    dsimp only at p1 e2
    have hi : i.val < 3 := hi
    have lp : ps.val.length = i.val := by rw [← p2, ← p1, List.length_map]
    have lo : out.val.length = i.val := by rw [← owned_length, e2, upTo_length]
    simp only [session.Session.unsealed_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, lift]
    refine spec_bind (reply_spec sh i hi) fun t ⟨lt, et⟩ => spec_bind part_len_spec fun k hk =>
      spec_bind (vec_to t k (by omega)) fun b hb => ?_
    refine spec_bind (read_part_spec b (by simp [hb]; omega)) fun r hr => ?_
    rw [hb, bytes_take, et, hk] at hr
    rcases hr.cases with ⟨a, a', rfl, e3, rfl⟩ | ⟨a, rfl, e3⟩
    · obtain ⟨s1, s2⟩ := unpack20_shape (b := ((owned replies.val)[i.val]!).take 1600) (v := nats a.val) (by
        revert e3; cases unpack20 _ <;> simp [must])
      simp only [branch_ok, bind_tc_ok]
      refine spec_bind (digest_at hs i hi) fun d hd => spec_bind (place_spec h i (by omega)) fun j ⟨hj, _⟩ =>
        spec_bind (vec_index u i (by rw [hu.1]; exact hi)) fun q hq => spec_bind (sealing_spec hX d j _) fun mk hmk => ?_
      rw [to_slice_val, hq, hu.2 _ hi, hd, hj] at hmk
      obtain ⟨m1, m2⟩ := mask_shape (φ.flow .three "mask" [s.digests[i.val]!, le 2 c.places[i.val]!, Session.sealOf (owned replies.val) i.val])
      refine spec_bind half_z_spec fun z hz => spec_bind (unmask_spec a mk z hz (by simpa using s1) (by rw [← nats_length, hmk]; exact m1) s2
        (by rw [hmk]; exact m2)) fun g hg => ?_
      rw [hmk] at hg
      refine spec_bind (alloc.vec.Vec.push_spec ps g (by omega)) fun ps' hps => ?_
      refine spec_bind (id_spec hs) fun nm hnm => spec_bind (vec_index u i (by rw [hu.1]; exact hi)) fun q' hq' =>
        spec_bind (join_spec _ _ (by simp; omega)) fun jn hjn => ?_
      refine spec_bind (alloc.vec.Vec.push_spec out jn (by omega)) fun out' ho => (spec_ok _).2 ?_
      refine .inl ⟨_, rfl, ⟨l ++ [nats g.val], ?_, by simp [hps, p1], by simp [p2], fun a ha => ?_⟩, ?_⟩
      · rw [mapM_snoc, e1, ← hf]; simp only [step_ok, e3, step_pure, hg]
      · rcases List.mem_append.1 ha with k | k
        · exact p3 a k
        · rw [List.mem_singleton.1 k, hg]; exact minus_shape s1 m1
      · dsimp only
        rw [ho, owned_concat, e2, upTo_succ, hjn, bytes_append, to_slice_val, to_slice_val, hnm, hq', hu.2 _ hi]
    · simp only [branch_err, bind_tc_ok, residual_err]
      refine (spec_ok _).2 (.inr ⟨_, rfl, ?_⟩)
      rw [mapM_stop f (k := i.val + 1) (w := why a) (by rw [mapM_snoc, e1, ← hf]; simp only [step_ok, e3, step_err]) hi]
      rfl
  · rintro it it' ⟨ps, out⟩ e ⟨⟨l, e1, p⟩, e2⟩
    simp only [session.Session.unsealed_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [show List.range 3 = List.range (max (0#usize).val (3#usize).val) from rfl, e1]
    exact ⟨p, e2⟩
end Refine.Ogive.Sess
