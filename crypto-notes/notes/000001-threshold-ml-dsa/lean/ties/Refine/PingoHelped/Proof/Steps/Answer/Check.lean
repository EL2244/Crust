import Refine.Pingo.Proof.Steps.Answer.Check
import Refine.PingoHelped.Proof.Steps.Answer.Read
/-! # Answer: the tests on a proof and the points of the check values -/
noncomputable section
namespace Refine.PingoHelped
open Refine.Pingo hiding run_within sizes_length input_length
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo hiding First dig Stage pairs Block nodeOf Named blocking folding Pick Roots Masked Weighs Pool
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open Refine.Pingo.Signer (sizes entryWidths)
variable {Γ : Family}
namespace An
open Refine.Pingo.An

theorem label_early : Named glaze_helped.session.EARLY "pingo/early" := by
  unfold glaze_helped.session.EARLY; exact ⟨(toStr_bytes _ (by decide)).trans (by decide), by decide, by decide⟩
theorem label_late : Named glaze_helped.session.LATE "pingo/late" := by
  unfold glaze_helped.session.LATE; exact ⟨(toStr_bytes _ (by decide)).trans (by decide), by decide, by decide⟩

theorem seat_at {K : Signer Γ} {v : List Usize} {b : ℕ} (hv : nats v = List.ofFn fun a => (K.seat b a).val) (a : Slot Γ) (h : a.val < v.length) :
    v[a.val].val = K.seat b a := Refine.Pingo.An.seat_at hv a h

variable [X : glaze_helped.Ext] {key : glaze_helped.key.Key} {K : Signer Γ} {O : Outside} {live} (c : Ctx key K O live)
  {call : glaze_helped.session.Call} {b k : ℕ} {ct hash : Bytes} {o : List ℕ} (hc : CallIs Γ call b k ct hash o)
include c

theorem party_at (p : Place Γ) (x : Usize) (hx : x.val = p) :
    key.order.index_usize x ⦃ r => r.val = K.party p ⦄ := by
  have hs := c.isKey.set.2.2.1
  have l : key.order.val.length = Γ.row.T := by simpa using congrArg List.length hs
  have := p.2
  step as ⟨r, hr⟩
  have := congrArg (·[p.val]!) hs
  simp only [getElem!_pos (nats key.order.val) p.val (by simp [l]), ofFn_bang] at this
  simpa [nats, hr, hx] using this
theorem actives_at (b : ℕ) (n : Usize) (hn : n.val = b) :
    glaze_helped.key.Group.actives key.group.val n ⦃ v => nats v.val = List.ofFn fun a => (K.seat b a).val ⦄ := hn ▸ c.actives_spec n

theorem early_spec {pid mark} (ha : AheadIs K pid b call.ahead.val.val mark) (a : Slot Γ) (hne : K.seat b a ≠ K.j) (i x : Usize)
    (hi : i.val = a) (hx : x.val = K.seat b a) (blk : Slice U8) (hb : bytes blk.val = input pid [b, K.party (K.seat b a)])
    (hp : pid.length = 64) (m : alloc.vec.Vec field.Fe) (hm : m.val = []) : glaze_helped.session.early_masks key call i x blk m ⦃ r =>
      Holds r.val (intPoints K (K.seat b a) "pingo/early" (input pid [b, K.party (K.seat b a)]) (sizes.take 258)) ⦄ := by
  have big := @usize_big
  have sz := row_sizes c.isKey.group.row.1
  unfold glaze_helped.session.early_masks
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, alloc.vec.Vec.is_empty, bind_tc_ok]
  split
  · obtain ⟨s, es, hs⟩ := spec_imp_exists sizes_eq
    have lf : params.LEAF.val = 258 := by simp [params.LEAF]
    rw [es, bind_tc_ok]
    step as ⟨t, ht, tl⟩
    have nt : nats t.val = sizes.take 258 := by rw [ht, ← hs, lf]; simp [nats, List.map_take]
    have tl : t.val.length = 258 := by rw [← nats_length, nt, List.length_take, sizes_length]; rfl
    step with points_is c label_early _ x hx blk t 0#usize (by rw [Slice.length, ← bytes_length, hb, input_length, hp]; simp)
      (fun k hk => sizes_le _ (List.mem_of_mem_take (by rw [← nt]; exact List.mem_map_of_mem hk))) (by simp [tl]) (by simp) as ⟨p, h1⟩
    rw [hb, nt] at h1
    replace h1 := h1.1
    step with extend_spec' _ fe_clone m (alloc.vec.Vec.deref p.ints) (by simp [hm]) as ⟨r, hr⟩
    rw [hr, hm]; simpa using h1
  · rename_i ne
    cases mark
    · exact absurd ha (by simpa [AheadIs] using ne)
    simp only [AheadIs, if_true, Loose.leaf] at ha
    have := a.2
    step as ⟨v, hv⟩
    step with extend_spec' _ fe_clone m (alloc.vec.Vec.deref v) (by simp [hm]) as ⟨r, hr⟩
    rw [hr, hm]
    simpa using ha.2 a hne v (by rw [hv, ← hi]; simp)

include hc
/-- The point, once masks, matrix and shift are found. -/
theorem point_end (pid : Bytes) (a : Slot Γ) (pr : glaze_helped.session.Proof) (y) (hy : ProofIs K pr y) (w : latent.Twist) (κ : List ℤ)
    (nm : Slice U8) (rot : Slice I32) (sent : U16) (masks fold kappa : Slice field.Fe) (sums) (hp : pid.length = 64) (hct : ct.length = 64)
    (hh : hash.length = 48) (hn : bytes nm.val = statement (input pid [b, K.party (K.seat b a)]) ct k hash) (hr : MatrixIs O rot.val w)
    (hs : sent.val = o[a.val]!)
    (hm : Holds masks.val (intPoints K (K.seat b a) "pingo/early" (input pid [b, K.party (K.seat b a)]) (sizes.take 258) ++
      intPoints K (K.seat b a) "pingo/late" (input ct [k, K.party (K.seat b a)]) (sizes.drop 258)))
    (hf : Holds fold.val ((List.range 19).map fun i => Γ.places.point (without (K.seat b a) (K.foldPieces ct k (K.seat b a) i)) K.j))
    (hk : Holds kappa.val (kappaPoints K pid (K.turn b) (K.seat b a) κ))
    (hu : Holds sums.val (List.ofFn fun l => Γ.places.point (without (K.seat b a) fun U => ((K.bit pid b k a l U).toNat : F)) K.j)) :
    glaze_helped.session.point key.group.val.d call ⟨nm, call.c, rot, w.shift, sent⟩ pr masks fold kappa sums ⦃ r => Is r
      (checkPoint Γ.row (Signer.publicOf O (Common.sampleInBall fun i => Fips204.real.H hash i.val) w o[a.val]!)
        (statement (input pid [b, K.party (K.seat b a)]) ct k hash)
        (Relation.points Γ.places (K.seat b a) (K.masks pid b ct k a)
          ⟨fun t => κ[t.val]!, fun e => y.2.2.1[e.index]!, fun e => y.2.2.1[e.index]!⟩ K.j) y.2.2.1 y.2.2.2
        ((List.range 19).map fun i => Γ.places.point (without (K.seat b a) (K.foldPieces ct k (K.seat b a) i)) K.j)) ⦄ := by
  obtain ⟨-, -, -, y1, y2, y3, y4⟩ := hy
  unfold glaze_helped.session.point
  have ia : a.val < o.length := by rw [hc.len]; exact a.2
  have os : o[a.val]! < 2 ^ 13 := by rw [getElem!_pos o _ ia]; exact hc.small _ (List.getElem_mem ia)
  have pub : IsPublic ⟨nm, call.c, rot, w.shift, sent⟩ (statement (input pid [b, K.party (K.seat b a)]) ct k hash)
      (Signer.publicOf O (Common.sampleInBall fun i => Fips204.real.H hash i.val) w o[a.val]!) := by
    unfold IsPublic Signer.publicOf
    dsimp only
    refine ⟨hn, ?_, hc.hc, ball_small _, hr.1, hr.2, rfl, ?_⟩
    · show nm.val.length < _
      rw [← bytes_length, hn]; simp [statement, input_length, hp, hct, hh, Nm.two_length]
    · exact hs.trans (ZMod.val_cast_of_lt os).symm
  have l1 : (intPoints K (K.seat b a) "pingo/early" (input pid [b, K.party (K.seat b a)]) (sizes.take 258)).length = 258 := by
    rw [intPoints, List.length_map, List.length_range, List.length_take, sizes_length]; rfl
  have l2 : (sizes.drop 258).length = 53 := by rw [List.length_drop, sizes_length]
  have := (proves c.laws c.words _ _ _ _ _ (alloc.vec.Vec.deref pr.masked) fold _ c.isKey.group.row.1 pub (by simpa using y2) hf (by simp)).2
    (Relation.points Γ.places (K.seat b a) (K.masks pid b ct k a)
      ⟨fun t => κ[t.val]!, fun e => y.2.2.1[e.index]!, fun e => y.2.2.1[e.index]!⟩ K.j) pr.folding _ masks kappa _ sums
    (by simpa using y3) y4 hm (by rw [List.length_append, l1, intPoints, List.length_map, List.length_range, l2]) ?_ ?_ ?_
  · rwa [deref_val, y1] at this
  · rw [deref_val, y1]
    rintro (e | e)
    · have := leaf_index e
      show _ = ((y.2.2.1[e.index]! + e.centre : ℤ) : F) - (_ ++ _ : List F)[e.index]!
      rw [getElem!_pos (_ ++ _ : List F) _ (by rw [List.length_append]; omega), List.getElem_append_left (by omega), Nm.bang_eq, intPoints,
        range_bang _ (by rw [List.length_take, sizes_length]; omega)]
      push_cast; rfl
    · have := later_index e
      show _ = ((y.2.2.1[e.index]! + e.centre : ℤ) : F) - (_ ++ _ : List F)[e.index]!
      rw [getElem!_pos (_ ++ _ : List F) _ (by rw [List.length_append, l1, intPoints, List.length_map, List.length_range]; omega),
        List.getElem_append_right (by omega), Nm.bang_eq, l1, intPoints, range_bang _ (by omega)]
      push_cast; rfl
  · convert hk using 1
    refine List.ext_getElem (by rw [kappaPoints, List.length_ofFn, List.length_map, List.length_range]) fun i h1 h2 => ?_
    simp only [kappaPoints, List.getElem_ofFn, List.getElem_map, List.getElem_range]
    rfl
  · convert hu using 3
    simp only [Relation.points, Relation.Sent.unmasked, Relation.Shared.map, Signer.masks, Int.cast_natCast]

end An

end Refine.PingoHelped
