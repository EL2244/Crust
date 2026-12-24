import Refine.Pingo.Proof.LateSteps.Answer.Read
/-! # Answer under late binding: masks and the point of a check value -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open Refine.Pingo.Signer (sizes)
open _root_.Pingo.Relation (Entry)
namespace Late.As
open An
variable {Γ : Family}
@[reducible] def wide : Loose := @Bound.loose kind
attribute [local instance] wide
variable [Keys] {key : key.Key} {K : Signer Γ} {O : Outside} {live} (c : Ctx key K O live)
  {call : session.Call} {b k : ℕ} {ct hash : Bytes} {o : List ℕ} (hc : CallIs Γ call b k ct hash o)
include c hc

theorem early_spec {mark} (pid : Digest) (ha : AheadIs K (bytes pid.val) b call.ahead.val.val mark) (a : Slot Γ) (hne : Γ.seat K.j b a ≠ K.j) (i x : Usize)
    (hi : i.val = a) (hx : x.val = Γ.seat K.j b a) (m : alloc.vec.Vec field.Fe) (hm : m.val = []) : session.bound.late.early_masks key call i x pid m ⦃ r =>
      Holds r.val (intPoints K (Γ.seat K.j b a) "pingo/early" (input (bytes pid.val) [b, K.party (Γ.seat K.j b a)]) (table.take 274)) ⦄ := by
  have big := @usize_big
  have sz := row_sizes c.isKey.row.1
  unfold session.bound.late.early_masks session.bound.late.early_points
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, alloc.vec.Vec.is_empty, bind_tc_ok, lift, bind_assoc]
  split
  · obtain ⟨s, es, hs⟩ := spec_imp_exists sizes_spec
    obtain ⟨n, en, lf⟩ := spec_imp_exists leaf_spec
    step with party_at c _ x hx as ⟨pa, hpa⟩
    step with input_spec c.words pid (Array.make 2#usize [call.b, pa]).to_slice (by simp) as ⟨blk, hb⟩
    replace hb : bytes blk.val = input (bytes pid.val) [b, K.party (Γ.seat K.j b a)] := by rw [hb]; simp [nats, hc.hb, hpa]
    rw [es, bind_tc_ok, en, bind_tc_ok]
    step as ⟨t, ht, tl⟩
    have nt : nats t.val = table.take 274 := by rw [ht, table, ← hs, lf]; simp [nats, List.map_take]
    have tl : t.val.length = 274 := by rw [← nats_length, nt, List.length_take, table_length]; rfl
    step with points_is c label_early _ x hx blk.deref t 0#usize (by rw [Slice.length, deref_val, ← bytes_length, hb, input_length]; simp)
      (fun k hk => table_le _ (List.mem_of_mem_take (by rw [← nt]; exact List.mem_map_of_mem hk))) (by simp [tl]) (by simp) as ⟨p, h1⟩
    rw [deref_val, hb, nt] at h1
    replace h1 := h1.1
    step with extend_spec' _ fe_clone m (alloc.vec.Vec.deref p.ints) (by simp [hm]) as ⟨r, hr⟩
    rw [hr, hm]; simpa using h1
  · rename_i ne
    cases mark
    · exact absurd ha (by simpa [AheadIs] using ne)
    simp only [AheadIs, if_true] at ha
    have := a.2
    step as ⟨v, hv⟩
    step with extend_spec' _ fe_clone m (alloc.vec.Vec.deref v) (by simp [hm]) as ⟨r, hr⟩
    rw [hr, hm]
    simpa using (show Holds v.val (intPoints K _ _ _ (table.take 274)) from ha.2 a hne v (by rw [hv, ← hi]; simp))

/-- The point, once masks, matrix and shift are found. -/
theorem point_end (pid : Bytes) (a : Slot Γ) (masked : Slice I128) (y : List ℤ) (y1 : ints masked.val = y) (y2 : masked.length = 327)
    (y3 : ∀ v ∈ masked.val, |v.val| < 2 ^ 126) (folding : Std.Array field.Fe 19#usize) (v) (y4 : Holds folding.val v) (w : latent.Twist) (κ : List ℤ)
    (nm : Slice U8) (rot : Slice I32) (sent : U16) (masks fold kappa : Slice field.Fe) (sums) (hp : pid.length = 64) (hct : ct.length = 64)
    (hh : hash.length = 48) (hn : bytes nm.val = statement (input pid [b, K.party (Γ.seat K.j b a)]) ct k hash) (hr : MatrixIs O rot.val w)
    (hs : sent.val = o[a.val]!)
    (hm : Holds masks.val (intPoints K (Γ.seat K.j b a) "pingo/early" (input pid [b, K.party (Γ.seat K.j b a)]) (table.take 274) ++
      intPoints K (Γ.seat K.j b a) "pingo/late" (input ct [k, K.party (Γ.seat K.j b a)]) (sizes.drop 258)))
    (hf : Holds fold.val ((List.range 19).map fun i => Γ.places.point (without (Γ.seat K.j b a) (K.foldPieces ct k (Γ.seat K.j b a) i)) K.j))
    (hk : Holds kappa.val (kappaPoints K pid (b % Γ.turns) (Γ.seat K.j b a) κ))
    (hu : Holds sums.val (List.ofFn fun l => Γ.places.point (without (Γ.seat K.j b a) fun U => ((K.bit pid b k a l U).toNat : F)) K.j)) :
    relation.late.point key.group.val.d ⟨nm, call.c, rot, w.shift, sent⟩ masked folding masks fold kappa sums ⦃ r => Is r
      (pointOf Γ.row (Signer.publicOf O (Common.sampleInBall fun i => Fips204.real.H hash i.val) w o[a.val]!)
        (statement (input pid [b, K.party (Γ.seat K.j b a)]) ct k hash)
        (Relation.points Γ.places (Γ.seat K.j b a) (K.masks pid b ct k a) ⟨fun t => κ[t.val]!, fun e => y[e.index]!, fun e => y[e.index + 16]!⟩ K.j)
        (fun l => (y[258 + l.val]! + centre l : ℤ) - Γ.places.point (without (Γ.seat K.j b a) fun U => (radiusPieces K pid b (Γ.seat K.j b a) l U : F)) K.j) y v
        ((List.range 19).map fun i => Γ.places.point (without (Γ.seat K.j b a) (K.foldPieces ct k (Γ.seat K.j b a) i)) K.j)) ⦄ := by
  have ia : a.val < o.length := by rw [hc.len]; exact a.2
  have os : o[a.val]! < 2 ^ 13 := by rw [getElem!_pos o _ ia]; exact hc.small _ (List.getElem_mem ia)
  have pub : IsPublic ⟨nm, call.c, rot, w.shift, sent⟩ (statement (input pid [b, K.party (Γ.seat K.j b a)]) ct k hash)
      (Signer.publicOf O (Common.sampleInBall fun i => Fips204.real.H hash i.val) w o[a.val]!) := by
    unfold IsPublic Signer.publicOf
    dsimp only
    refine ⟨hn, ?_, hc.hc, ball_small _, hr.1, hr.2, rfl, ?_⟩
    · show nm.val.length < _
      rw [← bytes_length, hn]; simp [statement, input_length, hp, hct, hh, Nm.two_length]
    · exact hs.trans (ZMod.val_cast_of_lt os).symm
  have l1 : (intPoints K (Γ.seat K.j b a) "pingo/early" (input pid [b, K.party (Γ.seat K.j b a)]) (table.take 274)).length = 274 := by
    rw [intPoints, List.length_map, List.length_range, List.length_take, table_length]; rfl
  have l2 : (sizes.drop 258).length = 53 := by rw [List.length_drop, An.sizes_length]
  subst y1
  refine ((related c.laws c.words _ _ _ _ _ c.isKey.row.1 pub).2 masked fold _ y2 hf (by simp)).2 _ _ folding _ masks kappa _ sums y3 y4 hm
    (by rw [List.length_append, l1, intPoints, List.length_map, List.length_range, l2]) ?_ ?_ ?_
  · have ll {R : Type} (s : Entry → R) (ρ : Fin 16 → R) : (listOf s ρ).length = 327 := by simp [listOf, order]
    refine List.ext_getElem (by rw [List.length_mapIdx, ll, ll]) fun i h1 h2 => ?_
    rw [ll] at h1
    rw [List.getElem_mapIdx, Nm.bang_eq, Nm.bang_eq (listOf Entry.centre _), listOf_at Entry.centre centre i]
    refine (listOf_at _ (fun n => (((ints masked.val)[258 + n]! + centre n : ℤ) : F) - Γ.places.point (without (Γ.seat K.j b a) fun U =>
      ((piece (K.ofSet "pingo/early" (input pid [b, K.party (Γ.seat K.j b a)]) U) (table.take 274) (258 + n) : ℤ) : F)) K.j) i).trans ?_
    split_ifs with p q
    · obtain ⟨e, rfl⟩ := Cl.index_onto i (by omega)
      rw [En.order_at, En.order_at, getElem!_pos (_ ++ _ : List F) _ (by rw [List.length_append]; omega), List.getElem_append_left (by omega), Nm.bang_eq,
        intPoints, range_bang _ (by rw [List.length_take, table_length]; omega)]
      rcases e with e | e
      · have e1 (f) : piece f (table.take 274) e.index = piece f (sizes.take 258) e.index := by
          rw [piece_take f _ (show e.index < 274 by have := leaf_index e; omega), ← table_take, piece_take f _ (leaf_index e)]
        simp only [show Entry.index (.inl e) = e.index from rfl, e1]
        push_cast; rfl
      · exact absurd p (not_lt.2 (later_index e).1)
    · rw [getElem!_pos (_ ++ _ : List F) _ (by rw [List.length_append]; omega), List.getElem_append_left (by omega), Nm.bang_eq,
        intPoints, range_bang _ (by rw [List.length_take, table_length]; omega), show 258 + (i - 258) = i by omega]
    · obtain ⟨e, he⟩ := Cl.index_onto (i - 16) (by omega)
      obtain rfl : i = e.index + 16 := by omega
      rw [Nat.add_sub_cancel, En.order_at, En.order_at]
      rcases e with e | e
      · exact absurd (leaf_index e) (by have : Entry.index (.inl e) = e.index := rfl; omega)
      have := later_index e
      have e0 : Entry.index (.inr e) = e.index := rfl
      rw [getElem!_pos (_ ++ _ : List F) _ (by rw [List.length_append, l1, intPoints, List.length_map, List.length_range]; omega),
        List.getElem_append_right (by omega), Nm.bang_eq, l1, intPoints, range_bang _ (by omega), e0, show e.index + 16 - 274 = e.index - 258 by omega]
      push_cast; rfl
  · convert hk using 1
    refine List.ext_getElem (by rw [kappaPoints, List.length_ofFn, List.length_map, List.length_range]) fun i h1 h2 => ?_
    simp only [kappaPoints, List.getElem_ofFn, List.getElem_map, List.getElem_range]
    rfl
  · convert hu using 3
    simp only [Relation.points, Relation.Sent.unmasked, Relation.Shared.map, Signer.masks, Int.cast_natCast]

end Late.As
end Refine.Pingo
