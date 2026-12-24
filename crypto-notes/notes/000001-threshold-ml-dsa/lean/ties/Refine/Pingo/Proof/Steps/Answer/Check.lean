import Refine.Pingo.Proof.Steps.Answer.Read
import Refine.Pingo.Proof.Claim
/-! # Answer: the tests on a proof and the points of the check values -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open Refine.Pingo.Signer (sizes entryWidths)
variable {Γ : Family}
namespace An

theorem ball_small (o : Common.Out) (k : Fin 256) : |Common.sampleInBall o k| ≤ 1 := by
  unfold Common.sampleInBall
  generalize (List.ofFn o).drop 8 = l
  refine List.foldlRecOn (motive := fun z : (ℕ → ℤ) × ℕ => ∀ i, |z.1 i| ≤ 1) l _ (fun _ => by simp) ?_ k
  rintro ⟨c, n⟩ h j - i
  dsimp only
  split
  · simp only [Function.update_apply]
    split_ifs <;> first | exact h _ | simp
  · exact h i
theorem holds_append {a b u v} (h : Holds a u) (h' : Holds b v) : Holds (a ++ b) (u ++ v) :=
  ⟨fun w hw => (List.mem_append.1 hw).elim (h.1 w) (h'.1 w), by rw [List.map_append, h.2, h'.2]⟩
theorem label_early : Named session.EARLY "pingo/early" := by
  unfold session.EARLY; exact ⟨(toStr_bytes _ (by decide)).trans (by decide), by decide, by decide⟩
theorem label_late : Named session.LATE "pingo/late" := by
  unfold session.LATE; exact ⟨(toStr_bytes _ (by decide)).trans (by decide), by decide, by decide⟩
theorem fe_clone (x : field.Fe) : core.clone.Clone.clone field.Fe.Insts.CoreCloneClone x = ok x := rfl
theorem ofFn_bang {R : Type} [Inhabited R] {n : ℕ} (g : Fin n → R) (i : Fin n) : (List.ofFn g)[i.val]! = g i := by
  rw [getElem!_pos _ _ (by rw [List.length_ofFn]; exact i.2), List.getElem_ofFn]
theorem input_length (d : Bytes) (n : List ℕ) : (input d n).length = d.length + 2 * n.length := by
  rw [input, List.length_append, Nm.flat_length _ 2 Nm.two_length]
theorem later_index (e : Relation.Later) : 258 ≤ e.index ∧ e.index < 311 := by revert e; decide
theorem leaf_index (e : Relation.Leaf) : e.index < 258 := by
  rcases e with t | _
  · exact t.2.trans (by norm_num)
  · show 257 < 258; norm_num
theorem range_bang {R : Type} [Inhabited R] (g : ℕ → R) {n i : ℕ} (h : i < n) : ((List.range n).map g)[i]! = g i := by
  rw [getElem!_pos _ _ (by simpa using h)]; simp

variable [X : Ext] {key : key.Key} {K : Signer Γ} {O : Outside} {live} (c : Ctx key K O live)
  {call : session.Call} {b k : ℕ} {ct hash : Bytes} {o : List ℕ} (hc : CallIs Γ call b k ct hash o)
include c

theorem party_at (p : Place Γ) (x : Usize) (hx : x.val = p) :
    key.set.index_usize x ⦃ r => r.val = K.party p ⦄ := by
  have hs := c.isKey.set.1
  have l : key.set.val.length = Γ.row.T := by simpa using congrArg List.length hs
  have := p.2
  step as ⟨r, hr⟩
  have := congrArg (·[p.val]!) hs
  simp only [getElem!_pos (nats key.set.val) p.val (by simp [l]), ofFn_bang] at this
  simpa [nats, hr, hx] using this
theorem actives_at (b : ℕ) (n : Usize) (hn : n.val = b % Γ.turns) :
    params.Row.actives key.group.val.d.row n ⦃ v => nats v.val = List.ofFn fun a => (Γ.seat K.j b a).val ⦄ := by
  have := ((seats Γ K.j _ c.isKey.row.1).2.1 n (by rw [hn]; exact Nat.mod_lt _ (Nm.turns_pos c.isKey.row.1).1)).1
  simpa only [hn, seat_mod] using this
omit c X in
theorem seat_at {v : List Usize} {b : ℕ} {j : Place Γ} (hv : nats v = List.ofFn fun a => (Γ.seat j b a).val) (a : Slot Γ) (h : a.val < v.length) :
    v[a.val].val = Γ.seat j b a := by
  have := congrArg (·[a.val]!) hv
  simp only [getElem!_pos (nats v) a.val (by simpa using h), ofFn_bang] at this
  simpa [nats] using this

theorem early_spec {pid mark} (ha : AheadIs K pid b call.ahead.val.val mark) (a : Slot Γ) (hne : Γ.seat K.j b a ≠ K.j) (i x : Usize)
    (hi : i.val = a) (hx : x.val = Γ.seat K.j b a) (blk : Slice U8) (hb : bytes blk.val = input pid [b, K.party (Γ.seat K.j b a)])
    (hp : pid.length = 64) (m : alloc.vec.Vec field.Fe) (hm : m.val = []) : session.early_masks key call i x blk m ⦃ r =>
      Holds r.val (intPoints K (Γ.seat K.j b a) "pingo/early" (input pid [b, K.party (Γ.seat K.j b a)]) (sizes.take 258)) ⦄ := by
  have big := @usize_big
  have sz := row_sizes c.isKey.row.1
  unfold session.early_masks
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
theorem point_end (pid : Bytes) (a : Slot Γ) (pr : session.Proof) (y) (hy : ProofIs K pr y) (w : latent.Twist) (κ : List ℤ)
    (nm : Slice U8) (rot : Slice I32) (sent : U16) (masks fold kappa : Slice field.Fe) (sums) (hp : pid.length = 64) (hct : ct.length = 64)
    (hh : hash.length = 48) (hn : bytes nm.val = statement (input pid [b, K.party (Γ.seat K.j b a)]) ct k hash) (hr : MatrixIs O rot.val w)
    (hs : sent.val = o[a.val]!)
    (hm : Holds masks.val (intPoints K (Γ.seat K.j b a) "pingo/early" (input pid [b, K.party (Γ.seat K.j b a)]) (sizes.take 258) ++
      intPoints K (Γ.seat K.j b a) "pingo/late" (input ct [k, K.party (Γ.seat K.j b a)]) (sizes.drop 258)))
    (hf : Holds fold.val ((List.range 19).map fun i => Γ.places.point (without (Γ.seat K.j b a) (K.foldPieces ct k (Γ.seat K.j b a) i)) K.j))
    (hk : Holds kappa.val (kappaPoints K pid (b % Γ.turns) (Γ.seat K.j b a) κ))
    (hu : Holds sums.val (List.ofFn fun l => Γ.places.point (without (Γ.seat K.j b a) fun U => ((K.bit pid b k a l U).toNat : F)) K.j)) :
    session.point key.group.val.d call ⟨nm, call.c, rot, w.shift, sent⟩ pr masks fold kappa sums ⦃ r => Is r
      (checkPoint Γ.row (Signer.publicOf O (Common.sampleInBall fun i => Fips204.real.H hash i.val) w o[a.val]!)
        (statement (input pid [b, K.party (Γ.seat K.j b a)]) ct k hash)
        (Relation.points Γ.places (Γ.seat K.j b a) (K.masks pid b ct k a)
          ⟨fun t => κ[t.val]!, fun e => y.2.2.1[e.index]!, fun e => y.2.2.1[e.index]!⟩ K.j) y.2.2.1 y.2.2.2
        ((List.range 19).map fun i => Γ.places.point (without (Γ.seat K.j b a) (K.foldPieces ct k (Γ.seat K.j b a) i)) K.j)) ⦄ := by
  obtain ⟨-, -, -, y1, y2, y3, y4⟩ := hy
  unfold session.point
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
  have l1 : (intPoints K (Γ.seat K.j b a) "pingo/early" (input pid [b, K.party (Γ.seat K.j b a)]) (sizes.take 258)).length = 258 := by
    rw [intPoints, List.length_map, List.length_range, List.length_take, sizes_length]; rfl
  have l2 : (sizes.drop 258).length = 53 := by rw [List.length_drop, sizes_length]
  have := (proves c.laws c.words _ _ _ _ _ (alloc.vec.Vec.deref pr.masked) fold _ c.isKey.row.1 pub (by simpa using y2) hf (by simp)).2
    (Relation.points Γ.places (Γ.seat K.j b a) (K.masks pid b ct k a)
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

end Refine.Pingo
