import Refine.MoulinMajorityFull.Proof.CodeStd
import Refine.MoulinMajorityFull.Proof.LandedMath
import Refine.MoulinMajorityFull.Proof.WireFieldCalls
import Rust.MoulinMajorityFull.Funs.Link
open moulin_majority_full.alloc.vec.Vec.Insts moulin_majority_full.quorum
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full
variable [X : MoulinMajority.Rust.Ext]

def msgStep (self : link.Link) (l : link.line.Line) (a : alloc.sync.Arc Quorum) (i : Usize)
    (a1 : alloc.sync.Arc (secret.Secret (alloc.vec.Vec U8))) (a2 a3 : Array U8 64#usize) (i1 : Usize)
    (s s1 : secret.Secret (alloc.vec.Vec U8)) (i2 i3 : U64) (dl : Option (alloc.sync.Arc packed.deal.PackedDeals)) (fields : Slice wire.Field)
    (data : alloc.vec.Vec (secret.Secret (alloc.vec.Vec U8))) (crew1 : Quorum) (i4 : Usize)
    (message : secret.Secret (alloc.vec.Vec U8)) (listed : alloc.vec.Vec Usize) :
    Result ((secret.Secret (alloc.vec.Vec U8)) × (alloc.vec.Vec Usize)) := do
  let field1 ← Slice.index_usize fields i4
  let entry ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (secret.Secret (alloc.vec.Vec U8))) data i4
  let b ← wire.Field.sends field1 crew1 self.place
  if b then
    do
    let v ← secret.Secret.Insts.CoreOpsDerefDeref.deref
      (Moulin_majority_fullSecretWipe U8.Insts.ZeroizeDefaultIsZeroes) entry
    let s2 := alloc.vec.Vec.deref v
    let message2 ← secret.SecretVec.extend_from_slice U8.Insts.ZeroizeDefaultIsZeroes message s2
    let r ← wire.Field.route field1
    let o ← link.tag_name r
    let message3 ←
      match o with
      | none => ok message2
      | some «name» =>
        if i2 = link.REPLAYS then ok message2
        else
          do
          let v1 ← secret.Secret.Insts.CoreOpsDerefDeref.deref
            (Moulin_majority_fullSecretWipe U8.Insts.ZeroizeDefaultIsZeroes) entry
          let s3 := alloc.vec.Vec.deref v1
          let tags ← link.Link.tags_out
            { line := l, quorum := a, place := i, keys := a1, rid := a2, digest := a3, round := i1,
              run_keys := s, seeds := s1, mode := i2, passed := i3, deals := dl } field1 «name» s3
          let v2 ← secret.Secret.Insts.CoreOpsDerefDeref.deref
            (Moulin_majority_fullSecretWipe U8.Insts.ZeroizeDefaultIsZeroes) tags
          let s4 := alloc.vec.Vec.deref v2
          secret.SecretVec.extend_from_slice U8.Insts.ZeroizeDefaultIsZeroes message2 s4
    let r1 ← wire.Field.route field1
    let b1 ← link.is_listed r1
    let v1 ← if b1 then alloc.vec.Vec.push listed i4 else ok listed
    ok (message3, v1)
  else ok (message, listed)

theorem body_eq (self : link.Link) (l : link.line.Line) (a : alloc.sync.Arc Quorum) (i : Usize)
    (a1 : alloc.sync.Arc (secret.Secret (alloc.vec.Vec U8))) (a2 a3 : Array U8 64#usize) (i1 : Usize)
    (s s1 : secret.Secret (alloc.vec.Vec U8)) (i2 i3 : U64) (dl : Option (alloc.sync.Arc packed.deal.PackedDeals)) (fields : Slice wire.Field)
    (data : alloc.vec.Vec (secret.Secret (alloc.vec.Vec U8))) (crew1 : Quorum) (i4 : Usize)
    (message : secret.Secret (alloc.vec.Vec U8)) (listed : alloc.vec.Vec Usize) (h : i4 < Slice.len fields) :
    link.Link.form_loop1.body self l a i a1 a2 a3 i1 s s1 i2 i3 dl fields data crew1 i4 message listed =
      (do let (m, v) ← msgStep self l a i a1 a2 a3 i1 s s1 i2 i3 dl fields data crew1 i4 message listed
          let i6 ← i4 + 1#usize
          ok (ControlFlow.cont (i6, m, v))) := by
  unfold link.Link.form_loop1.body
  simp only [msgStep, if_pos h, bind_assoc]
  rfl

omit X in
theorem sum_range_mono (f : ℕ → ℕ) {a b : ℕ} (h : a ≤ b) :
    ((List.range a).map f).sum ≤ ((List.range b).map f).sum := by
  induction b with
  | zero => rw [Nat.le_zero.1 h]
  | succ b ih =>
    by_cases hab : a ≤ b
    · refine (ih hab).trans ?_
      rw [List.range_succ, List.map_append, List.sum_append]; simp
    · rw [show a = b + 1 by omega]

theorem form_loop1_gen (self : link.Link) (l : link.line.Line) (a : alloc.sync.Arc Quorum) (i : Usize)
    (a1 : alloc.sync.Arc (secret.Secret (alloc.vec.Vec U8))) (a2 a3 : Array U8 64#usize) (i1 : Usize)
    (s s1 : secret.Secret (alloc.vec.Vec U8)) (i2 i3 : U64) (dl : Option (alloc.sync.Arc packed.deal.PackedDeals)) (fields : Slice wire.Field)
    (data : alloc.vec.Vec (secret.Secret (alloc.vec.Vec U8))) (crew1 : Quorum)
    (message : secret.Secret (alloc.vec.Vec U8)) (hm : (show alloc.vec.Vec U8 from message).val = [])
    (P : ℕ → List U8 → Prop) (L : ℕ → Prop) [DecidablePred L] (len : ℕ → ℕ)
    (hP : ∀ k ch, P k ch → ch.length = len k) (hsum : ((List.range fields.val.length).map len).sum ≤ Usize.max)
    (hstep : ∀ (k : Usize), k.val < fields.val.length → ∀ (m : secret.Secret (alloc.vec.Vec U8)) (ls : alloc.vec.Vec Usize),
      (show alloc.vec.Vec U8 from m).val.length + len k.val ≤ Usize.max → ls.val.length ≤ k.val →
      msgStep self l a i a1 a2 a3 i1 s s1 i2 i3 dl fields data crew1 k m ls ⦃ r => ∃ ch, P k.val ch ∧
        (show alloc.vec.Vec U8 from r.1).val = (show alloc.vec.Vec U8 from m).val ++ ch ∧
        r.2.val = ls.val ++ (if L k.val then [k] else []) ⦄) :
    link.Link.form_loop1 self l a i a1 a2 a3 i1 s s1 i2 i3 dl fields data crew1 0#usize message (alloc.vec.Vec.new Usize)
      ⦃ r => ∃ chs : List (List U8), chs.length = fields.val.length ∧ (∀ k (hk : k < chs.length), P k chs[k]) ∧
        (show alloc.vec.Vec U8 from r.1).val = chs.flatten ∧ r.2.val.map (·.val) = (List.range fields.val.length).filter L ⦄ := by
  unfold link.Link.form_loop1
  refine loop.spec_decr_nat (fun x => fields.val.length - x.1.val)
    (fun x => x.1.val ≤ fields.val.length ∧ ∃ chs : List (List U8), chs.length = x.1.val ∧ (∀ k (hk : k < chs.length), P k chs[k]) ∧
      (show alloc.vec.Vec U8 from x.2.1).val = chs.flatten ∧ x.2.2.val.map (·.val) = (List.range x.1.val).filter L) _ _ _ ?_
    ⟨by simp, [], rfl, by simp, by simp [hm], by simp [alloc.vec.Vec.new]⟩
  rintro ⟨k, m, ls⟩ ⟨a1', chs, hl, hp, hmv, hls⟩
  dsimp only at *
  by_cases hk : k.val < fields.val.length
  · have hk' : k < Slice.len fields := by scalar_tac
    rw [body_eq (h := hk')]
    have hlen : (show alloc.vec.Vec U8 from m).val.length = ((List.range k.val).map len).sum := by
      rw [hmv, List.length_flatten]
      rw [← hl]
      refine congrArg List.sum (List.ext_getElem (by simp) fun j h1 h2 => ?_)
      simp only [List.getElem_map, List.getElem_range]
      exact hP j _ (hp j (by simpa using h1))
    have hle := sum_range_mono len (show k.val + 1 ≤ fields.val.length by omega)
    rw [List.range_succ, List.map_append, List.sum_append] at hle
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hle
    have hlsl : ls.val.length ≤ k.val := by
      have := congrArg List.length hls
      simp only [List.length_map] at this
      rw [this]; exact (List.length_filter_le _ _).trans (by simp)
    refine spec_bind (hstep k hk m ls (by rw [hlen]; omega) hlsl) fun r ⟨ch, hpc, hr1, hr2⟩ => ?_
    obtain ⟨m', ls'⟩ := r
    step*
    refine ⟨by omega, ⟨chs ++ [ch], by simp [hl, i6_post], fun j hj => ?_, by simp [hr1, hmv], ?_⟩, by omega⟩
    · by_cases hj' : j < chs.length
      · rw [List.getElem_append_left hj']; exact hp j hj'
      · have : j = chs.length := by simp at hj; omega
        subst this
        rw [List.getElem_append_right (le_refl _)]; simpa [hl] using hpc
    · simp only at hr2
      rw [hr2, i6_post, List.map_append, hls, show k.val + 1 = k.val + 1 from rfl, List.range_succ, List.filter_append]
      by_cases hL : L k.val <;> simp [hL]
  · have e : k.val = fields.val.length := by omega
    rw [link.Link.form_loop1.body, if_neg (by scalar_tac)]
    simp only [spec_ok]
    exact ⟨chs, by rw [hl, e], hp, hmv, by rw [hls, e]⟩
end Refine.MoulinMajorityFull
