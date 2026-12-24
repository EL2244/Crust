import Refine.RimeEarned.Proof.Respond.Tools
import Refine.RimeEarned.Proof.View
/-! # The other signers and the tags -/
noncomputable section
namespace Refine.RimeEarned.Resp
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group} {T : Type}
variable {sx : signer.Signer} {a : Signer}
omit [rime_earned.Ext] in
theorem members_erase (ρ : Row) {s t i : ℕ} (hi : ρ.base ≤ i) (h : ∀ b < 64, t.testBit b = (s.testBit b && decide (b ≠ i - ρ.base))) :
    ρ.members t = (ρ.members s).erase i := by
  have nd : (ρ.members s).Nodup := (List.nodup_range.filter _).map fun _ _ e => Nat.add_right_cancel e
  rw [nd.erase_eq_filter, Row.members, Row.members, List.filter_map, List.filter_filter]
  refine congrArg _ (List.filter_congr fun b hb => ?_)
  rw [h b (List.mem_range.1 hb), Bool.and_comm]
  congr 1
  rw [Bool.eq_iff_iff]; simp; omega
theorem others_spec (hs : IsSigner sx a) (set : U64) (hq : a.g.ρ.Quorum set.val ∧ a.i ∈ a.g.ρ.members set.val) :
    respond.others sx set ⦃ v => nats v.val = a.others set.val ∧ v.val.length ≤ 16 ∧
      ∀ k < v.val.length, a.g.ρ.base ≤ (v.val[k]!).val ∧ (v.val[k]!).val < a.g.ρ.base + a.g.ρ.N ∧ (v.val[k]!).val ≠ a.i ⦄ := by
  obtain ⟨p1, p2, p3⟩ := hs.party
  have n := hs.group.row.sizes.N; have t := hs.group.row.sizes.T
  unfold respond.others
  refine spec_bind (first_party_spec hs.group.row) fun b hb => spec_bind (U16.sub_spec (by omega)) fun i hi => ?_
  have ei : i.val = a.i - a.g.ρ.base := by have := hi.1; omega
  step as ⟨o, ho⟩
  have eo : o.val = 2 ^ i.val := by
    rw [ho, Nat.shiftLeft_eq, Nat.one_mul, U64.size, U64.numBits]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by simp; omega))
  simp only [lift, bind_tc_ok]
  refine spec_mono (members_spec hs.group.row _) fun v hv => ?_
  rw [members_erase a.g.ρ (s := set.val) p2 fun b hb => ?_] at hv
  swap
  · have (o : U64) : (~~~o).val.testBit b = (decide (b < 64) && !o.val.testBit b) := by
      show (~~~o.bv).toNat.testBit b = _
      rw [BitVec.testBit_toNat, BitVec.getLsbD_not]; rfl
    rw [UScalar.val_and, Nat.testBit_and, this, eo, ← ei, Nat.testBit_two_pow]
    simp [hb, eq_comm]
  have nd : (a.g.ρ.members set.val).Nodup := (members_rise _).imp Nat.ne_of_lt
  refine ⟨hv, ?_, fun k hk => ?_⟩
  · have := List.length_erase_of_mem hq.2
    rw [← hv, nats_length, hq.1.2] at this; omega
  · have m : (v.val[k]!).val ∈ (a.g.ρ.members set.val).erase a.i := by rw [← nats_at, ← hv]; exact get_mem (by rwa [nats_length])
    rw [nd.mem_erase_iff] at m
    exact ⟨(hq.1.range m.2).1, (hq.1.range m.2).2, m.1⟩
theorem tagged_with_spec (hs : IsSigner sx a) (set : U64) (hq : a.g.ρ.Quorum set.val ∧ a.i ∈ a.g.ρ.members set.val) :
    respond.tagged_with sx set ⦃ v => nats v.val = (if a.g.ρ.kind = .fixed then [] else a.others set.val) ∧ v.val.length ≤ 16 ∧
      ∀ k < v.val.length, signer.Signer.pair sx v.val[k]! ⦃ w => bytes w.val = a.pair (v.val[k]!).val ⦄ ⦄ := by
  unfold respond.tagged_with
  rw [kind_fixed hs.group.row, bind_tc_ok]
  split <;> rename_i c <;> rw [decide_eq_true_eq] at c
  · rw [if_pos c]; exact (spec_ok _).2 ⟨rfl, by simp, by simp⟩
  · rw [if_neg c]
    exact spec_mono (others_spec hs set hq) fun v ⟨v1, v2, v3⟩ => ⟨v1, v2, fun k hk => hs.pair c _ (v3 k hk).1 (v3 k hk).2.1 (v3 k hk).2.2⟩
theorem tag_spec (C : Laws φ) (key) (i l : U16) (vw) :
    respond.tag key i l vw ⦃ r => bytes r.val = Signer.tag φ (bytes key.val) i.val l.val (bytes vw.val) ⦄ := by
  have := @usize_big
  unfold respond.tag
  step as ⟨block, hb⟩
  simp only [lift, bind_tc_ok]
  refine spec_bind (h_spec _ "tag" (by rw [Array.val_to_slice]; decide) (by simp)) fun f0 ⟨h0, l0⟩ => ?_
  refine spec_bind (part_spec h0 _ (by simp [l0]; omega)) fun f1 ⟨h1, l1⟩ => ?_
  have l1 : f1.input.length = 72 := by rw [l1, l0]; simp
  refine spec_bind (word_spec h1 _ (by omega)) fun f2 ⟨h2, l2⟩ => ?_
  refine spec_bind (word_spec h2 _ (by omega)) fun f3 ⟨h3, _⟩ => ?_
  refine spec_bind (public_spec C h3 _) fun lb hl => ?_
  simp only [core.array.Array.index_mut, core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexRangeFullSlice.index_mut, bind_tc_ok]
  refine spec_bind (C.f _ _ _ _ _ (by simp) (by simp)) fun s hs' => ?_
  have ls : s.val.length = 1 := by simpa using congrArg List.length hs'
  have e : (block.from_slice s).val = s.val := Array.from_slice_val _ _ ls
  step as ⟨w, hw⟩
  step as ⟨r, hr⟩
  have e0 : bytes w.val = φ.block (bytes key.val) 17 0 (φ.H "tag" [bytes vw.val, le 2 i.val, le 2 l.val]) := by
    have := congrArg (·[0]?) hs'
    simp only [Head.hash, Array.val_to_slice, List.nil_append, List.cons_append] at hl
    simp [List.getElem?_eq_getElem (show 0 < s.val.length by omega), hl, frame.TAGS] at this
    rw [← this, hw]; simp [e]
  rw [hr, Signer.tag, ← e0]; simp [part, bytes_take]
theorem still_ok (hs : IsSigner sx a) : respond.still_sound sx = ok (.Ok ()) := by
  unfold respond.still_sound; rw [hs.sound, bind_tc_ok]; rfl
theorem tags_length (hs : IsSigner sx a) (set : U64) (hq : a.g.ρ.Quorum set.val ∧ a.i ∈ a.g.ρ.members set.val) (vw) :
    (a.tags φ set.val vw).length ≤ 32 * 16 := by
  obtain ⟨v, -, v1, v2, -⟩ := spec_imp_exists (others_spec hs set hq)
  rw [Signer.tags]
  split
  · simp
  rw [← v1, List.length_flatMap]
  refine (List.sum_le_card_nsmul _ 32 fun z hz => ?_).trans (by simp; omega)
  obtain ⟨l, -, rfl⟩ := List.mem_map.1 hz
  exact List.length_take_le _ _
theorem put_tags_spec (C : Laws φ) (hs : IsSigner sx a) (set : U64) (hq : a.g.ρ.Quorum set.val ∧ a.i ∈ a.g.ρ.members set.val) (vw)
    (out : alloc.vec.Vec U8) (ho : out.val.length ≤ 2 ^ 20) :
    respond.put_tags sx set vw out ⦃ r => bytes r.val = bytes out.val ++ a.tags φ set.val (bytes vw.val) ⦄ := by
  have big := @usize_big
  unfold respond.put_tags
  refine spec_bind (tagged_with_spec hs set hq) fun v ⟨v1, v2, v3⟩ => ?_
  rw [show a.tags φ set.val (bytes vw.val) = (nats v.val).flatMap fun l => Signer.tag φ (a.pair l) a.i l (bytes vw.val) by
    rw [v1, Signer.tags]; split <;> rfl]
  unfold respond.put_tags_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec U8) => r.val.length = out.val.length + 32 * k ∧ bytes r.val = bytes out.val ++
    ((nats v.val).take k).flatMap fun l => Signer.tag φ (a.pair l) a.i l (bytes vw.val)) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro k it it' r hk e ⟨a1, a2⟩
    have hk : k.val < v.val.length := by simpa using hk
    unfold respond.put_tags_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (vec_index v k hk) fun l hl => ?_
    refine spec_bind (hl ▸ v3 _ hk) fun w hw => ?_
    refine spec_bind (vec_index v k hk) fun l' hl' => ?_
    refine spec_bind (tag_spec C w sx.i l' vw) fun t ht => ?_
    simp only [full_index, bind_tc_ok]
    step
    refine spec_bind (extend_spec _ _ (by simp; omega)) fun r' hr => (spec_ok _).2 ⟨_, rfl, by rw [hr]; simp; omega, ?_⟩
    rw [hr, bytes_append, a2, take_flat _ _ _ (by rwa [nats_length]), List.append_assoc, nats_at, Array.val_to_slice, ht, hw,
      hs.party.1, hl, hl']
  · rintro it it' r e ⟨-, a2⟩
    unfold respond.put_tags_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at a2⟩
theorem tagged_spec (C : Laws φ) (hs : IsSigner sx a) (set : U64) (hq : a.g.ρ.Quorum set.val ∧ a.i ∈ a.g.ρ.members set.val) (vw)
    (tags : Slice U8) : respond.tagged sx set vw tags ⦃ r => r = true ↔ bytes tags.val = a.expects φ set.val (bytes vw.val) ⦄ := by
  have big := @usize_big
  unfold respond.tagged
  refine spec_bind (tagged_with_spec hs set hq) fun v ⟨v1, v2, v3⟩ => ?_
  rw [show a.expects φ set.val (bytes vw.val) = (nats v.val).flatMap fun l => Signer.tag φ (a.pair l) l a.i (bytes vw.val) by
    rw [v1, Signer.expects]; split <;> rfl]
  refine spec_bind (Usize.mul_spec (by rw [vec_len_val]; simp; omega)) fun i1 _ => ?_
  step as ⟨want, hwant⟩
  refine spec_bind (Pₘ := fun r => bytes r.val = (nats v.val).flatMap fun l => Signer.tag φ (a.pair l) l a.i (bytes vw.val)) ?_ fun r hr => ?_
  · unfold respond.tagged_loop
    refine index_loop _ (fun k (r : alloc.vec.Vec U8) => r.val.length = 32 * k ∧ bytes r.val = ((nats v.val).take k).flatMap fun l =>
      Signer.tag φ (a.pair l) l a.i (bytes vw.val)) _ _ _ _ (by simp) ⟨by simp [hwant], by simp [hwant]⟩ ?_ ?_
    · rintro k it it' r hk e ⟨a1, a2⟩
      have hk : k.val < v.val.length := by simpa using hk
      unfold respond.tagged_loop.body
      simp only [e, bind_tc_ok]
      refine spec_bind (vec_index v k hk) fun l hl => ?_
      refine spec_bind (hl ▸ v3 _ hk) fun w hw => ?_
      refine spec_bind (vec_index v k hk) fun l' hl' => ?_
      refine spec_bind (tag_spec C w l' sx.i vw) fun t ht => ?_
      simp only [full_index, bind_tc_ok]
      refine spec_bind (extend_spec _ _ (by simp; omega)) fun r' hr => (spec_ok _).2 ⟨_, rfl, by rw [hr]; simp; omega, ?_⟩
      rw [hr, bytes_append, a2, take_flat _ _ _ (by rwa [nats_length]), nats_at, Array.val_to_slice, ht, hw, hs.party.1, hl, hl']
    · rintro it it' r e ⟨-, a2⟩
      unfold respond.tagged_loop.body
      simp only [e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at a2⟩
  refine spec_mono (same_spec _ _) fun b hb => ?_
  rw [hb, ← hr, deref_val, bytes_inj, eq_comm]
end Refine.RimeEarned.Resp
