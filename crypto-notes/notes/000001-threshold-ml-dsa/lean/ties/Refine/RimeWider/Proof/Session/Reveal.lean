import Refine.RimeWider.Proof.Session.Tools
/-! # Reveal -/
noncomputable section
namespace Refine.RimeWider.Session
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)
open AllLive.Tie (get_set slice_index vec_index fill_list slice_range vec_range vec_range_mut range_get drop_get splice_get replicate_get word_lt)
open AllLive.Tie.Steer (vec_put vec_put' rows_spec copy_spec)

theorem signer_set_spec {x : group.Group} {ρ : Row} (h : IsRow x.row ρ) (i : U16) (b : Slice U8) (hb : b.val.length = 8) :
    party.signer_set x i b ⦃ o => if ρ.Quorum (setOf (number (bytes b.val))) ∧ i.val ∈ setOf (number (bytes b.val)) then
      ∃ s v, o = some (s, v) ∧ s.val = number (bytes b.val) ∧ nats v.val = members (setOf s.val) else o = none ⦄ := by
  have ⟨_, _, n64, _⟩ := (tame h.listed).sizes
  have ⟨_, eT, eN, _⟩ := h.sizes
  unfold party.signer_set
  simp only [lift, bind_tc_ok, Array.to_slice_mut]
  refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ b (by simp [hb])) fun s es => ?_
  subst es
  generalize hw : Array.from_slice (Array.repeat 8#usize 0#u8) s = w
  have ew : (core.num.U64.from_le_bytes w).val = number (bytes s.val) := by
    rw [u64_from_le, ← hw, Array.from_slice_val _ _ (by simp [hb])]
  generalize core.num.U64.from_le_bytes w = n at ew
  refine spec_bind (quorum_spec _ _ n i (by omega)) fun c ec => ?_
  rw [eT, eN, ← and_assoc] at ec
  replace ec : c = true ↔ ρ.Quorum (setOf n.val) ∧ i.val ∈ setOf n.val := ec
  rw [← ew]
  split
  · rename_i c0
    exact spec_bind (members_spec n) fun v hv => (spec_ok _).2 (by rw [if_pos (ec.1 c0)]; exact ⟨_, _, rfl, rfl, hv⟩)
  · rename_i c0
    exact (spec_ok _).2 (by rw [if_neg (mt ec.2 c0)])
/-- Reveal, for a signer that serves the set that the request names. -/
theorem reveal_spec [rime_wider.Ext] {φ : Fns} (hX : Computes φ) {x : party.Signer} {a : Signer} (h : IsKeyed φ x a) (u : party.Committed)
    (c : Committed) (b ctx msg : Slice U8) (hu : IsCommitted u c) (hf : Fit φ a c.owner)
    (hs : ∀ s : U64, s.val = num (bytes b.val) 0 8 → x.serves s = ok true) : x.reveal u b ctx msg
      ⦃ (Gives (Sends IsRevealed) · (a.reveal φ c (bytes b.val) (bytes ctx.val) (bytes msg.val))) ⦄ := by
  have hg := h.group
  have hρ := hg.row.listed
  have ⟨_, _, b10, b11, _, _, hK⟩ := (tame hρ).session
  have ⟨_, tn, n64, _⟩ := (tame hρ).sizes
  have eK := hg.row.session.2.2.2.1
  have big := usize_big
  have wr : a.g.sumLen ≤ 192 * 11 * 210 := Nat.mul_le_mul (by omega) hK
  unfold party.Signer.reveal Signer.reveal
  dsimp only
  refine spec_bind (owns_spec h hu.owner) fun y hy => ?_
  by_cases own : a.Owns φ c.owner
  swap
  · rw [hy, if_neg own, need_neg own]; simp only [try_err, passed_on, bind_tc_ok]; exact refuses rfl
  have eρ := hf own.1
  rw [hy, if_pos own, need_pos own, bytes_length]
  simp only [try_ok, bind_tc_ok, Std.lift, to_vec_eq, AllLive.Tie.array_full, AllLive.Tie.slice_ne]
  refine spec_bind (reader_new_spec _) fun r0 ⟨a0, f0⟩ => spec_bind (reader_take_spec r0 b _ (by omega)) ?_
  rintro ⟨y1, r1⟩ ⟨f1, t1⟩
  rw [a0, f0, show (8#usize : Usize).val = 8 from rfl, zero_add] at t1
  split_ifs at t1 with c1
  swap
  · rw [need_neg c1]; simp only [t1, uncurry_apply_pair, try_err, passed_on, bind_tc_ok]; exact refuses rfl
  obtain ⟨a1, w, rfl, ew⟩ := t1
  rw [need_pos c1]
  simp only [uncurry_apply_pair, try_ok, bind_tc_ok]
  refine spec_bind (signer_set_spec hg.row x.i w (by rw [ew, part, List.length_take, List.length_drop]; omega)) fun o ho => ?_
  rw [ew, bytes_part, h.party.1] at ho
  rw [num]
  split_ifs at ho with c2
  swap
  · rw [ho, need_neg c2]; exact refuses rfl
  obtain ⟨s, v, rfl, es, ev⟩ := ho
  have sv := hs s es
  rw [need_pos c2]
  rw [← es] at c2 ⊢
  have lv : v.val.length = a.g.ρ.T := by rw [← nats_length, ev, members_length, c2.1.1]
  simp only [uncurry_apply_pair, sv, bind_tc_ok, if_true]
  refine spec_bind (Usize.mul_spec (by rw [vec_len_val, lv]; show 64 * _ ≤ _; omega)) fun l1 e1 =>
    spec_bind (reader_take_spec r1 b l1 (by omega)) ?_
  replace e1 : l1.val = 64 * a.g.ρ.T := by rw [e1, vec_len_val, lv]; rfl
  rintro ⟨y2, r2⟩ ⟨f2, t2⟩
  rw [a1, e1, f1, f0] at t2
  split_ifs at t2 with c3
  swap
  · rw [need_neg (by omega)]; simp only [t2, uncurry_apply_pair, try_err, passed_on, bind_tc_ok]; exact refuses rfl
  obtain ⟨a2, ds, rfl, eds⟩ := t2
  simp only [uncurry_apply_pair, try_ok, bind_tc_ok]
  refine spec_bind (padded_len_spec hg.row) fun pl epl =>
    spec_bind (Usize.mul_spec (by rw [epl, eK, mul_comm]; exact wr.trans (by omega))) fun l2 e2 =>
    spec_bind (reader_take_spec r2 b l2 (by omega)) ?_
  replace e2 : l2.val = a.g.sumLen := by rw [e2, epl, eK, mul_comm]; rfl
  rintro ⟨y3, r3⟩ ⟨f3, t3⟩
  rw [a2, e2, f2, f1, f0] at t3
  split_ifs at t3 with c4
  swap
  · rw [need_neg (by omega)]; simp only [t3, uncurry_apply_pair, try_err, passed_on, bind_tc_ok]; exact refuses rfl
  obtain ⟨a3, sum, rfl, esum⟩ := t3
  simp only [uncurry_apply_pair, try_ok, bind_tc_ok]
  refine spec_bind (reader_done_spec r3 b) fun y4 t4 => ?_
  rw [t4, a3, f3, f2, f1, f0]
  split
  swap
  · rename_i c5
    rw [need_neg (by omega)]; simp only [try_err, passed_on, bind_tc_ok]; exact refuses rfl
  rename_i c5
  rw [need_pos c5.symm]
  simp only [try_ok, bind_tc_ok]
  have e_ds : bytes ds.val = part (bytes b.val) 8 (64 * a.g.ρ.T) := by rw [eds, bytes_part]
  have e_sum : bytes sum.val = (bytes b.val).drop (8 + 64 * a.g.ρ.T) := by
    rw [esum, part, List.take_of_length_le (by rw [List.length_drop]; omega), bytes_drop]
  have l_ds : ds.val.length = 64 * a.g.ρ.T := by rw [eds, part, List.length_take, List.length_drop]; omega
  have l_sum : sum.val.length = a.g.sumLen := by rw [esum, part, List.length_take, List.length_drop]; omega
  rw [← e_ds, ← e_sum]
  refine spec_bind (place_spec s x.i) fun j ej => ?_
  rw [h.party.1, ← idxOf_members c2.2] at ej
  have jT : j.val < a.g.ρ.T := by
    rw [ej, ← c2.1.1, ← members_length]; exact List.idxOf_lt_length_iff.2 (mem_members.2 c2.2)
  refine spec_bind (Usize.mul_spec (by show 64 * _ ≤ _; omega)) fun p ep => ?_
  replace ep : p.val = 64 * j.val := ep
  step as ⟨p', ep'⟩
  refine spec_bind (vec_range ⟨ds⟩ p p' (by omega) (by rw [vec_mk_val]; omega)) fun t et => ?_
  have mine : t.val = u.digest.to_slice.val ↔ Group.digestOf (setOf s.val) (bytes ds.val) a.i = c.cm := by
    rw [← bytes_inj, et, ep', Nat.add_sub_cancel_left, vec_mk_val, ep, ej, to_slice_val, hu.digest, bytes_take, bytes_drop]; rfl
  by_cases c6 : Group.digestOf (setOf s.val) (bytes ds.val) a.i = c.cm
  swap
  · rw [need_neg c6, if_pos (by simpa only [mine, Bool.not_eq_true', decide_eq_false_iff_not] using c6)]; exact refuses rfl
  rw [need_pos c6, if_neg (by simpa only [mine, Bool.not_eq_true', decide_eq_false_iff_not, not_not] using c6)]
  refine spec_bind (mu_spec hX hg ctx msg) fun y5 t5 => ?_
  generalize a.g.mu φ (bytes ctx.val) (bytes msg.val) = m at t5
  cases y5 <;> cases m <;> try exact t5.elim
  swap
  · simp only [try_err, passed_on, bind_tc_ok]; exact refuses t5
  rename_i mu m
  obtain rfl : bytes mu.val = m := t5
  simp only [try_ok, bind_tc_ok]
  refine spec_bind (hX.session x.g.gid mu s _ _) fun ss ess => (spec_ok _).2 ⟨⟨hu, ⟨rfl, ev, eρ ▸ c2.1, own.2 ▸ c2.2⟩, rfl, ?_,
    ⟨rfl, by rw [eρ]; exact (bytes_length _).trans l_ds⟩, rfl, by rw [eρ]; exact (bytes_length _).trans l_sum⟩, ?_⟩
  · rw [ess, deref_val, deref_val, vec_mk_val, vec_mk_val, hg.gid, bitset_setOf (by scalar_tac)]; rfl
  · exact (congrArg bytes (to_slice_val _)).trans hu.seed
end Refine.RimeWider.Session
