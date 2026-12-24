import Refine.RimeWiderBound.Proof.Commit
import Refine.RimeWiderBound.Proof.Xor
/-! # Reveal and Flag -/
noncomputable section
namespace Refine.RimeWider.Bound
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open Rime (xorBytes)
open AllLive.Tie (vec_range vec_range_mut)
open Session

theorem upto_mut (v : alloc.vec.Vec U8) (b : Usize) (hb : b.val ≤ v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8) v ⟨b⟩
      ⦃ y back => y.val = v.val.take b.val ∧ ∀ z : Slice U8, z.val.length = b.val → (back z).val = z.val ++ v.val.drop b.val ⦄ := by
  unfold alloc.vec.Vec.index_mut
  refine spec_bind (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec ⟨b⟩ v.slice hb) ?_
  rintro ⟨y, back⟩ ⟨h0, -, h2⟩
  refine (spec_ok _).2 ⟨h0.trans (by rw [List.slice]; rfl), fun z hz => ?_⟩
  show (back z).val = _
  have e : min z.val.length (v.val.length - 0) = z.val.length := by omega
  rw [h2 z, List.setSlice!]
  show List.take _ v.val ++ List.take (min z.val.length (v.val.length - 0)) _ ++
    List.drop (0 + min z.val.length (v.val.length - 0)) v.val = _
  rw [e, List.take_length, List.take_zero, List.nil_append, zero_add, hz]
theorem full_mut {N : Usize} (z : Array U8 N) : core.array.Array.index_mut (core.ops.index.IndexMutSlice
    (core.slice.index.SliceIndexRangeFullSlice U8)) z () = ok (z.to_slice, z.from_slice) := by
  simp [core.array.Array.index_mut, core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexRangeFullSlice, core.slice.index.SliceIndexRangeFullSlice.index_mut]

variable [rime_wider.Bound] {φ : Fns} (hX : Computes φ) (hB : Hashes φ) {x : party.Signer} {a : Signer} (h : IsKeyed φ x a)
include hB h
theorem gate_spec (j : U16) (hj : j.val ∈ a.g.ρ.parties) (ss : Array U8 64#usize) (p q : U16) :
    party.bound.Signer.gate x j ss p q ⦃ y => bytes y.val = gate φ (a.key j.val) (bytes ss.val) p.val q.val ⦄ := by
  unfold party.bound.Signer.gate
  exact spec_bind (key_spec h j hj) fun k ek => spec_mono (hB.gate k ss p q) fun y ey => by rw [ey, ek]; rfl
section
variable {S : Parties} (hq : a.g.ρ.Quorum S) (hi : a.i ∈ S) (signers : Slice U16) (hs : nats signers.val = members S)
  (ss : Array U8 64#usize)
include hq hs
omit hB h in
theorem member (m : Usize) (hm : m.val < signers.val.length) : Slice.index_usize signers m
    ⦃ j => ∃ k : m.val < (members S).length, j.val = (members S)[m.val] ∧ j.val ∈ a.g.ρ.parties ⦄ := by
  have k : m.val < (members S).length := by rwa [← hs, nats_length]
  step as ⟨j, ej⟩
  have e : j.val = (members S)[m.val] := by rw [ej, Desks.signer_get hs hm k]
  exact ⟨k, e, mem_parties.2 (Finset.mem_Icc.1 (hq.2 (mem_members.1 (e ▸ List.getElem_mem k))))⟩
theorem opened_by_spec (b : Slice U8) :
    party.bound.Signer.opened_by x signers ss b ⦃ c => c = true ↔ bytes b.val = toward φ a S (bytes ss.val) ⦄ := by
  have ls : signers.val.length = (members S).length := by rw [← hs, nats_length]
  unfold party.bound.Signer.opened_by party.bound.Signer.opened_by_loop
  simp only [wipe.Wiped.new, bind_tc_ok, AllLive.Tie.array_full]
  refine spec_bind (index_loop _ (fun k (y : Array U8 32#usize) => bytes y.val = (upTo S a.i k).foldl
    (fun y j => xorBytes y (gate φ (a.key j) (bytes ss.val) j a.i)) (List.replicate 32 0))
    (fun y : Array U8 32#usize => bytes y.val = toward φ a S (bytes ss.val)) _ _ _ (by simp) (by simp [upTo, bytes]; rfl) ?_ ?_)
    fun y ey => spec_mono (same_spec _ b) fun c ec => ?_
  · intro m it it' y hm e I
    unfold party.bound.Signer.opened_by_loop.body
    simp only [e, bind_tc_ok, full_mut, AllLive.Tie.array_full, uncurry_apply_pair]
    refine spec_bind (member hq signers hs m (by simpa using hm)) fun j ⟨k, ej, hj⟩ => ?_
    rw [upTo_succ _ k, ← ej, ← h.party.1]
    split <;> rename_i c
    · rw [if_neg (by scalar_tac)]
      refine spec_bind (gate_spec hB h j hj ss j x.i) fun w ew => spec_bind (xor_spec _ _ (by simp)) fun z ⟨lz, ez⟩ =>
        (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [Array.from_slice_val _ _ (by simpa using lz), ez, to_slice_val, to_slice_val, List.foldl_append, ew, I, h.party.1]; rfl
    · rw [if_pos (by scalar_tac), List.append_nil, h.party.1]; exact (spec_ok _).2 ⟨_, rfl, I⟩
  · intro it it' y e I
    simp only [party.bound.Signer.opened_by_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [I, show signers.len.val = (members S).length by simpa using ls, upTo_all]; rfl
  · rw [ec, ← bytes_inj, to_slice_val, ey, eq_comm]
include hi
theorem covered_spec (sd : Array U8 48#usize) :
    party.bound.Signer.covered x sd signers ss ⦃ (Same · (covered φ a (bytes sd.val) S (bytes ss.val))) ⦄ := by
  have big := usize_big
  have ⟨t3, tn, n64, _⟩ := (tame h.group.row.listed).sizes
  have ls : signers.val.length = (members S).length := by rw [← hs, nats_length]
  have lT : signers.len.val = S.card := by rw [← members_length]; simpa using ls
  have cT := hq.1
  unfold party.bound.Signer.covered party.bound.Signer.covered_loop
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  refine spec_bind (alloc.vec.from_elem_spec _ 0#u8 i3 rfl) fun v ⟨ev, _⟩ => ?_
  have lv : v.val.length = 48 + 32 * (S.card - 1) := by rw [ev, List.length_replicate]; omega
  simp only [wipe.Wiped.new, bind_tc_ok, lift]
  refine spec_bind (upto_mut v 48#usize (by rw [lv]; simp)) ?_
  rintro ⟨s, back⟩ ⟨b1, b2⟩
  refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ s _ (by simp [b1, lv])) fun s2 e4 => ?_
  have v1 : (back s2).val = sd.val ++ v.val.drop 48 := by rw [b2 s2 (by simp [e4]), e4, to_slice_val]; rfl
  generalize hF : (fun l : List ℕ => l.foldl (fun y j => xorBytes y (cover φ (bytes ss.val) j a.i
    (gate φ (a.key j) (bytes ss.val) j a.i))) (bytes sd.val)) = F
  generalize hG : (fun l : List ℕ => l.flatMap fun j => gate φ (a.key j) (bytes ss.val) a.i j) = G
  have lF (l) : (F l).length = 48 := hF ▸ fold_length l (by simp) fun _ _ => H_length ..
  have lG (l) : (G l).length = 32 * l.length := by rw [← hG]; simp [List.length_flatMap, gate, H_length, mul_comm]
  refine spec_bind (index_loop _ (fun k (z : alloc.vec.Vec U8 × Usize) => z.1.val.length = 48 + 32 * (S.card - 1) ∧
    z.2.val = 48 + 32 * (upTo S a.i k).length ∧ (bytes z.1.val).take z.2.val = F (upTo S a.i k) ++ G (upTo S a.i k))
    (fun y : alloc.vec.Vec U8 => bytes y.val = covered φ a (bytes sd.val) S (bytes ss.val)) _ _ (back s2, 48#usize) (by simp)
    ⟨by rw [v1]; simp [lv], by simp [upTo], ?_⟩ ?_ ?_) fun y ey => spec_mono (to_vec_spec _) fun z ez => ?_
  · rw [← hF, ← hG, v1, bytes_append]; simp [upTo]
  · rintro m it it' ⟨y, p⟩ hm e ⟨I1, I2, I3⟩
    dsimp only at I1 I2 I3
    unfold party.bound.Signer.covered_loop.body
    simp only [e, bind_tc_ok, AllLive.Tie.array_full]
    refine spec_bind (member hq signers hs m (by simpa using hm)) fun j ⟨k, ej, hj⟩ => ?_
    split <;> rename_i c
    swap
    · refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [upTo_succ _ k, if_pos (by rw [← ej, ← h.party.1]; scalar_tac), List.append_nil]; exact ⟨I1, I2, I3⟩
    have ne : (members S)[m.val] ≠ a.i := by rw [← ej, ← h.party.1]; scalar_tac
    have room := upTo_lt hi k ne
    refine spec_bind (gate_spec hB h j hj ss j x.i) fun w ew => spec_bind (upto_mut y 48#usize (by rw [I1]; simp)) ?_
    rintro ⟨s, back⟩ ⟨b1, b2⟩
    have l0 : s.val.length = 48 := by rw [b1, List.length_take, I1]; simp
    refine spec_bind (hB.cover ss j x.i _) fun u eu => spec_bind (xor_spec s _ (by simp [l0])) fun s3 ⟨l3, e3'⟩ => ?_
    have y1 : (back s3).val = s3.val ++ y.val.drop 48 := b2 s3 (l3.trans l0)
    have ly : (back s3).val.length = y.val.length := by rw [y1, List.length_append, List.length_drop, l3, l0]; omega
    step as ⟨q, eq⟩
    refine spec_bind (vec_range_mut (back s3) p q (by omega) (by omega)) ?_
    rintro ⟨s4, back'⟩ ⟨c1, c2⟩
    refine spec_bind (gate_spec hB h j hj ss x.i j) fun w' ew' => spec_bind (core.slice.Slice.copy_from_slice.step_spec _ s4 _
      (by simp only [Slice.length, c1, List.length_take, List.length_drop, to_slice_val, w'.property]; simp; omega)) fun s6 e6 => ?_
    step as ⟨q', eq'⟩
    have y2 := c2 s6 (by rw [e6, to_slice_val]; simp; omega)
    refine ⟨_, rfl, ?_, ?_, ?_⟩
    · show (back' s6).val.length = _
      rw [y2]; simp only [List.length_append, List.length_take, List.length_drop, e6, to_slice_val, w'.property]; simp; omega
    · show q'.val = _
      rw [upTo_succ _ k, if_neg ne, List.length_append]; simp; omega
    · show (bytes (back' s6).val).take q'.val = _
      have t48 : (bytes y.val).take 48 = F (upTo S a.i m.val) := by
        rw [← List.take_left' (l₂ := G (upTo S a.i m.val)) (lF _), ← I3, List.take_take, Nat.min_eq_left (by omega)]
      have t : (bytes (back s3).val).take p.val = bytes s3.val ++ G (upTo S a.i m.val) := by
        rw [y1, bytes_append, bytes_drop, List.take_append, List.take_of_length_le (by rw [bytes_length]; omega), bytes_length, l3, l0,
          ← List.drop_take, I3, List.drop_left' (lF _)]
      rw [y2, bytes_append, List.take_left' (by simp [e6, w'.property]; omega), bytes_append, bytes_take, t, e6, to_slice_val, ew', e3', b1,
        bytes_take, to_slice_val, eu, to_slice_val, ew, upTo_succ _ k, if_neg ne, ← ej, h.party.1]
      erw [t48]
      rw [← hF, ← hG]
      simp only [List.foldl_append, List.flatMap_append, List.append_assoc, List.foldl_cons, List.foldl_nil, List.flatMap_cons,
        List.flatMap_nil, List.append_nil]
      rfl
  · rintro it it' ⟨y, p⟩ e ⟨I1, I2, I3⟩
    simp only [party.bound.Signer.covered_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    dsimp only at I1 I2 I3
    rw [show signers.len.val = (members S).length by simpa using ls, upTo_all] at I2 I3
    rw [others_length hi] at I2
    rw [List.take_of_length_le (by rw [bytes_length]; omega), ← hF, ← hG] at I3
    exact I3
  · rw [Same, ez, deref_val, ey]
end
include hX in
theorem reveal_spec (u : party.bound.Listed) (l : Listed) (b ctx msg : Slice U8) (hu : IsListed u l) (hf : Fit φ a l.c.owner) :
    party.bound.Signer.reveal_listed x u b ctx msg
      ⦃ (Gives (Sends IsRevealed) · (reveal φ a l (bytes b.val) (bytes ctx.val) (bytes msg.val))) ⦄ := by
  have hg := h.group
  have hρ := hg.row.listed
  have ⟨_, _, b10, b11, _, _, hK⟩ := (tame hρ).session
  have ⟨_, tn, n64, _⟩ := (tame hρ).sizes
  have eK := hg.row.session.2.2.2.1
  have big := usize_big
  have wr : a.g.sumLen ≤ 192 * 11 * 210 := Nat.mul_le_mul (by omega) hK
  unfold party.bound.Signer.reveal_listed reveal
  dsimp only
  refine spec_bind (owns_spec h hu.c.owner) fun y hy => ?_
  by_cases own : a.Owns φ l.c.owner
  swap
  · rw [hy, if_neg own, need_neg own]; simp only [try_err, passed_on, bind_tc_ok]; exact refuses rfl
  have eρ := hf own.1
  obtain ⟨es, ev, hq, hi⟩ := hu.set
  have hq' := eρ ▸ hq
  have hi' := own.2 ▸ hi
  rw [hy, if_pos own, need_pos own, bytes_length]
  simp only [try_ok, bind_tc_ok, Std.lift, to_vec_eq, AllLive.Tie.array_full, AllLive.Tie.slice_ne]
  have lv : u.signers.val.length = a.g.ρ.T := by rw [← nats_length, ev, members_length, hq'.1]
  refine spec_bind (reader_new_spec _) fun r1 ⟨a1, f1⟩ =>
    spec_bind (Usize.mul_spec (by rw [vec_len_val, lv]; show 64 * _ ≤ _; omega)) fun l1 e1 =>
    spec_bind (reader_take_spec r1 b l1 (by omega)) ?_
  replace e1 : l1.val = 64 * a.g.ρ.T := by rw [e1, vec_len_val, lv]; rfl
  rintro ⟨y2, r2⟩ ⟨f2, t2⟩
  rw [a1, e1, f1, zero_add] at t2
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
  rw [a2, e2, f2, f1] at t3
  split_ifs at t3 with c4
  swap
  · rw [need_neg (by omega)]; simp only [t3, uncurry_apply_pair, try_err, passed_on, bind_tc_ok]; exact refuses rfl
  obtain ⟨a3, sum, rfl, esum⟩ := t3
  simp only [uncurry_apply_pair, try_ok, bind_tc_ok]
  refine spec_bind (reader_done_spec r3 b) fun y4 t4 => ?_
  rw [t4, a3, f3, f2, f1]
  split
  swap
  · rename_i c5
    rw [need_neg (by omega)]; simp only [try_err, passed_on, bind_tc_ok]; exact refuses rfl
  rename_i c5
  rw [need_pos c5.symm]
  simp only [try_ok, bind_tc_ok]
  have e_ds : bytes ds.val = (bytes b.val).take (64 * a.g.ρ.T) := by rw [eds, bytes_part]; rfl
  have e_sum : bytes sum.val = (bytes b.val).drop (64 * a.g.ρ.T) := by
    rw [esum, part, List.take_of_length_le (by rw [List.length_drop]; omega), bytes_drop]
  have l_ds : ds.val.length = 64 * a.g.ρ.T := by rw [eds, part, List.length_take, List.length_drop]; omega
  have l_sum : sum.val.length = a.g.sumLen := by rw [esum, part, List.length_take, List.length_drop]; omega
  rw [← e_ds, ← e_sum]
  refine spec_bind (place_spec u.set x.i) fun j ej => ?_
  rw [h.party.1, es, ← idxOf_members hi'] at ej
  have jT : j.val < a.g.ρ.T := by
    rw [ej, ← hq'.1, ← members_length]; exact List.idxOf_lt_length_iff.2 (mem_members.2 hi')
  refine spec_bind (Usize.mul_spec (by show 64 * _ ≤ _; omega)) fun p ep => ?_
  replace ep : p.val = 64 * j.val := ep
  step as ⟨p', ep'⟩
  refine spec_bind (vec_range ⟨ds⟩ p p' (by omega) (by rw [vec_mk_val]; omega)) fun t et => ?_
  have mine : t.val = u.c.digest.to_slice.val ↔ Group.digestOf l.S (bytes ds.val) a.i = l.c.cm := by
    rw [← bytes_inj, et, ep', Nat.add_sub_cancel_left, vec_mk_val, ep, ej, to_slice_val, hu.c.digest, bytes_take, bytes_drop]; rfl
  by_cases c6 : Group.digestOf l.S (bytes ds.val) a.i = l.c.cm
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
  refine spec_bind (hB.session x.g.gid mu u.set _ _ _) fun ss ess => ?_
  replace ess : bytes ss.val = ssidOf φ (a.g.gid φ) (bytes mu.val) l.S (bytes ds.val) (bytes sum.val) l.hds := by
    rw [ess, deref_val, deref_val, deref_val, vec_mk_val, vec_mk_val, hg.gid, hu.hds, ssidOf, ← es, bitset_setOf (by scalar_tac)]; rfl
  refine spec_bind (covered_spec hB h hq' hi' _ (by rw [deref_val]; exact ev) ss _) fun out eo => (spec_ok _).2 ⟨⟨hu.c, ⟨es, ev, hq, hi⟩,
    rfl, ess, ⟨rfl, by rw [eρ]; exact (bytes_length _).trans l_ds⟩, rfl, by rw [eρ]; exact (bytes_length _).trans l_sum⟩, ?_⟩
  rwa [ess, hu.c.seed] at eo
theorem flag_spec {inner : Bytes → Except Why (Flagged × Bytes)} (u : party.Revealed) (r : Revealed) (b : Slice U8) (hu : IsRevealed u r)
    (hf : Fit φ a r.c.owner) (hi : ∀ s : Slice U8, x.flag u s ⦃ (Gives (Sends IsFlagged) · (inner (bytes s.val))) ⦄) :
    party.bound.Signer.flag_gated x u b ⦃ (Gives (Sends IsFlagged) · (flag φ a inner r (bytes b.val))) ⦄ := by
  have ⟨_, tn, n64, _⟩ := (tame h.group.row.listed).sizes
  have big := usize_big
  unfold party.bound.Signer.flag_gated flag
  refine spec_bind (owns_spec h hu.c.owner) fun y hy => ?_
  by_cases own : a.Owns φ r.c.owner
  swap
  · rw [hy, if_neg own, need_neg own]; simp only [try_err, passed_on, bind_tc_ok]; exact refuses rfl
  obtain ⟨es, ev, hq, -⟩ := hu.set
  rw [hf own.1] at hq
  rw [hy, if_pos own, need_pos own, bytes_length]
  simp only [try_ok, bind_tc_ok]
  have lv : u.signers.len.val = a.g.ρ.T := by rw [vec_len_val, ← nats_length, ev, members_length, hq.1]
  step as ⟨n, en⟩
  step as ⟨n', en'⟩
  rw [lv] at en
  split <;> rename_i c
  · rw [need_neg (by scalar_tac)]; exact refuses rfl
  have lb : b.val.length = 48 * a.g.ρ.T + 32 := by scalar_tac
  rw [need_pos lb]
  refine spec_bind (Dealer.slice_from b n (by omega)) fun s es' =>
    spec_bind (opened_by_spec hB h hq _ (by rw [deref_val]; exact ev) _ s) fun t et => ?_
  rw [es', bytes_drop, en, hu.session] at et
  split <;> rename_i d
  swap
  · rw [need_neg (mt et.2 d)]; exact refuses rfl
  rw [need_pos (et.1 d)]
  refine spec_bind (Dealer.slice_to b n (by omega)) fun s2 e2 => spec_mono (hi s2) fun y k => ?_
  rwa [e2, bytes_take, en] at k
end Refine.RimeWider.Bound
