import Refine.AllLive.Proof.Coordinator.Ready
/-! # Session::committed: the digests and the sum of the padded cells -/
noncomputable section
namespace AllLive.Tie
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar all_live
open Common hiding fixed
open AllLive (Row Record Parcel Share Use Point Signer Committed Session Flagged load commit reveal flag respond
  deal encapsulate H rows)
open Rime (B Key)
open Refine.Mldsa (Poly SignedPoly Red AllUnder AllRed IsMatrix IsPublicOn)
theorem vec_tail {T : Type} (s : alloc.vec.Vec T) (a : Usize) (ha : a.val ≤ s.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice T) s ⟨a⟩ ⦃ x => x.val = s.val.drop a.val ⦄ := by
  step as ⟨x, h, _⟩
  exact h
variable [X : all_live.Ext] {φ : Fns} {O : Oracles}

theorem desk_committed_claim : ∀ r ∈ rows, ∀ g rec, (links φ O r).group g rec → ∀ vs : Slice (alloc.vec.Vec U8),
    coordinator.Session.committed g vs ⦃ res =>
    if vs.length ≠ r.N then Refuses res .refused else
    match firstOff (owned vs.val) (64 + 192 * r.bits * r.K) with
    | some j => Refuses res (.party (j + 1))
    | none => Gives res fun s => IsDesk φ O r s rec (committedDesk φ O rec (owned vs.val)) ⦄ := by
  intro r hr g rec hg vs
  have hg : IsGroup φ O g rec := hg
  have ⟨_, _, n25⟩ := (tame hr).sizes
  have ⟨_, b11⟩ := (tame hr).bits
  have ⟨_, k805⟩ := (tame hr).K
  have big := usize_big
  have wr : 192 * r.bits * r.K ≤ 192 * 11 * 805 := Nat.mul_le_mul (by omega) k805
  have eb := hg.row.bits
  have eK := hg.row.attempts
  unfold coordinator.Session.committed coordinator.Session.committed_loop
  refine spec_bind (parties_row hg.row) fun n hn => ?_
  by_cases c : vs.length ≠ r.N
  · rw [if_pos (by scalar_tac), spec_ok, if_pos c]; exact ⟨_, rfl, rfl⟩
  have lv : vs.val.length = r.N := not_not.1 c
  rw [if_neg (by scalar_tac)]
  simp only [if_neg c]
  refine spec_bind (padded_len_spec hg.row hr) fun pl hpl =>
    spec_bind (Usize.mul_spec (by rw [hpl, eK, mul_comm]; omega)) fun len hlen => ?_
  have hlen : len.val = 192 * r.bits * r.K := by rw [hlen, hpl, eK, mul_comm]
  step as ⟨all, hall⟩
  refine spec_bind (misfit_spec vs _ (by omega)) fun j hj => ?_
  rw [hall, hlen] at hj
  cases off : firstOff (owned vs.val) (64 + 192 * r.bits * r.K) with
  | some n =>
    rw [off] at hj
    simp only [require_some hj, try_err, passed_on, bind_tc_ok, spec_ok]; exact blames hj
  | none =>
  rw [off] at hj
  simp only [require_zero hj, try_ok, bind_tc_ok, K_val, Std.lift, alloc.vec.Vec.deref_mut]
  refine spec_bind (Usize.mul_spec (by rw [eK]; show 6 * _ ≤ _; omega)) fun m hm => ?_
  have hm : m.val = 6 * r.K := by rw [hm, eK]; rfl
  refine spec_bind (copies_spec core.clone.CloneU32 (fun _ => rfl) _ _) fun zero hz => ?_
  let val (j p : ℕ) := unpackAt ((owned vs.val).getD j []) 64 r.bits p
  let I (n : ℕ) (s : alloc.vec.Vec U8 × alloc.vec.Vec Poly) := s.1.val.length = 64 * n ∧
    bytes s.1.val = (List.range n).flatMap (fun j => ((owned vs.val).getD j []).take 64) ∧ s.2.val.length = 6 * r.K ∧
    AllUnder (2 ^ r.bits) s.2.val (6 * r.K) ∧ ∀ p < 1536 * r.K, word s.2.val p = (∑ j ∈ Finset.range n, val j p) % 2 ^ r.bits
  have z0 (l : ℕ) (hl : l < 6 * r.K) (j : ℕ) (hj : j < 256) : ((zero.val[l]!).val[j]!).val = 0 := by
    have e : zero.val[l]! = Array.repeat 256#usize 0#u32 := by
      rw [hz, hm, getElem!_pos (List.replicate _ _) l (by simpa using hl), List.getElem_replicate]
    rw [e, Array.repeat_val, getElem!_pos (List.replicate _ _) j (by rw [List.length_replicate]; exact hj), List.getElem_replicate]; rfl
  refine spec_bind (index_loop _ I (I r.N) _ _ _ (by simp) ⟨by simp, by simp, by rw [hz]; simp [hm],
    ⟨by rw [hz]; simp [hm], fun l hl j hj => by rw [z0 l hl j hj]; positivity⟩,
    fun p hp => by rw [word, z0 _ (by omega) _ (by omega)]; simp⟩ ?_ ?_) ?_
  · rintro i it it' ⟨ds, tot⟩ hi e ⟨l1, b1, l2, u2, w2⟩
    have hi : i.val < vs.val.length := by simpa using hi
    have li := fits_of_none off (owned_length _ ▸ hi)
    rw [owned_at _ hi, bytes_length] at li
    dsimp only at l1 b1 l2 u2 w2
    unfold coordinator.Session.committed_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, K_val, Std.lift, alloc.vec.Vec.deref_mut]
    step as ⟨u, hu⟩
    have lu : u.val.length = 64 + 192 * r.bits * r.K := by rw [hu]; exact li
    step as ⟨s, hs, _⟩
    replace hs : s.val = u.val.take 64 := by rw [hs, List.slice]; simp
    refine spec_bind (extend_spec _ _ (by rw [hs, List.length_take]; omega)) fun ds' hd => ?_
    step as ⟨u', hu'⟩
    refine spec_bind (vec_tail u' _ (by rw [hu']; show 64 ≤ _; omega)) fun t ht => ?_
    refine spec_bind (Usize.mul_spec (by rw [eK]; show 6 * _ ≤ _; omega)) fun m' hm' => ?_
    have hm' : m'.val = 6 * r.K := by rw [hm', eK]; rfl
    refine spec_bind (take_spec t _ m' (by omega) (by omega) (by
      rw [ht, List.length_drop, hu', li, eb, hm']; show _ ≤ 64 + _ - 64
      rw [Nat.add_sub_cancel_left]; exact le_of_eq (by ring))) fun x ⟨x1, _, x3⟩ => ?_
    refine spec_bind (padded_add_spec _ _ _ (by omega) (by simp only [Slice.length, deref_val]; exact (x1.trans hm').trans l2.symm))
      fun y ⟨y1, y2, y3⟩ => (spec_ok _).2 ⟨_, rfl, ?_, ?_, y1.trans l2, ?_, fun p hp => ?_⟩
    · show ds'.val.length = _
      rw [hd, List.length_append, hs, List.length_take]; omega
    · show bytes ds'.val = _
      rw [hd, bytes_append, b1, List.range_succ, List.flatMap_append, hs, bytes_take, hu]
      simp [owned_at _ hi, -List.getD_eq_getElem?_getD]
    · have : y.val.length = 6 * r.K := y1.trans l2
      rw [← eb, ← this]; exact y2
    · refine (y3 p (by show p < 256 * tot.val.length; omega)).trans ?_
      show (word tot.val p + _) % _ = _
      rw [w2 p hp, deref_val, x3 p (by omega), ht, bytes_drop, unpackAt_drop, hu', ← owned_at _ hi, eb, Finset.sum_range_succ,
        Nat.mod_add_mod]; rfl
  · rintro it it' ⟨ds, tot⟩ e h
    unfold coordinator.Session.committed_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by simpa [lv] using h⟩
  rintro ⟨ds, tot⟩ ⟨-, b1, l2, u2, w2⟩
  dsimp only at b1 l2 u2 w2
  simp only [uncurry_apply_pair]
  step as ⟨sum, hsum⟩
  have ls : sum.val.length = 192 * r.bits * r.K := by rw [hsum]; simp [hlen]
  refine spec_bind (put_spec tot.deref _ _ _ (by omega) (by omega) (by rw [deref_val, l2, eb]; exact u2)
    (by rw [deref_val, l2, eb]; show 0 + _ ≤ sum.val.length; rw [ls]; exact le_of_eq (by ring))) fun out ⟨o1, _⟩ => ?_
  rw [deref_val, l2, eb, packed_wraps r (∑ j : r.Party, wrapsAt r ((owned vs.val).getD j.val []) 64) _ fun k i => ?_] at o1
  · have o1 : bytes out.val = (bytes sum.val).take 0 ++ _ ++ (bytes sum.val).drop (0 + _) := o1
    rw [wrapsBytes_length, List.drop_of_length_le (by rw [bytes_length]; omega), List.take_zero, List.nil_append, List.append_nil] at o1
    refine (spec_ok _).2 ⟨_, rfl, ⟨hg.gid, rfl⟩, rfl, ?_, o1, by simp [committedDesk, bytes]; rfl,
      fun h => absurd h (by show ¬ 3 ≤ 1; omega), .nil, fun _ => ⟨rfl, rfl⟩, Nat.zero_le _, rfl⟩
    show bytes ds.val = each fun j : r.Party => part ((owned vs.val).getD j.val []) 0 64
    rw [b1, each, ← List.map_coe_finRange_eq_range, List.flatMap_map]
    refine List.flatMap_congr fun j _ => ?_
    have := fits_of_none off (j := j.val) (by rw [owned_length, lv]; exact j.isLt)
    rw [bs_part _ _ _ (by omega), List.drop_zero]
  · have := k.isLt; have := i.isLt
    rw [w2 _ (by nlinarith), Finset.sum_apply, Finset.sum_apply, ← ZMod.val_natCast, Nat.cast_sum, Finset.sum_range]
    refine congrArg ZMod.val (Finset.sum_congr rfl fun j _ => ?_)
    rw [← ZMod.natCast_zmod_val (wrapsAt r _ 64 k i), wrapsAt_val]
end AllLive.Tie
