import Refine.MoulinHelped.Core.Proof.Gauss.DrawBase
import Refine.MoulinHelped.Proof.Channel.Draw
import Refine.MoulinHelped.Proof.Key.Kernels
import Refine.MoulinHelped.Proof.Key.LateIs
open Common Refine.Moulin MoulinMajority MoulinHelped
/-! # The weights of the random sums, the wide masks, and a party's terms of round 24 -/
noncomputable section
namespace Refine.Helped.Key
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Helped.Circ Refine.Helped.Pts
open Moulin.Engine (nth)
variable {G : Setup} {X : Tables} {role : Role} {ρ : ℕ} {y : Bytes} {sid : Dig} {keep : OutputShares} {s : keygen.KeyGen} {H : Here G}

theorem pack_size (f : Bool × ℕ) (v : Vals) : (MoulinHelped.pack [f] v).length = Form.size [f] := by simp [MoulinHelped.pack, le]
theorem pack_cons (f : Bool × ℕ) (M : Form) (v : Vals) : MoulinHelped.pack (f :: M) v = MoulinHelped.pack [f] v ++ MoulinHelped.pack M (skip (span f) v) := by
  simp only [MoulinHelped.pack, List.append_nil]
theorem half_p (z : Twin) : half false z = z.1 := rfl
theorem half_q (z : Twin) : half true z = z.2 := rfl
theorem pack_same {b : Bool} {n : ℕ} {v v' : Vals} (h : ∀ i < n, half b (v i) = half b (v' i)) : MoulinHelped.pack [(b, n)] v = MoulinHelped.pack [(b, n)] v' := by
  cases b <;> refine Byte.pack_congr _ _ _ (fun i hi => ?_) fun i hi => ?_ <;> simp [Form.span, span] at hi <;> exact h i hi
/-- The stream under the name of the weights starts with their row. -/
theorem tie_read (sid : Dig) (ω : Omega) (l : Fin 21) :
    (X.gOf "tie" [List.ofFn sid, MoulinHelped.pack [(false, 12)] (ofP (nth ω)), le 2 l]).read 0 1280 = List.ofFn (X.ora (.tie sid ω) l) := by
  have h : label "tie" = label "tie" ∧ ∃ x : Dig × Omega × Fin 21, encode [List.ofFn sid, MoulinHelped.pack [(false, 12)] (ofP (nth ω)), le 2 l] =
      encode [List.ofFn x.1, MoulinHelped.pack [(false, 12)] (ofP (nth x.2.1)), le 2 x.2.2] := ⟨rfl, (sid, ω, l), rfl⟩
  have e : h.2.choose = (sid, ω, l) := by
    have := Code.encode_inj_of_lengths (by simp only [List.map_cons, List.length_ofFn, pack_size, le, List.length_map, List.length_range]) h.2.choose_spec
    generalize h.2.choose = x at this
    obtain ⟨a, b, c⟩ := x
    simp only [List.cons.injEq, and_true] at this
    obtain ⟨h1, h2, h3⟩ := this
    have e2 := congrArg (MoulinHelped.unpack [(false, 12)]) h2
    rw [Byte.unpack_pack, Byte.unpack_pack] at e2
    refine Prod.ext (List.ofFn_injective h1).symm (Prod.ext (funext fun i => ?_) (Fin.ext ?_))
    · have := congrArg (fun v => (v i.val).1) e2
      simpa [cut, Form.span, span, ofP, nth, i.isLt] using this.symm
    · have := congrArg (fun v => (v.getD 0 0).val) h3
      have := l.isLt; have := c.isLt
      simp [le, List.range_succ] at *
      omega
  have g : X.gOf "tie" [List.ofFn sid, MoulinHelped.pack [(false, 12)] (ofP (nth ω)), le 2 l] = fun n : Fin (2 ^ 25) => if n.val < 1280 then
      nth (X.ora (.tie h.2.choose.1 h.2.choose.2.1) h.2.choose.2.2) n else X.fn (.g (label "tie")
        (encode [List.ofFn sid, MoulinHelped.pack [(false, 12)] (ofP (nth ω)), le 2 l])) n := by
    unfold Tables.gOf Tables.call
    exact dif_pos h
  rw [g, e]
  unfold Stream.read
  refine List.ext_getElem (by rw [List.length_map, List.length_range, List.length_ofFn]) fun i a b => ?_
  have hi : i < 1280 := by rwa [List.length_ofFn] at b
  rw [List.getElem_ofFn, List.getElem_map, List.getElem_range, Nat.zero_add, nth, dif_pos (by omega), if_pos hi, nth, dif_pos hi]
theorem weight_row_spec {session seeds : Slice U8} {ω : Omega} (h1 : bytes session.val = List.ofFn sid)
    (h2 : bytes seeds.val = MoulinHelped.pack [(false, 12)] (ofP (nth ω))) (l : U16) (hl : l.val < 21) :
    keygen.weight_row (X := X.ext) session seeds l ⦃ r => bytes r.val = List.ofFn (X.ora (.tie sid ω) ⟨l.val, hl⟩) ⦄ := by
  unfold keygen.weight_row
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (X.g_spec label_tie _) fun u hu => spec_bind (hu.at.bytes 1280#usize (by decide)) fun ⟨a, _⟩ ⟨ha, _⟩ => ?_
  refine spec_mono (to_vec_spec _) fun r e => ?_
  rw [e, to_slice_val, ha, ← tie_read]
  simp [parts, Array.make, h1, h2, u16_to_le]

/-- The streams of the wide masks under the key that the seed gives. -/
abbrev wideStream (X : Tables) (seed : Array U8 64#usize) (j : Fin 4) : MoulinHelped.Stream :=
  X.gOf "draw" [(X.gOf "source" [bytes seed.val, [], le 8 3]).read 0 64, text "wide", le 2 j]
theorem wide_one (key : Slice U8) (j : U8) :
    keygen.wide (X := X.ext) key j ⦃ r => Opens r (X.gOf "draw" [bytes key.val, text "wide", le 2 j.val]) ⦄ := by
  unfold keygen.wide
  simp only [Std.lift, bind_tc_ok]
  refine spec_mono (X.g_under_spec key label_draw _) fun r e => ?_
  have e1 : le 2 j.val = [byte j, 0] := by
    have : j.val < 256 := by scalar_tac
    simp only [le, List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons, List.map_nil, pow_zero, Nat.div_one,
      pow_one, Nat.div_eq_of_lt this, List.cons.injEq, and_true]
    exact ⟨Fin.ext (Nat.mod_eq_of_lt this), rfl⟩
  rw [e1]; exact e
theorem wide_masks_spec (seed : Array U8 64#usize) :
    keygen.wide_masks (X := X.ext) seed ⦃ v => (alloc.vec.Vec.val v).length = 1301 ∧ (∀ x ∈ alloc.vec.Vec.val v, |x.val| < 2 ^ 61) ∧
      ∀ n, wideOf (wideStream X seed) n = (((ints (alloc.vec.Vec.val v)).getD n 0 : ℤ) : Twin) ⦄ := by
  have fw : suite.FOR_WIDE.val = 3 := by unfold suite.FOR_WIDE; rfl
  unfold keygen.wide_masks
  simp only [secret_new, secret_deref, bind_tc_ok]
  refine spec_bind (source_spec X seed _) fun u hu => spec_bind (hu.at.bytes 64#usize (by decide)) fun ⟨a, _⟩ ⟨ha, _⟩ => ?_
  have ix : core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8)) a () = ok a.to_slice := rfl
  simp only [Std.uncurry_apply_pair, bind_tc_ok, ix]
  rw [fw] at ha
  refine spec_bind (wide_one _ _) fun a0 h0 => spec_bind (wide_one _ _) fun a1 h1 => spec_bind (wide_one _ _) fun a2 h2 =>
    spec_bind (wide_one _ _) fun a3 h3 => spec_bind Draw.wide_law_spec fun law hl => spec_bind wide1301 fun n hn => ?_
  rw [to_slice_val, ha] at h0 h1 h2 h3
  have ho : ∀ j, (hj : j < (Array.make 4#usize [a0, a1, a2, a3]).val.length) → Opens (Array.make 4#usize [a0, a1, a2, a3]).val[j] (nth (wideStream X seed) j) :=
    fun j hj => by
      have : j < 4 := hj
      interval_cases j
      exacts [h0, h1, h2, h3]
  obtain ⟨v, e, b1, -, b3⟩ := spec_imp_exists (Draw.sample_wideOf (X := X.core) _ law n ho hl hn)
  obtain ⟨k1, k2⟩ := Prod.mk.inj hl
  have fits : (Draw.weightsOf law).sum * 155 < 2 ^ 61 := by rw [Draw.weightsOf, k1, k2]; decide +kernel
  obtain ⟨v', e', hv⟩ := spec_imp_exists (Draw.sample_opens (X := X.core) _ law n ho (by omega) (by omega) (by omega))
  obtain rfl : v' = v := by rw [e] at e'; simpa using e'.symm
  rw [e]
  refine (spec_ok _).2 ⟨b1, fun x hx => ?_, b3⟩
  have : x.val ∈ ints (alloc.vec.Vec.val v') := List.mem_map_of_mem hx
  rw [show ints (alloc.vec.Vec.val v') = _ from hv] at this
  obtain ⟨i, hi, e⟩ := List.mem_map.1 this
  rw [← e, ← Draw.gaOf_eq (fun j _ => reads_nth _) (show (Draw.chainOf law).1 ≤ 20 by rw [hl]; decide) (by have := List.mem_range.1 hi; omega)]
  exact (Draw.gaOf_le ..).trans_lt (by exact_mod_cast fits)

theorem Lately.party (h : Lately role ρ y sid keep s H) : H.l.party ∈ H.l.task.parties := by
  have := h.ch.member
  rw [mem_partiesOf, h.task] at this
  rw [h.task]; exact this.resolve_right (by simp [Task.receivers])
theorem Lately.keyed (h : Lately .live ρ y sid keep s H) : H.Keyed := fun j hj ne e => by
  have := (h.keys rfl).2 j hj ne; rw [e] at this; cases this
/-- The pad of round 24 under the pair keys. -/
theorem move_pad_spec {F : Type} {I : field.Scalar F} {b : Bool} {L : Laws I (modulus b)} (S : Side L b) (h : Lately .live ρ y sid keep s H)
    (hN : H.Named X) {olds : alloc.vec.Vec Usize} (ho : nats olds.val = placesOf H.l.task H.l.task.partyList) {v : Slice F} {z : Vals} {c : ℕ} (hv : HoldsIn L b v.val c z) (hc : c ≤ 4269) :
    channel.Channel.pad (X := X.ext) I s.ch (Rust.toStr "") 0#usize olds.deref v ⦃ r => HoldsIn L b r.val c (z + padOver H.l.party H.l.task.parties H.own.streams .online) ⦄ :=
  h.ch.pad_holds (by simp) hN S (.late (bytes_inj.1 ((toStr_bytes "" (by simp)).trans rfl)) b) subset_rfl h.party (by rw [if_pos rfl]; exact ⟨rfl, h.past, h.keyed⟩)
    (by rw [deref_val]; exact ho) hv (by omega)
theorem holds_deref {F : Type} {I : field.Scalar F} {b : Bool} {m : ℕ} {L : Laws I m} {x : Slice F} {n z} (h : HoldsIn L b x.val n z) :
    HoldsIn L b (alloc.vec.Vec.deref ⟨x⟩).val n z := by rw [deref_val]; exact h
/-- A party's terms of the two sums. -/
theorem terms_spec (h : Lately .live ρ y sid keep s H) (seed : Array U8 64#usize) (hN : H.Named X)
    (hp : keep .pad = padOver H.l.party H.l.task.parties H.own.streams .online) (hw : keep .wideMask = wideOf (wideStream X seed)) (hm : MoreIs s keep) :
    keygen.KeyGen.terms (X := X.ext) s seed ⦃ r =>
      bytes (alloc.vec.Vec.val r) = MoulinHelped.pack [(false, 4269), (true, 2629)] (moving H.l.task H.l.party keep) ⦄ := by
  have big := Rust.usize_big
  have mx := h.ch.group.sound.max
  have rv := rows21
  have dn : H.l.task.dealers.Nodup ∧ H.l.task.dealers ⊆ H.l.task.partyList := by
    rw [h.task]; exact ⟨(Finset.sort_nodup ..).sublist (List.take_sublist ..), List.take_subset ..⟩
  have tied := row_p.1 (show HoldsP _ _ _ from h.kept.tied)
  have masks := row_p.1 (show HoldsP _ _ _ from h.kept.masks)
  have mq := row_q.1 (show HoldsQ _ _ _ from h.kept.masksQ)
  unfold keygen.KeyGen.terms keygen.KeyGen.term keygen.KeyGen.term_q
  refine spec_bind (wide_masks_spec seed) fun w ⟨w1, w2, w3⟩ => ?_
  simp only [secret_new, secret_deref, secret_deref_mut, bind_tc_ok, bind_assoc_eq, Std.lift, alloc.vec.Vec.deref_mut, Std.uncurry_apply_pair]
  refine spec_bind h.ch.group.dealers_spec fun D hD => spec_bind (h.ch.group.weight_spec (b := false) fpLaws dn.1 (.inl dn.2)
      (by rw [deref_val]; exact hD) h.ch.member (h.ch.me_eq (by simp))) fun p hp' => spec_bind Fips.len_l_spec fun i hi =>
    spec_bind (vec_to s.tied i (by rw [tied.1]; omega)) fun s1 e1 => spec_bind (fp_to_vec s1) fun v2 e2 =>
    spec_bind (vec_to s.masks key.ROWS (by rw [masks.1]; omega)) fun s2 e3 =>
    spec_bind (secret_extend _ (fun _ => rfl) v2 s2 (by rw [e2, e1, e3]; simp; omega)) fun mv e4 => ?_
  have moved' : Row fpLaws (alloc.vec.Vec.deref mv).val 1301 fun k => (movedValues keep k).1 := by
    rw [deref_val, show mv.val = _ from e4, e2, e1, e3, hi, rv]
    refine ((tied.take (k := 1280) (by omega)).congr fun k hk => ?_).append ((masks.take (k := 21) (by omega)).congr fun k hk => ?_)
    · simp [movedValues, cat, hk, show k < 2816 by omega]
    · simp [movedValues, cat, hk]
  refine spec_bind (less_wide_spec fpLaws (by decide) (by decide) (u := field.Fp.ONE) one_fp.1 hp'.1 moved' (by rwa [deref_val]) (by rwa [deref_val]))
    fun x hx => ?_
  rcases em : s.more with ⟨m1, m2⟩
  rw [MoreIs, em] at hm
  simp only [Std.uncurry_apply_pair, bind_assoc_eq]
  let z : Vals := cat (1301, 1301) (((1, -1) : Twin) • (weightIn H.l.task.dealers.toFinset H.l.party • movedValues keep - keep .wideMask))
    (weightIn H.l.task.dealers.toFinset H.l.party • tagRelations keep)
  have one : fpLaws.val field.Fp.ONE = 1 := one_fp.2
  refine spec_bind (add_weighted_spec fpLaws (f := fun k => (z k).1) (Row.congr hx fun k hk => ?_) hp'.1 ((deref_val m1).symm ▸ row_p.1 hm.1) (by omega)
    fun i _ => ?_) fun x1 e => ?_
  · rw [one, hp'.2, deref_val]; simp [z, cat, hk, half_p, hw, w3]
  · rw [hp'.2]; simp [z, cat, half_p]
  refine spec_bind h.ch.group.olds_spec fun olds ho => spec_bind (move_pad_spec (b := false) side_p h hN ho (z := z) ((row_holds (b := false)).2 e) le_rfl) fun x2 h2 =>
    spec_bind (entry_spec (b := false) side_p (v := alloc.vec.Vec.deref ⟨x2⟩) (n := 4269) (holds_deref h2) (by omega)) fun pt ept => ?_
  refine spec_bind h.ch.group.dealers_spec fun D' hD' => spec_bind (h.ch.group.weight_spec (b := true) fqLaws dn.1 (.inl dn.2)
      (by rw [deref_val]; exact hD') h.ch.member (h.ch.me_eq (by simp))) fun q' hq => ?_
  have oq : FqOk field.Fq.ONE ∧ fqOf field.Fq.ONE = 1 := by unfold field.Fq.ONE; exact ⟨by unfold FqOk; decide, rfl⟩
  refine spec_bind (fq_neg_spec _ oq.1) fun u hu => spec_bind (less_wide_spec fqLaws (by decide) (by decide) hu.1 hq.1
      ((deref_val s.masks_q).symm ▸ mq) (by rwa [deref_val]) (by rwa [deref_val])) fun y' hy =>
    spec_bind (add_weighted_spec fqLaws (f := fun k => (z k).2) (Row.congr hy fun k hk => ?_) hq.1 ((deref_val m2).symm ▸ row_q.1 hm.2) (by omega)
      fun i _ => ?_) fun y1 e => ?_
  · rw [fqLaws_val, hu.2, oq.2, ← fqLaws_val, hq.2, deref_val]; simp [z, cat, hk, half_q, hw, w3, movedValues]
  · rw [hq.2]; simp [z, cat, half_q]
  refine spec_bind h.ch.group.olds_spec fun olds' ho' => spec_bind (move_pad_spec (b := true) side_q h hN ho' (z := z) ((row_holds (b := true)).2 e) (by omega)) fun y2 g2 =>
    spec_bind (entry_spec (b := true) side_q (v := alloc.vec.Vec.deref ⟨y2⟩) (n := 2629) (holds_deref g2) (by omega)) fun qt eqt => ?_
  have l1 := congrArg List.length ept; have l2 := congrArg List.length eqt
  rw [bytes_length, pack_size] at l1 l2
  refine spec_mono (secret_extend _ (fun _ => rfl) pt _ (by rw [deref_val]; simp [Form.size, width] at l1 l2; omega)) fun r e => ?_
  rw [show alloc.vec.Vec.val r = _ from e, deref_val, bytes_append, ept, eqt, moving, hp]
  rw [pack_cons _ [(true, 2629)]]
  refine congrArg₂ (· ++ ·) (pack_same fun i hi => ?_) (pack_same fun i hi => ?_)
  · rw [half_cut, if_pos (by exact hi)]
  · rw [half_skip, half_cut, if_pos (by simpa [span] using hi)]; simp [span, z]
end Refine.Helped.Key
