import Refine.AllLive.Proof.Group
import Refine.AllLive.Proof.Piece
import Refine.AllLive.Proof.Ranges
/-! # Signer::load -/
noncomputable section
namespace AllLive.Tie
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar all_live
open Common hiding fixed
open AllLive (Row Record Parcel Share Use Point Signer Committed Session Flagged load commit reveal flag respond
  deal encapsulate H rows)
open Rime (B Key)
open Refine.Mldsa (Poly SignedPoly Red AllUnder AllRed IsMatrix IsPublicOn)
variable {φ : Fns} {O : Oracles} {r : Row}
theorem run_H (x : Point r φ.kem) : run (κ := φ) O (H x) = read O x (O.h (label x) (input x)) := rfl
/-- The share that a parcel hides under the shared key ss. -/
def shareIn (O : Oracles) (ss : Key) (e : Share r) : Share r :=
  e.mix ((O.h "parcel-pad" (bs ss)).cut 0 1408, fun j => (O.h "parcel-pad" (bs ss)).cut (1408 + 32 * j.val) 32)
theorem run_load (rec : Record r) (j : r.Party) (dk : Dig) (p : Parcel r φ.kem) : run (κ := φ) O (load rec j dk p) =
    if (O.h "parcel" (parcelBytes p)).cut 0 32 = rec.digests j then
      if (O.h "parcel-tag" (bs (φ.dec dk p.1) ++ num j ++ headBytes r rec.toHead ++ shareBytes p.2.1)).cut 0 32 = p.2.2 then
        if r.Passes (AllLive.unpack (shareIn O (φ.dec dk p.1) p.2.1).1) then
          some ⟨⟨gidOf φ O rec, pkOf O rec, tOf rec⟩, j, AllLive.unpack (shareIn O (φ.dec dk p.1) p.2.1).1,
            (shareIn O (φ.dec dk p.1) p.2.1).2⟩
        else none else none else none := by
  simp only [load, value_bind, value_ite, value_pure, value_map]
  rfl
theorem shareBytes_parcelOf {b : Bytes} (h : b.length = parcelLen r) :
    shareBytes (parcelOf (κ := φ) r b).2.1 = (b.drop 1568).take (1408 + 32 * r.N) := by
  unfold parcelLen at h
  show bs (part b 1568 1408) ++ each (fun j : r.Party => part b (2976 + 32 * j.val) 32) = _
  rw [bs_part b _ _ (by omega), each_part b 2976 (by omega), List.take_add, List.drop_drop]
theorem parcelBytes_parcelOf {b : Bytes} (h : b.length = parcelLen r) : parcelBytes (parcelOf (κ := φ) r b) = b := by
  rw [parcelBytes, shareBytes_parcelOf h]
  unfold parcelLen at h
  show bs (part b 0 1568) ++ _ ++ bs (part b (2976 + 32 * r.N) 32) = _
  rw [bs_part b _ _ (by omega), bs_part b _ _ (by omega), List.drop_zero, ← List.take_add,
    List.take_of_length_le (l := b.drop _) (by rw [List.length_drop]; omega),
    show 1568 + (1408 + 32 * r.N) = 2976 + 32 * r.N by omega, List.take_append_drop]
theorem xor_comm' {n : ℕ} (a b : B n) : Rime.xor a b = Rime.xor b a := funext fun i => Fin.ext (by simp [Rime.xor, Nat.xor_comm])
theorem part_drop (b : Bytes) (c a n : ℕ) : part (b.drop c) a n = part b (c + a) n := by simp only [part, List.drop_drop]
theorem part_take (b : Bytes) {m a n : ℕ} (h : a + n ≤ m) : part (b.take m) a n = part b a n := by
  funext i
  have := i.isLt
  simp only [part, fix, List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_take, if_pos (show a + i.val < m by omega)]
section Slices
variable {T : Type}
theorem slice_part (s : Slice T) (a b : Usize) (n : ℕ) (hab : b.val = a.val + n) (hb : b.val ≤ s.val.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice T) s ⟨a, b⟩ ⦃ x => x.val = (s.val.drop a.val).take n ⦄ :=
  spec_mono (slice_range s a b (by omega) hb) fun _ h => by rw [h, show b.val - a.val = n by omega]
theorem slice_to (s : Slice T) (b : Usize) (hb : b.val ≤ s.val.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice T) s ⟨b⟩ ⦃ x => x.val = s.val.take b.val ⦄ := by
  step as ⟨x, h, _⟩
  rw [h, List.slice]; simp
theorem slice_from (s : Slice T) (a : Usize) (ha : a.val ≤ s.val.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice T) s ⟨a⟩ ⦃ x => x.val = s.val.drop a.val ⦄ := by
  step as ⟨x, h, _⟩
  exact h
theorem vec_part (s : alloc.vec.Vec T) (a b : Usize) (n : ℕ) (hab : b.val = a.val + n) (hb : b.val ≤ s.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice T) s ⟨a, b⟩ ⦃ x => x.val = (s.val.drop a.val).take n ⦄ :=
  slice_part s.slice a b n hab hb
theorem vec_from (s : alloc.vec.Vec T) (a : Usize) (ha : a.val ≤ s.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice T) s ⟨a⟩ ⦃ x => x.val = s.val.drop a.val ⦄ :=
  slice_from s.slice a ha
end Slices
theorem bs_key (a : Array U8 32#usize) : bs (key a) = bytes a.val := ofFn_fixed _ _ (by simp)
theorem bs_inj {n : ℕ} {a b : B n} : bs a = bs b ↔ a = b := List.ofFn_inj
theorem num_eq {i : U16} {j : r.Party} (h : i.val = j.val + 1) : le16 i.val = num j := by rw [h, num]

variable [X : all_live.Ext] (hX : Computes φ O)
include hX
theorem load_claim : ∀ s (i : U16) (b p : Slice U8), party.Signer.load s i b p ⦃ res =>
    ((∀ r ∈ rows, ∀ rec : Record r, Fits rec.toHead → bytes b.val ≠ recordBytes r rec) → Refuses res .malformed) ∧
    ∀ r ∈ rows, ∀ rec : Record r, Fits rec.toHead → bytes b.val = recordBytes r rec →
      if h : i.val = 0 ∨ r.N < i.val then Refuses res .refused else
      if p.length ≠ parcelLen r then Refuses res .malformed else
      let j : r.Party := ⟨i.val - 1, by omega⟩
      match run (κ := φ) O (load rec j (dig s) (parcelOf (κ := φ) r (bytes p.val))) with
      | none => Refuses res (loadWhy φ O rec j (parcelOf r (bytes p.val)))
      | some a => Gives res fun x => (links φ O r).signer x a ∧ (links φ O r).group x.g rec ⦄ := by
  intro s i b p
  have big := usize_big
  unfold party.Signer.load party.Signer.load_body
  refine spec_bind (read_spec hX b) ?_
  rintro res (⟨r, hr, hn, len, g, rfl, hg⟩ | ⟨rfl, h⟩)
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
    exact (spec_ok _).2 ⟨fun _ => ⟨_, rfl, rfl⟩, fun r hr rec _ k =>
      (h r hr ⟨by rw [k, take_recordBytes], by rw [← bytes_length, k, recordBytes_length]⟩).elim⟩
  have e := recordBytes_recOf hn (by rw [bytes_length, len])
  have hf := fits_recOf r (bytes b.val)
  generalize recOf r (bytes b.val) = rec at hg e hf
  refine spec_mono (P₀ := fun res => if h : i.val = 0 ∨ r.N < i.val then Refuses res .refused else
      if p.length ≠ parcelLen r then Refuses res .malformed else
      match run (κ := φ) O (load rec ⟨i.val - 1, by omega⟩ (dig s) (parcelOf (κ := φ) r (bytes p.val))) with
      | none => Refuses res (loadWhy φ O rec ⟨i.val - 1, by omega⟩ (parcelOf r (bytes p.val)))
      | some a => Gives res fun x => IsSigner φ O x a ∧ IsGroup φ O x.g rec) ?_ fun res k =>
    ⟨fun n => (n r hr _ hf e.symm).elim, fun r' hr' rec' hf' k' => by
      obtain rfl : r = r' := rowName_inj hr hr' (by rw [← hn, k', take_recordBytes])
      obtain rfl : rec = rec' := recordBytes_inj hf hf' (e.trans k')
      exact k⟩
  have hN := hg.row.n
  have := (tame hr).sizes
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  by_cases c0 : i = 0#u16
  · rw [if_pos c0]; exact (spec_ok _).2 (by rw [dif_pos (.inl (by rw [c0]; rfl))]; exact ⟨_, rfl, rfl⟩)
  rw [if_neg c0]
  by_cases c1 : i > g.row.n
  · rw [if_pos c1]; exact (spec_ok _).2 (by rw [dif_pos (.inr (by scalar_tac))]; exact ⟨_, rfl, rfl⟩)
  rw [if_neg c1]
  have c : ¬ (i.val = 0 ∨ r.N < i.val) := by scalar_tac
  simp only [dif_neg c]
  generalize hj : (⟨i.val - 1, _⟩ : r.Party) = j
  have ij : i.val = j.val + 1 := by rw [← hj]; dsimp only; omega
  have := j.isLt
  refine spec_bind (share_len_spec hg.row hr) fun n hn => spec_bind hX.kem_len fun k0 hk0 => ?_
  step as ⟨en, hen⟩
  step as ⟨tot, htot⟩
  have ht : tot.val = parcelLen r := by unfold parcelLen; omega
  by_cases c2 : p.val.length = parcelLen r
  swap
  · rw [if_pos (by simp only [bne_iff_ne, ne_eq]; intro k; exact c2 (by rw [← ht, ← k]; simp))]
    exact (spec_ok _).2 (by rw [if_pos c2]; exact ⟨_, rfl, rfl⟩)
  rw [if_neg (by simp only [bne_iff_ne, ne_eq, not_not]; exact UScalar.eq_of_val_eq (by rw [ht, ← c2]; simp))]
  simp only [if_neg (not_not.2 c2 : ¬ p.length ≠ parcelLen r), run_load]
  have lp : (bytes p.val).length = parcelLen r := by rw [bytes_length, c2]
  have c3 := c2
  unfold parcelLen at c3
  have ld : g.digests.val.length = 32 * r.N := by rw [← bytes_length, hg.digests, each_length]
  step as ⟨i5, hi5⟩
  simp only [lift, bind_tc_ok]
  step as ⟨a0, ha0⟩
  have ha0 : a0.val = 32 * j.val := by rw [ha0]; simp; omega
  step as ⟨a1, ha1⟩
  refine spec_bind (vec_part _ _ _ 32 ha1 (by omega)) fun s0 hs0 => ?_
  have d0 : bytes s0.val = bs (rec.digests j) := by
    rw [hs0, ha0, bytes_take, bytes_drop, ← bs_part _ _ _ (by rw [bytes_length]; omega), hg.digests, ← List.append_nil (each _), part_each]
  refine spec_bind (hX.parcel_digest p (by simp [Slice.length]; omega)) fun dg hdg => ?_
  simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeFullSlice.index, bind_tc_ok]
  rw [ne_of_eq _ (slice_eq s0 dg.to_slice)]
  have t0 : s0.val = dg.to_slice.val ↔ (O.h "parcel" (parcelBytes (parcelOf (κ := φ) r (bytes p.val)))).cut 0 32 = rec.digests j := by
    rw [← bytes_inj, d0, parcelBytes_parcelOf lp, Array.val_to_slice, hdg, first, bs_inj, eq_comm]
  have why : loadWhy φ O rec j (parcelOf r (bytes p.val)) = if (O.h "parcel" (parcelBytes (parcelOf (κ := φ) r (bytes p.val)))).cut 0 32 =
      rec.digests j then .nobody else .coordinator := ite_not ..
  rw [why]
  simp only [bind_tc_ok, t0]
  by_cases c4 : (O.h "parcel" (parcelBytes (parcelOf (κ := φ) r (bytes p.val)))).cut 0 32 = rec.digests j
  swap
  · simp only [c4, decide_false, Bool.not_false, if_true, if_false]
    exact (spec_ok _).2 ⟨_, rfl, rfl⟩
  simp only [c4, decide_true, Bool.not_true, Bool.false_eq_true, if_false, if_true]
  refine spec_bind hX.kem_len fun k1 hk1 => spec_bind (slice_to p k1 (by omega)) fun ct hct => ?_
  refine spec_bind (hX.dec s ct (by simp [Slice.length, hct]; omega)) fun ss hss => ?_
  have ect : fixed 1568 ct.val = (parcelOf (κ := φ) r (bytes p.val)).1 := by
    rw [hct, hk1]; exact fixed_part p.val 0 1568
  rw [ect] at hss
  rw [← hss]
  refine spec_bind head_len_spec fun hd hhd => spec_bind (slice_to b hd (by omega)) fun head hhead => ?_
  refine spec_bind hX.kem_len fun k2 hk2 => spec_bind (slice_part p k2 en (1408 + 32 * r.N) (by omega) (by omega)) fun hid hhid => ?_
  have eh : bytes head.val = headBytes r rec.toHead := by
    rw [hhead, hhd, bytes_take, ← e, recordBytes, List.take_left' (headBytes_length _ _)]
  have es : bytes hid.val = shareBytes (parcelOf (κ := φ) r (bytes p.val)).2.1 := by
    rw [shareBytes_parcelOf lp, hhid, hk2, bytes_take, bytes_drop]
  refine spec_bind (hX.parcel_tag ss i head hid (by simp [Slice.length, hhead]; omega) (by simp [Slice.length, hhid]; omega))
    fun tag htag => spec_bind (slice_from p en (by omega)) fun tl htl => ?_
  refine spec_bind (same_spec _ _ (by simp [htl]; omega)) fun b1 hb1 => ?_
  have et : bytes tl.val = bs (parcelOf (κ := φ) r (bytes p.val)).2.2 := by
    show _ = bs (part _ (2976 + 32 * r.N) 32)
    rw [bs_part _ _ _ (by rw [bytes_length]; omega), htl, bytes_drop, show en.val = 2976 + 32 * r.N by omega,
      List.take_of_length_le (by simp; omega)]
  rw [← bytes_inj, Array.val_to_slice, htag, et, eh, es, num_eq ij, ← bs_key, first, bs_inj] at hb1
  split_ifs with d1 d2 d3 d2
  any_goals first | exact absurd (hb1.1 d1) d2 | exact absurd (hb1.2 d2) d1 | exact (spec_ok _).2 ⟨_, rfl, rfl⟩
  all_goals
    refine spec_bind (share_len_spec hg.row hr) fun n' hn' => spec_bind (hX.parcel_pad ss n' (by omega)) fun pad hpad => ?_
    have lpad : pad.val.length = 1408 + 32 * r.N := by rw [← bytes_length, hpad, first, List.length_ofFn, hn']
    have lpad' : pad.slice.val.length = 1408 + 32 * r.N := lpad
    have hpad' : bytes pad.slice.val = _ := hpad
    simp only [alloc.vec.Vec.deref_mut]
    refine spec_bind hX.kem_len fun k3 hk3 => spec_bind (slice_part p k3 en (1408 + 32 * r.N) (by omega) (by omega)) fun hid' hhid' => ?_
    refine spec_bind (xor_spec _ hid' (by rw [lpad', hhid']; simp; omega)) fun sh ⟨lsh, hsh⟩ => ?_
    have part_sh (a n : ℕ) (h : a + n ≤ 1408 + 32 * r.N) : part (bytes sh.val) a n =
        Rime.xor (part (bytes p.val) (1568 + a) n) ((O.h "parcel-pad" (bs (key ss))).cut a n) := by
      rw [hsh a n (by rw [lpad']; exact h), xor_comm', hhid', hk3, bytes_take, bytes_drop, part_take _ h, part_drop]
      rw [hpad', part_first _ (by omega), bs_key]
    have lsh : sh.val.length = 1408 + 32 * r.N := lsh.trans lpad'
    refine spec_bind (piece_take_spec _ (by simp [lsh])) fun y hy => ?_
    have e1 : part (bytes sh.val) 0 1408 = (shareIn O (key ss) (parcelOf (κ := φ) r (bytes p.val)).2.1).1 := part_sh 0 1408 (by omega)
    simp only [deref_val, vec_mk_val, e1] at hy
    have sz := size_unpack (shareIn O (key ss) (parcelOf (κ := φ) r (bytes p.val)).2.1).1
    refine spec_bind (passes_spec hg.row hr y _ hy (sz.1.trans (by norm_num)) (sz.2.trans (by norm_num))) fun b2 hb2 => ?_
  · rw [if_pos (hb2.2 d3)]
    refine spec_bind piece_len_spec fun pl hpl => spec_bind (vec_from _ pl (by simp [lsh]; omega)) fun ks hks => ?_
    step as ⟨v1, hv1⟩
    step as ⟨keys, hkeys⟩
    refine ⟨_, rfl, ⟨⟨rec, hg, rfl⟩, ij, hy, d3, ?_⟩, hg⟩
    show bytes keys.val = each fun j : r.Party => Rime.xor (part (bytes p.val) (2976 + 32 * j.val) 32) _
    have := each_part (n := r.N) (m := 32) (bytes sh.val) 1408 (by simp [lsh])
    rw [List.take_of_length_le (by simp [lsh])] at this
    rw [hkeys, hv1, hks, hpl, vec_mk_val, bytes_drop, ← this]
    refine congrArg each (funext fun j => ?_)
    have := j.isLt
    rw [part_sh _ _ (by omega), show 1568 + (1408 + 32 * j.val) = 2976 + 32 * j.val by omega]
  · rw [if_neg (mt hb2.1 d3)]
    exact (spec_ok _).2 ⟨_, rfl, rfl⟩
end AllLive.Tie
