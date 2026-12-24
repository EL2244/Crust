import Refine.SeedEngineFirm.Proof.Spot.Forms
import Refine.SeedEngineFirm.Proof.Claims
import Refine.SeedEngineFirm.Proof.Crew
import Refine.SeedEngineFirm.Proof.Fit
import Refine.SeedEngineFirm.Proof.Tally.Names
import Refine.SeedEngine.Proof.Plan.Vecs
/-! # The dispute on a key -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Refine.SeedEngine Refine.SeedEngine.Proof Classical
open Common (Bytes)
open Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit members
open seed_engine.firm.spot (Spot Signed)
namespace Spots

theorem width_spec (s : Spot) (h : s.«class» ≠ .Large) : Array.index_usize (Array.make 4#usize [1#usize, 23#usize, 10#usize, 16#usize])
    (IScalar.hcast .Usize (read_discriminant s.«class» : Isize)) ⦃ r => r.val = valueBits (siteIn s) ∧ r.val ≤ 32 ⦄ := by
  have k := (Pads.class_no s.«class»).2
  have : classNo s.«class» < 4 := by revert h; cases s.«class» <;> simp [classNo]
  step as ⟨r, hr⟩
  rw [hr, ← getElem!_pos _ _ _, k, Array.make_val, valueBits, siteIn]
  revert h; cases s.«class» <;> simp [classNo]
theorem bytes_spec' (W : Words64) (s : Spot) (h : Bounded (siteIn s)) : firm.spot.Spot.bytes s ⦃ r => r.val = valueBytes (siteIn s) ∧ r.val < 2 ^ 12 ⦄ := by
  unfold firm.spot.Spot.bytes
  simp only [Std.lift, bind_tc_ok]
  step with width_spec s h.1 as ⟨w, hw, w32⟩
  have c : s.count.val ≤ 512 := h.2.2.1.trans (by split <;> omega)
  refine spec_mono (bytes_spec W s.count w (by omega) w32) fun r hr => ?_
  have := Nat.mul_le_mul c w32
  exact ⟨by rw [hr, hw]; rfl, by omega⟩
theorem value_lt (key x : Bytes) (s : Site) (h : s.kind ≠ .Bits) (h' : s.kind ≠ .Large) (i : ℕ) : padValue key x s.kind i < 2 ^ valueBits s := by
  have good : ∀ short b, (firstGood short b).getD 0 < if short then 1021 else q := fun short b => by
    cases e : firstGood short b with
    | none => cases short <;> simp [q]
    | some y => simpa using List.find?_some e
  revert h h'
  unfold valueBits
  cases s.kind <;> simp only [padValue, classNo, ne_eq, not_true_eq_false, reduceCtorEq, not_false_eq_true, forall_const, false_imp_iff]
  · have := good false; split <;> [exact lt_trans ‹_› (by decide); exact lt_trans (this _) (by decide)]
  · have := good true; split <;> [exact lt_trans ‹_› (by decide); exact lt_trans (this _) (by decide)]
  · simpa using number_lt (Refine.Mldsa.read (padTape key x 0) (2 * i) 2)
theorem get_of_map {α : Type} {f : α → ℕ} {g : ℕ → ℕ} {l : List α} {n : ℕ} (h : l.map f = (List.range n).map g) (i : ℕ) (hi : i < l.length) : f l[i] = g i := by
  have := List.getElem_of_eq h (i := i) (by simpa)
  simpa using this
theorem value_spec (W : Words64) (s : Spot) (setup : Array U8 64#usize) (key : Array U8 32#usize) (h : Bounded (siteIn s)) :
    firm.spot.Spot.value s setup key ⦃ r => bytes r.val = spotValue (bytes setup.val) (bytes key.val) (siteIn s) ⦄ := by
  unfold firm.spot.Spot.value
  have M := Reader.usize_max W
  obtain ⟨b1, b2, b3, -, b5⟩ := id h
  simp only [siteIn] at b1 b2 b3 b5
  replace b3 : s.count.val ≤ 512 := b3.trans (by by_cases c : s.«class» = .Wide <;> simp [c])
  have b6 : s.first.val + (s.count.val - 1) * s.step.val < 2 ^ 26 := b5.trans_le (by by_cases c : s.«class» = .Bits <;> simp [c])
  have within : ∀ i < s.count.val, i * s.step.val ≤ (s.count.val - 1) * s.step.val := fun i hi => Nat.mul_le_mul_right _ (by omega)
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  rw [hi] at hi1
  step as ⟨i2, hi2⟩
  step as ⟨e, he⟩
  simp only [Pads.class_eq, Std.lift, bind_tc_ok]
  refine spec_bind (Pₘ := fun n : Usize => n.val = if s.«class» = .Bits then (e.val + 7) / 8 else e.val) (by split <;> step* <;> simp_all) fun n hn => ?_
  refine spec_bind (padStreams_holds W _ _ _ n b1 (by simp) (by simp) (by split at hn <;> omega)) fun ⟨u, v⟩ k => ?_
  simp only [uncurry'_pair, padRows, to_slice_val, Array.make_val, nats, List.map_cons, List.map_nil, List.zipWith_cons_cons, List.zipWith_nil_left] at k
  set x := padValue (bytes key.val) (padInput (bytes setup.val) s.round.val (bytes s.view.val) s.«class» s.set.val) s.«class» with hx
  refine spec_bind (Pₘ := fun y : _ × _ × alloc.vec.Vec U32 => nats y.2.2.val = (List.range s.count.val).map fun i =>
    if s.«class» = .Bits then ((x ((s.first.val + i * s.step.val) / 8)).testBit ((s.first.val + i * s.step.val) % 8)).toNat
    else x (s.first.val + i * s.step.val)) ?_ fun ⟨u, v, y⟩ hy => ?_
  · by_cases c : s.«class» = .Bits <;> simp only [c, decide_true, decide_false, if_true, if_false, Bool.false_eq_true, uncurry_apply_pair] at k hn ⊢
    · obtain ⟨r, e1, e2⟩ := List.map_eq_singleton_iff.1 k.1
      have : 0 < u.val.length := by simp [e1]
      step as ⟨a, ha⟩
      obtain rfl : a = r := by simp [ha, e1]
      have la : a.val.length = n.val := by simpa using congrArg List.length e2
      refine spec_bind (Pₘ := fun z : alloc.vec.Vec U32 => nats z.val = _) ?_ fun z hz => (spec_ok _).2 hz
      unfold firm.spot.Spot.bits firm.spot.Spot.bits_loop
      refine spec_mono (list_loop _ (fun z : U32 => z.val) _ (fun _ => True) _ _ rfl (fun j it it' o hj e' ho => ?_)
        fun it it' o e' => by simp [firm.spot.Spot.bits_loop.body, e']) fun _ k => k.1
      have := within _ hj
      simp only [firm.spot.Spot.bits_loop.body, e', bind_tc_ok]
      step as ⟨j1, h1⟩
      step as ⟨j2, h2⟩
      step as ⟨j3, h3⟩
      have : j3.val < a.deref.val.length := by rw [deref_val]; omega
      step*
      refine ⟨_, _, rfl, out1_post, ?_⟩
      have g : i5.val = x j3.val := by
        rw [i5_post]; simpa using get_of_map e2 j3.val (by omega)
      rw [i9_post, UScalar.val_and, i8_post, i6_post, Pads.cast_byte, g, i7_post, h3, h2, h1, Nat.toNat_testBit, Nat.shiftRight_eq_div_pow]
      exact Nat.and_one_is_mod _
    · obtain ⟨r, e1, e2⟩ := List.map_eq_singleton_iff.1 k.2
      have : 0 < v.val.length := by simp [e1]
      step as ⟨a, ha⟩
      obtain rfl : a = r := by simp [ha, e1]
      have la : a.val.length = n.val := by simpa using congrArg List.length e2
      refine spec_bind (Pₘ := fun z : alloc.vec.Vec U32 => nats z.val = _) ?_ fun z hz => (spec_ok _).2 hz
      unfold firm.spot.Spot.residues firm.spot.Spot.residues_loop
      refine spec_mono (list_loop _ (fun z : U32 => z.val) _ (fun _ => True) _ _ rfl (fun j it it' o hj e' ho => ?_)
        fun it it' o e' => by simp [firm.spot.Spot.residues_loop.body, e']) fun _ k => k.1
      have := within _ hj
      simp only [firm.spot.Spot.residues_loop.body, e', bind_tc_ok]
      step as ⟨j1, h1⟩
      step as ⟨j2, h2⟩
      have : j2.val < a.deref.val.length := by rw [deref_val]; omega
      step as ⟨j3, h3⟩
      step as ⟨z, hz⟩
      refine ⟨_, _, rfl, hz, ?_⟩
      rw [h3, ← h1, ← h2]; simpa using get_of_map e2 j2.val (by omega)
  simp only [uncurry_apply_pair] at hy ⊢
  step with bytes_spec' W s h as ⟨l, _, _⟩
  step with width_spec s b1 as ⟨w, hw, w32⟩
  have ly : y.val.length = s.count.val := by simpa using congrArg List.length hy
  refine spec_bind (put_values_spec W _ _ w (by simp) (by simp; omega) w32 fun z hz => ?_) fun o ho => spec_bind (clear_vec _ (fun _ => (spec_ok _).2 trivial) _)
    fun _ _ => spec_bind (clear_vec _ (fun y => spec_mono (clear_vec _ (fun _ => (spec_ok _).2 trivial) y) fun _ _ => trivial) _) fun _ _ =>
    spec_bind (clear_vec _ (fun y => spec_mono (clear_vec _ (fun _ => (spec_ok _).2 trivial) y) fun _ _ => trivial) _) fun _ _ => (spec_ok _).2 ?_
  · have : z.val ∈ nats y.val := List.mem_map_of_mem (by simpa using hz)
    rw [hy] at this
    obtain ⟨j, -, e'⟩ := List.mem_map.1 this
    rw [← e', hw]
    split
    · rename_i c; simp only [valueBits, siteIn, c, classNo]; cases Nat.testBit _ _ <;> simp
    · exact value_lt _ _ (siteIn s) ‹_› b1 _
  · rw [ho, deref_val, hy, hw]; rfl
theorem holds_spec' (W : Words64) (s : Spot) (setup : Array U8 64#usize) (h : Bounded (siteIn s)) {r b} (c : Signed) (hr : IsRoster r b) :
    firm.spot.Spot.holds s r setup c ⦃ x => (x = true ↔ Claimed b (bytes setup.val) (siteIn s) (entryIn c)) ⦄ := by
  unfold firm.spot.Spot.holds Claimed
  simp only [entryIn, bytes_length]
  split
  swap; · exact (spec_ok _).2 ⟨nofun, fun k => absurd (mem_members.1 k.1).1 (by scalar_tac)⟩
  have : c.«by».val < 32 := by scalar_tac
  step as ⟨i, hi, _⟩
  step as ⟨i1, hi1, _⟩
  have bit := has_bit hi hi1
  split
  swap; · rename_i k; exact (spec_ok _).2 ⟨nofun, fun k' => absurd (bit.2 (mem_members.1 k'.1).2) k⟩
  step with bytes_spec' W s h as ⟨n, hn, small⟩
  split
  swap; · exact (spec_ok _).2 ⟨nofun, fun k => absurd k.2.1 (by scalar_tac)⟩
  step with digest_spec' W s setup as ⟨d, hd⟩
  refine spec_mono (Claims.holds_spec W hr _ _ d _ _ (by rw [deref_val]; scalar_tac)) fun x hx => ?_
  rw [hx, hd, deref_val, deref_val]
  exact ⟨fun k => ⟨mem_members.2 ⟨this, bit.1 ‹_›⟩, by scalar_tac, k⟩, fun k => k.2.2⟩
theorem request_spec (W : Words64) (s : Spot) (c : Array Signed 2#usize) (h : Brief c.val) :
    firm.spot.Spot.request s c ⦃ r => bytes r.val = requestOf (siteIn s) (c.val.map entryIn)[0]! (c.val.map entryIn)[1]! ⦄ := by
  unfold firm.spot.Spot.request
  obtain ⟨a, b, e⟩ := List.length_eq_two.1 c.property
  simp only [Brief, e, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  step with encode_spec W s as ⟨o, ho⟩
  have l : o.val.length = 147 := by rw [← bytes_length, ho, spot_length]
  step as ⟨x, hx⟩
  obtain rfl : x = a := by simp [hx, e]
  step with put_spec W x o (by omega) as ⟨o1, h1⟩
  have := congrArg List.length h1
  simp only [Entry.bytes, entryIn, bytes_length, List.length_append, le_length] at this
  step as ⟨y, hy⟩
  obtain rfl : y = b := by simp [hy, e]
  exact spec_mono (put_spec W y o1 (by omega)) fun r hr => by simp [hr, h1, ho, requestOf, e]
/-- The greatest quorum is a quorum. -/
theorem agreed_quorum {t ring count H y S} (h : agreed t ring count H y = some S) : Quorum t ring count H y S := by
  unfold agreed at h
  split at h
  · rename_i k; cases h; exact k.choose_spec.1
  · cases h
theorem listed_nodup (U : ℕ) : (listed U).Nodup := List.nodup_range.filter _
theorem Quorum.fitting {t ring count H y S} (h : Quorum t ring count H y S) (F : Fitting t ring count H) : Fitting t ring count S ∧ S ≠ 0 :=
  ⟨{ F with holders := (h.1 ▸ Nat.and_le_right).trans_lt F.holders }, fun c => by simpa [c, members] using h.2.1⟩
theorem key_spec (W : Words64) (t) (H : U32) (points : Slice (alloc.vec.Vec U8)) (ht : Valid t) (hH : H.val < 2 ^ t.n.val)
    (h3 : (members H.val).card ≤ 3 * t.f.val + 1) (hl : points.val.length = (members H.val).card) : firm.spot.Spot.key t H points ⦃ r =>
      r.map (fun x => (x.1.val, bytes x.2.val)) = openedKey t H.val (points.val.map (bytes ·.val)) ∧ ∀ x ∈ r, x.1.val &&& H.val = x.1.val ⦄ := by
  unfold firm.spot.Spot.key openedKey
  set p := points.val.map (bytes ·.val) with hp
  have dec : firm.spot.decoded points ⦃ r => match r with
      | none => ¬ ∀ x ∈ p, x.length = 32
      | some d => (∀ x ∈ p, x.length = 32) ∧ List.Forall₂ (fun a x => IsVec (degreeOf t) (degreeOf t) .K 1 a (.k [kOf x])) d.val p ⦄ := by
    unfold firm.spot.decoded firm.spot.decoded_loop
    have := points.property
    refine span_loop stepsSize _ (fun k (d : alloc.vec.Vec store.Data) => (∀ x ∈ p.take k, x.length = 32) ∧
      List.Forall₂ (fun a x => IsVec (degreeOf t) (degreeOf t) .K 1 a (.k [kOf x])) d.val (p.take k)) _ _ _ _ (by simp) ?_ ?_
    · rintro i it it' d - hi e ⟨h1, h2⟩
      have hi' : i.val < points.val.length := by simpa using hi
      have ld := h2.length_eq
      simp only [firm.spot.decoded_loop.body, e, bind_tc_ok]
      step as ⟨v, hv⟩
      have m : bytes v.val ∈ p := hv ▸ List.mem_map_of_mem (List.getElem_mem hi')
      split
      · exact (spec_ok _).2 (.inr ⟨_, rfl, fun k => by have := k _ m; rw [bytes_length] at this; scalar_tac⟩)
      have l : v.val.length = 32 := by scalar_tac
      step as ⟨v1, hv1⟩
      obtain rfl : v1 = v := by rw [hv, hv1]
      step with decodeK_spec v1.deref (by simp [l]) as ⟨y, hy⟩
      simp only [Std.lift, bind_tc_ok]
      have : d.val.length < Usize.max := by simp [hp] at ld; omega
      step as ⟨z, hz⟩
      have t' : p.take (i.val + 1) = p.take i.val ++ [bytes v1.val] := by rw [List.take_add_one, hp, List.getElem?_map, List.getElem?_eq_getElem hi', hv]; rfl
      rw [deref_val, List.take_of_length_le (by simp [l])] at hy
      exact .inl ⟨_, rfl, by rw [t']; simpa [or_imp, forall_and, l] using h1, by
        rw [t', hz]; exact List.rel_append h2 (.cons ⟨rfl, by simp [alloc.slice.Slice.into_vec], by simp [alloc.slice.Slice.into_vec, elsK, hy]⟩ .nil)⟩
    · rintro it it' d e h
      simp only [firm.spot.decoded_loop.body, e, bind_tc_ok, spec_ok]
      rw [List.take_of_length_le (by simp [hp])] at h
      exact ⟨_, rfl, h⟩
  step with dec as ⟨o, ho⟩
  cases o with
  | none => rw [if_neg ho]; simp
  | some d =>
    obtain ⟨h1, h2⟩ := ho
    rw [if_pos h1]
    simp only [branch_some, bind_tc_ok]
    have F : Fitting t .K 1 H.val := ⟨ht, hH, ⟨by simp [RingOk, PlainRing], by simp [Served]⟩, by simp [cap]⟩
    have lp : p.length = (listed H.val).length := by rw [listed_length, ← hl]; simp [hp]
    have A : ArePoints t .K 1 H.val d.deref.val (keyPoints H.val p) := by
      rw [deref_val]
      refine List.forall₂_iff_get.2 ⟨h2.length_eq.trans lp, fun i k1 k2 => ?_⟩
      have := (List.forall₂_iff_get.1 h2).2 i k1 (lp ▸ k2)
      simp only [List.get_eq_getElem, keyPoints, (listed_nodup _).idxOf_getElem, getElem!_pos p i (lp ▸ k2)] at this ⊢
      exact ⟨this, nofun⟩
    obtain ⟨-, -, kept, agree⟩ := fitCalls_holds W t .K 1#usize H d.deref _ F A
    step with agree h3 as ⟨g, hg⟩
    cases g with
    | none => rw [show agreed t .K 1 H.val (keyPoints H.val p) = none from hg.symm]; simp
    | some S =>
      have Q := agreed_quorum hg.symm
      simp only [branch_some, bind_tc_ok]
      step with kept S Q.1 as ⟨c, hc⟩
      step with (fitCalls_holds W t .K 1#usize S c.deref _ (Quorum.fitting Q F).1 (by rwa [deref_val])).2.1 (.Slot 0#usize) (Quorum.fitting Q F).2
        (by have := ht.2.2.2.2.1; simpa) as ⟨v, hv⟩
      obtain ⟨a, rfl, ea, la⟩ := hv.k nofun
      simp only [store.Data.k, bind_tc_ok]
      have : 0 < a.deref.val.length := by simp [la]
      step as ⟨y, hy⟩
      step with (keyCalls_holds W).1 y as ⟨z, hz⟩
      obtain ⟨w, hw⟩ := List.length_eq_one_iff.1 la
      rw [← hg]
      exact ⟨by simp only [Option.map_some, hz]; rw [show pointAt t (.Slot 0#usize) = slotAt t 0 from rfl] at ea; erw [ea]; simp [Vec.ks, elsK, hy, hw], by simpa using Q.1⟩
theorem signerSet_append (a : List Entry) (e : Entry) : signerSet (a ++ [e]) = signerSet a ||| 2 ^ e.by' := by simp [signerSet]
theorem named_spec (W : Words64) (t) (H : U32) (points : Slice (alloc.vec.Vec U8)) (ht : Valid t) (hH : H.val < 2 ^ t.n.val)
    (h3 : (members H.val).card ≤ 3 * t.f.val + 1) (hl : points.val.length = (members H.val).card) (s) (setup : Array U8 64#usize) (claims : Slice Signed)
    (h : Bounded (siteIn s)) (hc : ∀ c ∈ claims.val, c.«by».val < 32) : firm.spot.Spot.named s (t, setup) claims H points ⦃ r =>
      r.map (·.val) = namedBy t (bytes setup.val) (siteIn s) (claims.val.map entryIn) H.val (points.val.map (bytes ·.val)) ⦄ := by
  unfold firm.spot.Spot.named namedBy
  simp only [uncurry_apply_pair]
  step with key_spec W t H points ht hH h3 hl as ⟨o, h1, h2⟩
  rw [← h1]
  rcases o with _ | ⟨S, key⟩
  · simp
  simp only [branch_some, bind_tc_ok, uncurry_apply_pair]
  step with value_spec W s setup key h as ⟨v, hv⟩
  step as ⟨i, hi⟩
  step as ⟨i1, hi1, _⟩
  refine spec_bind (Pₘ := fun U : U32 => U.val = i1.val ||| signerSet ((claims.val.map entryIn).filter (·.values ≠ bytes v.val))) ?_
    fun U hU => (spec_ok _).2 (by simp only [Option.map_some, hU, hv, and_not (congrArg _ hi) hi1 (h2 _ rfl)])
  unfold firm.spot.refuted firm.spot.refuted_loop
  refine index_loop _ (fun k (U : U32) => U.val = i1.val ||| signerSet (((claims.val.take k).map entryIn).filter (·.values ≠ bytes v.val))) _ _ _ _
    (by simp) (by simp [signerSet]) ?_ ?_
  · intro j it it' U hj e hU
    have hj' : j.val < claims.val.length := by simpa using hj
    simp only [firm.spot.refuted_loop.body, e, bind_tc_ok]
    step as ⟨c, ec⟩
    have c32 := hc c (ec ▸ List.getElem_mem _)
    rw [show alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice U8) c.values () = ok c.values.slice from rfl, bind_tc_ok,
      ne_of_eq _ (slice_eq _ _), bind_tc_ok, List.take_add_one, List.getElem?_eq_getElem hj', ← ec, Option.toList_some, List.map_append, List.filter_append]
    by_cases k : c.values.val = v.val
    · rw [if_neg (by simp; exact k)]
      exact (spec_ok _).2 ⟨_, rfl, by simpa [entryIn, k] using hU⟩
    · rw [if_pos (by simp; exact k)]
      step as ⟨c', ec'⟩
      obtain rfl : c' = c := by rw [ec, ec']
      step as ⟨b, hb, _⟩
      step as ⟨U1, hU1, _⟩
      refine ⟨_, rfl, ?_⟩
      rw [hU1, UScalar.val_or, hU, one_shl c32 hb, List.map_singleton, List.filter_singleton, decide_eq_true (by simpa [entryIn] using k), cond_true,
        signerSet_append, Nat.lor_assoc]; rfl
  · intro it it' U e hU
    simp only [firm.spot.refuted_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by simpa using hU⟩
theorem bounded_of {t b s} (h : spotOf t b = some s) : Bounded s := by
  simp only [spotOf, Option.ite_none_right_eq_some, Option.some.injEq] at h
  exact h.2 ▸ h.1.2.1
theorem point_spec (W : Words64) (k r b) (request : Slice U8) (hk : Seeded k) (hr : IsRoster r b) : firm.spot.point k r request ⦃ x =>
    Matches (fun a y => (bytes a.1.val, bytes a.2.val) = y) x (pointFor k b (bytes request.val)) ⦄ := by
  unfold firm.spot.point firm.spot.tested pointFor
  have n : firm.spot.BYTES.val = 147 := by simp [firm.spot.BYTES]
  dsimp only
  split
  · rw [show spotOf k.terms ((bytes request.val).take 147) = none from if_neg fun c => by simp at c; scalar_tac]; exact (spec_ok _).2 rfl
  step as ⟨x, hx, _⟩
  step with decode_spec' W k.terms x hk.1.valid as ⟨o, ho⟩
  rw [slice_bytes hx, n, List.drop_zero, Nat.sub_zero] at ho
  rcases Take.cases ho with ⟨rfl, e⟩ | ⟨s, _, rfl, e, rfl⟩ <;> simp only [branch_ok, branch_err, passed_on, bind_tc_ok, e]
  · exact (spec_ok _).2 rfl
  rw [show ∀ {α β : Type} (a : α) (f : α → Except Abort β), (orElse .Malformed (some a) >>= f) = f a from fun _ _ => rfl]
  have B := bounded_of e
  step as ⟨y, hy, _⟩
  step with bytes_spec' W s B as ⟨len, hl, _⟩
  step with list_spec W y len (by omega) as ⟨o, ho⟩
  rw [hy, bytes_drop, n, hl] at ho
  rcases Take.cases ho with ⟨rfl, e⟩ | ⟨l, _, rfl, e, rfl⟩ <;> simp only [branch_ok, branch_err, passed_on, bind_tc_ok, e]
  · exact (spec_ok _).2 rfl
  split
  · rw [Option.filter_some, if_neg (by simp; scalar_tac)]; exact (spec_ok _).2 rfl
  obtain ⟨c, d, el⟩ := List.length_eq_two.1 (show l.val.length = 2 by scalar_tac)
  have l2 : l.val.length = 2 := by simp [el]
  rw [Option.filter_some, if_pos (by simp [el]), show ∀ {α β : Type} (a : α) (f : α → Except Abort β), (orElse .Malformed (some a) >>= f) = f a from
    fun _ _ => rfl]
  refine spec_bind (Pₘ := fun _ => True) (by unfold firm.rule.TWO_SIGNATURES; step*) fun _ _ => ?_
  simp only [rule.off, bind_tc_ok, Bool.false_eq_true, if_false, bind_assoc]
  step as ⟨d1, e1⟩
  step with holds_spec' W s k.«name» B d1 hr as ⟨second, h2⟩
  step as ⟨c1, e2⟩
  step as ⟨d2, e3⟩
  obtain ⟨rfl, rfl, rfl⟩ : d1 = d ∧ c1 = c ∧ d2 = d := by simp [e1, e2, e3, el]
  refine spec_bind (Pₘ := fun z : Bool => z = true ↔ c1.«by» ≠ d2.«by» ∧ c1.values ≠ d2.values) (by
    split
    · rename_i c
      step as ⟨u, eu⟩
      step as ⟨w, ew⟩
      obtain ⟨rfl, rfl⟩ : u = c1 ∧ w = d2 := by simp [eu, ew, el]
      rw [vec_ne, spec_ok]; simpa using fun _ => by simpa using c
    · rename_i c; exact (spec_ok _).2 ⟨nofun, fun k => absurd (by simpa using k.1) c⟩) fun differ hd => ?_
  have spec : ((entryIn c1).by' ≠ (entryIn d2).by' ∧ (entryIn c1).values ≠ (entryIn d2).values) ↔ differ = true := by
    rw [hd]; simp only [entryIn, ne_eq, bytes_inj, ← UScalar.eq_equiv]
    exact and_congr_right fun _ => not_congr ⟨alloc.vec.Vec.ext _ _, fun h => by rw [h]⟩
  simp only [el, List.map_cons, List.map_nil, List.getElem!_cons_zero, List.getElem!_cons_succ, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, ← and_assoc, spec, ← h2]
  split
  swap; · rename_i c; rw [if_neg fun k => c (by tauto)]; exact (spec_ok _).2 rfl
  step as ⟨c2, e4⟩
  obtain rfl : c2 = c1 := by simp [e4, el]
  step with holds_spec' W s k.«name» B c2 hr as ⟨first, h1⟩
  simp only [← h1]
  split
  swap; · rename_i c; rw [if_neg fun k => c k.2.1]; exact (spec_ok _).2 rfl
  split
  swap; · rename_i c; rw [if_neg fun k => c k.2.2]; exact (spec_ok _).2 rfl
  rw [if_pos ⟨‹_›, ‹_›, ‹_›⟩]
  simp only [firm.claims.Roster.impl.kid, bind_tc_ok]
  step with ((keyCalls_holds W).2.2 k r.kid hk).1 s.set as ⟨p, hp⟩
  step as ⟨p1, hp1⟩
  refine spec_bind (encodeK_spec p1 _ (by have := usize_big; simp; omega)) fun o ho => ?_
  step with digest_spec' W s k.«name» as ⟨g, hg⟩
  simp only [Matches, pure, Except.pure, hg, ho, hp1, hp, hr.1]
  rfl
end Spots
open Spots

theorem signedLists_holds : SignedLists := fun W => ⟨fun out l ho h => ⟨fun s hs => put_spec W s out (by
  have := List.single_le_sum (by simp) _ (List.mem_map_of_mem (f := fun s : Signed => 1 + s.values.val.length + s.signature.val.length) hs)
  unfold Brief at h; omega), put_all_spec W l out (by omega) h⟩, values_spec, list_spec W⟩
theorem spots_holds : Spots := fun W => ⟨by simp [firm.spot.BYTES], fun _ _ _ => bytes_of, decode_spec' W, fun s setup => ⟨encode_spec W s, digest_spec' W s setup,
  request_spec W s, fun h => ⟨spec_mono (bytes_spec' W s h) fun _ k => k.1, fun key => value_spec W s setup key h, fun _ _ c => holds_spec' W s setup h c⟩⟩⟩
theorem opensKeys_holds : OpensKeys := fun W => ⟨fun t H p ht hH h3 hl => ⟨spec_mono (key_spec W t H p ht hH h3 hl) fun _ k => k.1,
  named_spec W t H p ht hH h3 hl⟩, point_spec W⟩

end Refine.SeedEngineFirm.Proof
