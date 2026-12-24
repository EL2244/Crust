import Refine.GlazeSamples.Proof.Tie.Ties
import Refine.GlazeLasting.Proof.Setup.Tests
/-! # Bytes and tests of steps 8 and 10 -/
noncomputable section
namespace Refine.GlazeSamples.Tie
namespace Testing
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_samples Classical Finset
open GlazeLasting GlazeLasting.Setup
open GlazeLasting.Setup.Tested (refused slice_bytes isqrt_spec bound_range limbs_eq centred_lt)
open Glaze (F Runs text strs)
open MoulinUnaided.Ring (big Mask)
open Trees (vec_at)
attribute [local irreducible] Glaze.Runs

theorem tie_lanes_val : params.TIE_LANES.val = 12 := by simp [params.TIE_LANES]
theorem partner_spec (own k : Usize) (h : k.val < 2 ^ 16) : setup.tie.partner own k ⦃ r => r.val = partner own.val k.val ⦄ := by
  unfold setup.tie.partner partner
  simp only [Std.lift, bind_tc_ok]
  have : (UScalar.cast_fromBool .Usize (decide (k ≥ own))).val = if k.val < own.val then 0 else 1 := by
    split
    · rw [decide_eq_false (by scalar_tac)]; simp
    · rw [decide_eq_true (by scalar_tac)]; simp
  step as ⟨r, hr⟩
  · split at this <;> scalar_tac
  · split at this <;> simp_all
theorem partner_lt {i k n : ℕ} (hk : k + 1 < n) : partner i k < n := by unfold partner; split <;> omega
variable {s : setup.shape.Shape} {a : Ask}
set_option maxHeartbeats 800000 in
theorem bound_spec (hs : Sized s a) : s.bound ⦃ r => r.val = a.bound ⦄ := by
  unfold setup.shape.Shape.bound Ask.bound
  obtain ⟨h1, -, h2, -, -, -, h3⟩ := hs
  have r1 : Nat.sqrt (a.N * 2 ^ 32) < 2 ^ 19 := Nat.sqrt_lt'.2 (by omega)
  have r2 : Nat.sqrt 8191 = 90 := by decide +kernel
  have c1 : setup.shape.SEVEN_WIDTHS.val = 13254327155855343 := by simp [setup.shape.SEVEN_WIDTHS]
  have c2 : params.TIE_BITS.val = 24 := by simp [params.TIE_BITS]
  have p : (Moulin.P : ℤ) = 16476570255361 := rfl
  have hc (x : U64) : (UScalar.hcast .I128 x).val = x.val := by
    have := MoulinUnaided.Ring.lt64 x; rw [UScalar.hcast_val_eq]; simp only [IScalarTy.numBits, Int.bmod]; split <;> omega
  have hn : (UScalar.hcast .I128 s.parties).val = a.N := by rw [UScalar.hcast_val_eq, h2]; simp only [IScalarTy.numBits, Int.bmod]; split <;> omega
  rw [h1, Refine.Moulin.P_eq, p]
  simp only [Std.lift, bind_tc_ok]
  step as ⟨i1, e1⟩
  have e1 : i1.val = a.N * 2 ^ 32 := by rw [e1, usize_cast_u64, h2, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by simp [U64.size, U64.numBits]; omega)]
  step with isqrt_spec as ⟨i2, e2⟩; rw [e1] at e2
  have := hc i2
  step as ⟨root, e3⟩; step with Tying.keyed_spec as ⟨i4, e4⟩
  have := usize_cast_u64 i4
  step as ⟨i6, e6⟩; step with isqrt_spec as ⟨i7, e7⟩
  rw [show i6.val = 8191 by omega, r2] at e7
  have := hc i7
  step as ⟨len, e8⟩
  have : root.val = Nat.sqrt (a.N * 2 ^ 32) + 1 := by omega
  step as ⟨i9, e9⟩; rw [c1] at e9
  step as ⟨i10, e10⟩
  have := hc 16476570255361#u64
  step as ⟨i13, e13⟩
  have e13 : i13.val = 16476570255362 := by rw [e13, hc]; rfl
  step as ⟨i14, e14⟩; rw [hn, e13] at e14
  step as ⟨i15, e15⟩
  have e10 : i10.val = i9.val / 2 ^ 16 := by rw [e10, Int.shiftRight_eq_div_pow]; rfl
  have e15 : i15.val = i14.val / 2 := by rw [e15, Int.tdiv_eq_ediv_of_nonneg (by omega)]
  step as ⟨i16, e16⟩; step as ⟨i17, e17⟩; step as ⟨i18, e18⟩; step as ⟨i19, e19⟩
  have e19 : i19.val = 14 * 91 * 2 ^ 23 := by
    rw [e19, show i17.val = 1274 by omega, show i18.val = 23 by omega]; simp [I128.size, I128.numBits]; rfl
  step as ⟨r, hr⟩
  omega

variable [I : Arith.Laws]
theorem lanes_spec (x : Slice U64) (hs : Sized s a) (hx : x.length = 36) : setup.tie.lanes s x ⦃ r => outcome (fun v : alloc.vec.Vec I64 => Rust.ints v.val) r = lanes a (nats x.val) ⦄ := by
  unfold setup.tie.lanes lanes
  have b := bound_range hs.2.2.2
  generalize hw : (fun l => (((nats x.val)[3 * l]! + 2 ^ 44 * (nats x.val)[3 * l + 1]! + 2 ^ 88 * (nats x.val)[3 * l + 2]! : ℕ) : ZQ).valMinAbs) = w
  have t := tie_lanes_val
  refine spec_bind (Pₘ := fun y => Rust.ints y.1.val = (List.range 12).map (fun l => Int.bmod (w l) (2 ^ 64)) ∧ Mask y.2 (∃ l < 12, a.bound < |w l|)) ?_ ?_
  · unfold setup.tie.lanes_loop
    refine index_loop _ (fun k (y : alloc.vec.Vec I64 × U64) => Rust.ints y.1.val = (List.range k).map (fun l => Int.bmod (w l) (2 ^ 64)) ∧ Mask y.2 (∃ l < k, a.bound < |w l|))
      _ _ _ _ (by simp) ⟨rfl, Mask.zero.congr (by simp)⟩ ?_ ?_
    · rintro l it it' ⟨out, off⟩ hl e ⟨h1, h2⟩
      dsimp only at h1 h2
      have : out.val.length = l.val := by simpa [Rust.ints] using congrArg List.length h1
      have get (i : Usize) (hi : i.val < x.val.length) : x.val[i.val].val = (nats x.val)[i.val]! := by simp [nats, hi]
      simp only [setup.tie.lanes_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, Std.lift]
      step as ⟨i, hi⟩; step as ⟨i1, hi1⟩; step as ⟨u1, hu1⟩; step as ⟨i4, hi4⟩; step as ⟨i5, hi5⟩; step as ⟨u2, hu2⟩
      have := MoulinUnaided.Ring.lt64 u1; have := MoulinUnaided.Ring.lt64 u2
      have c (y : U64) : (UScalar.cast .U128 y).val = y.val := by simp
      step as ⟨i8, hi8⟩
      have hi8 : i8.val = u2.val * 2 ^ 44 := by rw [hi8, c, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by simp [U128.size, U128.numBits]; omega)]
      have := c u1
      step as ⟨i9, hi9⟩; step with I.from_words _ _ as ⟨hi', hhi⟩; step as ⟨i10, hi10⟩; step as ⟨u0, hu0⟩; step with I.from_u64 _ as ⟨z, hz⟩
      step as ⟨i12, hi12⟩
      have hi12 : i12.val = 2 ^ 44 := by rw [hi12]; simp [U64.size, U64.numBits]
      step with I.from_u64 _ as ⟨z1, hz1⟩; step with I.mul hhi hz1 as ⟨z2, hz2⟩; step with I.add hz hz2 as ⟨z3, hz3⟩; step with I.centred hz3 as ⟨y, hy⟩
      have hy : big y = w l.val := by
        rw [hy, ← hw, hi9, c, hi8, hi12, limbs_eq, hu0, hu1, hu2, get, get, get, hi10, hi1, hi5, hi, hi4]
      have small : |big y| < 2 ^ 190 := by rw [hy, ← hw]; exact centred_lt _
      step with bound_spec hs as ⟨i13, hi13⟩; step with MoulinUnaided.Ring.from_i128_spec as ⟨i14, hi14⟩
      have pos : 0 ≤ big i14 ∧ big i14 < 2 ^ 190 := by rw [hi14, hi13]; exact ⟨b.1, b.2.trans (by norm_num)⟩
      step with MoulinUnaided.Ring.above_spec y i14 small pos as ⟨m, hm⟩; step with MoulinUnaided.Ring.low_i64_spec as ⟨i16, hi16⟩; step as ⟨out1, ho⟩
      refine ⟨_, rfl, ?_, (h2.or hm).congr ?_⟩
      · rw [ho, List.range_succ, List.map_append, ← h1, List.map_singleton, ← hy, ← hi16]; simp [Rust.ints]
      · rw [hi14, hi13, hy]
        exact ⟨fun q => q.elim (fun ⟨j, h, h'⟩ => ⟨j, by omega, h'⟩) fun h => ⟨_, by omega, h⟩, fun ⟨j, h, h'⟩ =>
          (Nat.lt_succ_iff_lt_or_eq.1 h).imp (fun q => ⟨j, q, h'⟩) fun (q : j = l.val) => q ▸ h'⟩
    · rintro it it' ⟨out, off⟩ e h
      simp only [setup.tie.lanes_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, t ▸ h⟩
  rintro ⟨out, off⟩ ⟨h1, h2⟩
  dsimp only at h1 h2
  simp only [Std.uncurry_apply_pair, check_eq, bind_tc_ok, need]
  by_cases q : ∀ y ∈ (List.range 12).map w, |y| ≤ a.bound
  · have q' : ∀ l < 12, |w l| ≤ a.bound := fun l hl => q _ (List.mem_map_of_mem (List.mem_range.2 hl))
    rw [decide_eq_true (h2.eq_zero.2 fun ⟨l, hl, h⟩ => absurd (q' l hl) (by omega)), if_pos q]
    simp only [if_true, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    refine (spec_ok _).2 (congrArg Except.ok (h1.trans (List.map_congr_left fun l hl => ?_)))
    have := abs_le.1 (q' l (List.mem_range.1 hl))
    simp only [Int.bmod]; split <;> omega
  · rw [decide_eq_false fun z => q fun y hy => ?_, if_neg q]
    · simp only [Bool.false_eq_true, if_false, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, refused]; exact (spec_ok _).2 rfl
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hy
      exact not_lt.1 fun h => h2.eq_zero.1 z ⟨l, List.mem_range.1 hl, h⟩

theorem ties_spec {s y R} (x : Slice glaze_lasting.zq.Zq) (w : Slice I64) (h : Tie.SecondIs a s y) (hx : AreZ x.val R)
    (hw : w.length = 12) : s.ties x w ⦃ r => outcome id r = y.ties R (Rust.ints w.val) ⦄ := by
  unfold setup.tie.Second.ties Tie.Second.ties
  have e0 := hx.length; have t := tie_lanes_val; have c := h.1.1; have := c.length; have := h.1.2
  refine spec_bind (Pₘ := fun z => IsZ z R.sum) ?_ fun z hz => ?_
  · unfold setup.tie.Second.ties_loop0
    refine index_loop _ (fun k z => IsZ z (R.take k).sum) _ _ _ _ (by simp) isZ_zero ?_ ?_
    · intro j it it' z hj e hz
      have hj : j.val < x.val.length := by simpa using hj
      simp only [setup.tie.Second.ties_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      step as ⟨v, hv⟩
      step with I.add_assign hz (hv ▸ hx.get (i := j.val) (by omega)) as ⟨r, hr⟩
      exact ⟨r, rfl, hr.congr (by rw [List.take_add_one, List.getElem?_eq_getElem (by omega), List.sum_append, getElem!_pos R _ (by omega)]; simp)⟩
    · intro it it' z e hz
      simp only [setup.tie.Second.ties_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, by simpa [e0] using hz⟩
  refine spec_bind (Pₘ := fun z => IsZ z (R.sum - ∑ l ∈ Finset.range 12, y.chi[l]! * (Rust.ints w.val)[l]!)) ?_ fun z hz => ?_
  · unfold setup.tie.Second.ties_loop1
    refine index_loop _ (fun k z => IsZ z (R.sum - ∑ l ∈ Finset.range k, y.chi[l]! * (Rust.ints w.val)[l]!)) _ _ _ _ (by simp) (by simpa using hz) ?_ ?_
    · intro l it it' z hl e hz
      simp only [setup.tie.Second.ties_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      step as ⟨u, hu⟩; step as ⟨i, hi⟩; step with I.from_i64 _ as ⟨v, hv⟩
      step with I.mul (hu ▸ c.get (i := l.val) (by omega)) hv as ⟨p, hp⟩; step with I.sub_assign hz hp as ⟨r, hr⟩
      refine ⟨r, rfl, hr.congr ?_⟩
      rw [Finset.sum_range_succ, sub_sub, hi, getElem!_pos (Rust.ints w.val) _ (by simp only [Rust.ints, List.length_map]; scalar_tac)]; simp [Rust.ints]
    · intro it it' z e hz
      simp only [setup.tie.Second.ties_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, t ▸ hz⟩
  step with I.any hz as ⟨i, hi⟩
  rw [check_eq, need, sub_eq_zero] at *
  split
  · rw [if_pos (hi.1 (by scalar_tac))]; exact (spec_ok _).2 rfl
  · rw [if_neg fun q => by have := hi.2 q; scalar_tac]; exact (spec_ok _).2 rfl

omit I in
@[local step] theorem tagged_val : setup.shape.TAGGED ⦃ r => r.val = 96 ⦄ := by unfold setup.shape.TAGGED; have := tag_val; step*
local instance : Inhabited (zeroize.Zeroizing (alloc.vec.Vec U8)) := ⟨⟨default⟩⟩
omit I in
theorem text_at {k K} (h : Texts k K) (i : ℕ) (hi : i < K.length) : bytes k.val[i]!.val.deref.val = K[i]! ∧ k.val[i]!.val.deref.length < 2 ^ 32 := by
  obtain ⟨rfl, b⟩ := h
  have hi' : i < k.val.length := by simpa using hi
  have e : (k.val.map fun x => text x.val)[i]! = bytes k.val[i]!.val.deref.val := by
    rw [getElem!_pos _ i hi, getElem!_pos k.val i hi', List.getElem_map, deref_val]; rfl
  refine ⟨e.symm, ?_⟩
  have := b _ (List.getElem_mem hi)
  rw [← getElem!_pos _ i hi, e, bytes_length] at this; exact this
variable [X : glaze_lasting_samples.Ext] [S : Streams.Laws] [W : Wide.Laws] [B : Packed.Laws] {p : glaze_lasting.pairs.Pairs} {π : Pairs}
omit S B in
theorem read_spec (b : Slice U8) (h : 88 ≤ b.length) : setup.tie.Opened.read b ⦃ r =>
    Option.Rel (fun (o : setup.tie.Opened) y => Bigs o.own.val y.1 ∧ AreZ o.columns.val y.2) r (opened (bytes b.val)) ⦄ := by
  have c1 : params.OWN_LANES.val = 4 := by simp [params.OWN_LANES]
  have c2 : wide.BYTES.val = 22 := by simp [wide.BYTES]
  have c3 : params.TOSSED.val = 2 := by simp [params.TOSSED]
  have := usize_big
  unfold setup.tie.Opened.read opened
  step as ⟨i, hi⟩
  have hi : i.val = 88 := by rw [hi, c1, c2]
  step as ⟨x, y, _, _, hx, hy⟩
  step with W.unpack x params.OWN_LANES (by omega) as ⟨o, ho⟩
  rw [c1, show bytes x.val = (bytes b.val).take 88 by rw [hx, hi, bytes_take]] at ho
  generalize unpackWide 4 _ = u at ho ⊢
  cases ho with
  | none => simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch, core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual]
  | some ho =>
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok]
    step with I.unpack y params.TOSSED (by omega) as ⟨o', ho'⟩
    rw [c3, show bytes y.val = (bytes b.val).drop 88 by rw [hy, hi, bytes_drop]] at ho'
    generalize unpackZ 2 _ = v at ho' ⊢
    cases ho' with
    | none => simp [core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual]
    | some ho' => simp only [bind_tc_ok, spec_ok]; exact Option.Rel.some (And.intro ho ho')
omit S B in
theorem write_spec {u v} (o : setup.tie.Opened) (hu : Bigs o.own.val u) (bu : ∀ y ∈ u, 0 ≤ y ∧ y < Q2) (lu : u.length = 4) (hv : AreZ o.columns.val v) (lv : v.length = 2) :
    o.write ⦃ r => text r = packWide u ++ packZ v ⦄ := by
  have := usize_big
  have q : (Q2 : ℤ) < 2 ^ 176 := by rw [Q2, Q_eq]; norm_num [Moulin.P]
  have l1 : o.own.val.length = 4 := by rw [← lu, ← hu, List.length_map]
  have l2 := hv.length
  unfold setup.tie.Opened.write
  simp only [ct.open_slice, bind_tc_ok]
  refine spec_bind (W.pack o.own.deref _ (by rw [deref_val]; exact hu) (fun y hy => ⟨(bu y hy).1, (bu y hy).2.trans q⟩) (by simp; omega)) fun r hr => ?_
  have lr : r.val.length = 88 := by
    have := congrArg List.length hr
    obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, u = [a, b, c, d] := by match u, lu with | [a, b, c, d], _ => exact ⟨_, _, _, _, rfl⟩
    simpa [packWide, le] using this
  exact spec_mono (I.pack o.columns.deref r (by rw [deref_val]; exact hv) (by simp; omega)) fun z hz => by rw [text, hz, hr]; simp
omit I W in
theorem hashes_spec {K} (step dg) (listed : Slice U8) (k) (fit : a.Fits) (hp : Seats p π a) (ll : listed.length < 2 ^ 32) (hk : Texts k K) (lK : K.length = a.N - 1) :
    setup.tie.hashes p step dg listed k ⦃ r => text r = Tie.hashes a π step.val (bytes dg.val) (bytes listed.val) K ⦄ := by
  unfold setup.tie.hashes setup.tie.hashes_loop Tie.hashes
  obtain ⟨-, -, n4, n32⟩ := fit
  have := usize_big
  have lk : k.val.length = a.N - 1 := by rw [← lK, ← hk.1, List.length_map]
  have ls : π.set.length = a.N := by rw [hp.2, List.length_range]
  have ep : p.place.val = π.place := by rw [hp.1.1]
  step as ⟨w, hw⟩
  step as ⟨i, _⟩
  refine index_loop _ (fun j (r : alloc.vec.Vec U8) => r.val.length = 96 * j ∧ text r = (List.range j).flatMap fun k =>
    π.hand (partner π.place k) step.val (bytes dg.val) (Packed.sums (bytes dg.val) π.place (partner π.place k) (bytes listed.val) K[k]!)) _ _ _ _ (by simp)
    ⟨by simp, by simp [text]⟩ ?_ ?_
  · rintro j it it' r hj e ⟨r1, r2⟩
    have hj : j.val < a.N - 1 := by simpa [lk] using hj
    simp only [setup.tie.hashes_loop.body, e, bind_tc_ok, uncurry_apply_pair, Std.lift, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, vec_at k j (by omega)]
    step with partner_spec as ⟨h, hh⟩
    have := partner_lt (i := p.place.val) (show j.val + 1 < a.N by omega)
    obtain ⟨t1, t2⟩ := text_at hk j.val (by omega)
    refine spec_bind (B.hash dg.to_slice listed _ p.place h (by simp) ll t2) fun x hx => ?_
    refine spec_bind (S.hand h step _ _ r hp.1 (by omega) (by simp) (by simp) (by simp; omega)) fun o ho => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · have := congrArg List.length ho
      simp only [text, bytes_length, List.length_append, Pairs.hand, Pairs.tag, Trees.read_length, to_slice_val, Array.length_eq] at this
      have : (64#usize).val = 64 := rfl
      omega
    · rw [ho, r2, List.range_succ, List.flatMap_append, List.flatMap_singleton, to_slice_val, to_slice_val, hx, to_slice_val, t1, hh, ep]
  · rintro it it' r e ⟨r1, r2⟩
    simp only [setup.tie.hashes_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [lk] using r2⟩
omit I W B in
theorem tagged_spec (step dg) (handed : Slice U8) (fit : a.Fits) (hp : Seats p π a) (h1 : handed.length = 96 * (a.N - 1)) :
    setup.tie.tagged p step dg handed ⦃ r => outcome id r = Tie.tagged a π step.val (bytes dg.val) (bytes handed.val) ⦄ := by
  unfold setup.tie.tagged Tie.tagged
  obtain ⟨-, -, n4, n32⟩ := fit
  have := usize_big
  have ls : π.set.length = a.N := by rw [hp.2, List.length_range]
  have pl : p.place.val = π.place := by rw [hp.1.1]
  step with S.len hp.1 as ⟨n, hn⟩
  step as ⟨m, hm⟩
  refine spec_bind (Pₘ := fun y => y = true ↔ ∀ i < a.N - 1, (π.handed (partner π.place i) step.val (bytes dg.val) (((bytes handed.val).drop (96 * i)).take 96)).isSome) ?_ fun y hy => ?_
  · unfold setup.tie.tagged_loop
    refine index_loop _ (fun n (y : Bool) => y = true ↔ ∀ i < n, (π.handed (partner π.place i) step.val (bytes dg.val) (((bytes handed.val).drop (96 * i)).take 96)).isSome)
      _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro i it it' y hi e hy
      simp only [setup.tie.tagged_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, Std.lift]
      step as ⟨w, hw⟩; step as ⟨i1, hi1⟩; step as ⟨i2, hi2⟩; step as ⟨w', hw'⟩; step as ⟨i4, hi4⟩; rw [hw] at hi1; rw [hw', hi2] at hi4
      step as ⟨b, hb, hb'⟩; step with partner_spec as ⟨j, hj⟩
      have := partner_lt (i := p.place.val) (show i.val + 1 < a.N by omega)
      step with S.handed j step dg.to_slice b hp.1 (by omega) (by simp) (by omega) as ⟨o, ho⟩
      rw [slice_bytes hb hi1 (by omega), hj, pl, to_slice_val] at ho
      refine ⟨_, rfl, ?_⟩
      rw [Bool.and_eq_true, hy, Nat.forall_lt_succ_right, ← ho]; cases o <;> simp [core.option.Option.is_some]
    · intro it it' y e hy
      simp only [setup.tie.tagged_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, (show m.val = a.N - 1 by omega) ▸ hy⟩
  rw [check_eq, need]
  cases y
  · rw [if_neg (c := ∀ k < a.N - 1, _) fun q => by simpa using hy.2 q]; exact (spec_ok _).2 rfl
  · rw [if_pos (c := ∀ k < a.N - 1, _) (hy.1 rfl)]; exact (spec_ok _).2 rfl
omit I W in
theorem test_spec {K n} (dg) (handed listed : Slice U8) (k) (fit : a.Fits) (hp : Seats p π a) (h1 : handed.length = 96 * (a.N - 1)) (h2 : listed.length = n * a.N)
    (hn : n < 2 ^ 16) (hk : Texts k K) (lK : K.length = a.N - 1) :
    setup.tie.test p dg handed listed k ⦃ r => outcome id r = Tie.test a π n (bytes dg.val) (bytes handed.val) (bytes listed.val) K ⦄ := by
  unfold setup.tie.test Tie.test
  obtain ⟨-, -, n4, n32⟩ := fit
  have := usize_big
  have lk : k.val.length = a.N - 1 := by rw [← lK, ← hk.1, List.length_map]
  have ls : π.set.length = a.N := by rw [hp.2, List.length_range]
  have pl : p.place.val = π.place := by rw [hp.1.1]
  step with S.len hp.1 as ⟨c, hc⟩
  step as ⟨size, hs⟩
  have hs : size.val = n := by rw [hs, hc, ls]; simp only [Slice.len_val, h2]; exact Nat.mul_div_cancel _ (by omega)
  generalize hq : (fun i => Packed.sums (bytes dg.val) (partner π.place i) π.place (((bytes listed.val).drop (n * partner π.place i)).take n) K[i]! =
    ((bytes handed.val).drop (96 * i)).take 64) = q
  refine spec_bind (Pₘ := fun y => y.val = 0 ↔ ∀ i < a.N - 1, q i) ?_ fun off hoff => ?_
  · unfold setup.tie.test_loop
    refine index_loop _ (fun n (y : U64) => y.val = 0 ↔ ∀ i < n, q i) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro i it it' y hi e hy
      have hi : i.val < a.N - 1 := by simpa [lk] using hi
      simp only [setup.tie.test_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, Std.lift, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, vec_at k i (by omega)]
      step with partner_spec as ⟨j, hj⟩
      have := partner_lt (i := p.place.val) (show i.val + 1 < a.N by omega)
      have b1 : n * (j.val + 1) ≤ n * a.N := Nat.mul_le_mul_left _ (by omega)
      have b2 : n * a.N ≤ 2 ^ 16 * 32 := Nat.mul_le_mul hn.le n32
      have b3 := Nat.mul_add_one n j.val
      step as ⟨u, hu⟩; step as ⟨j1, hj1⟩; step as ⟨u', hu'⟩; rw [hs] at hu; rw [hs, hj1] at hu'
      step as ⟨l, hl, hl'⟩
      obtain ⟨t1, t2⟩ := text_at hk i.val (by omega)
      refine spec_bind (B.hash dg.to_slice l _ j p.place (by simp) (by omega) t2) fun x hx => ?_
      step as ⟨w, hw⟩; step as ⟨i4, hi4⟩; step as ⟨w', hw'⟩; step as ⟨i6, hi6⟩; step as ⟨i7, hi7⟩; rw [hw] at hi4; rw [hw'] at hi6
      step as ⟨b, hb, hb'⟩
      refine spec_bind (B.differ x b) fun d hd => (spec_ok _).2 ⟨_, rfl, ?_⟩
      have eb : bytes b.val = ((bytes handed.val).drop (96 * i.val)).take 64 := by
        rw [hb, hi7, hi6, hi4]; simp [List.slice, bytes, List.map_take, List.map_drop]
      rw [hx, eb, slice_bytes hl hu (by omega), t1, to_slice_val, hj, pl] at hd
      rw [Nat.forall_lt_succ_right, ← hy, show q i.val = _ from (congrFun hq _).symm, ← hd, UScalar.val_or]; exact Nat.or_eq_zero_iff
    · intro it it' y e hy
      simp only [setup.tie.test_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, by simpa [lk] using hy⟩
  subst hq
  rw [check_eq, need]
  split
  · rw [if_pos (hoff.1 (by scalar_tac))]; exact (spec_ok _).2 rfl
  · rw [if_neg fun q => by have := hoff.2 q; scalar_tac]; exact (spec_ok _).2 rfl
end Testing
theorem Tests.claim : Tests.Claim := fun _ _ _ _ _ =>
  ⟨Testing.read_spec, Testing.write_spec, Testing.lanes_spec, Testing.ties_spec, Testing.hashes_spec, Testing.tagged_spec, Testing.test_spec⟩
end Refine.GlazeSamples.Tie
