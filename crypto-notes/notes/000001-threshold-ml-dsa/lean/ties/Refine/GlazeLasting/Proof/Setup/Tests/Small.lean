import Refine.GlazeLasting.Statement.SetupCalls
import Refine.GlazeLasting.Proof.Use.Arith
import Refine.GlazeLasting.Proof.Use.Streams
import Refine.MoulinCore.Proof.Field.Fp
import Refine.Glaze.Proof.Draw.Stream
import Refine.GlazeLasting.Proof.Use.Code
import Refine.GlazeLasting.Proof.Use.Trees
/-! # The bound, the lanes, the tie and the listed polynomials -/
noncomputable section
namespace Refine.GlazeLasting.Setup.Tested
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical
open Glaze (F Runs text strs)
open GlazeJoined (cut)
open MoulinUnaided.Ring (big Mask)
open Trees (IsProver IsVerifier)

theorem tie_lanes_val : params.TIE_LANES.val = 12 := by simp [params.TIE_LANES]
theorem partner_spec (own k : Usize) (h : k.val < 2 ^ 16) : setup.rows.partner own k ⦃ r => r.val = partner own.val k.val ⦄ := by
  unfold setup.rows.partner partner
  simp only [Std.lift, bind_tc_ok]
  have : (UScalar.cast_fromBool .Usize (decide (k ≥ own))).val = if k.val < own.val then 0 else 1 := by
    split
    · rw [decide_eq_false (by scalar_tac)]; simp
    · rw [decide_eq_true (by scalar_tac)]; simp
  step as ⟨r, hr⟩
  · split at this <;> scalar_tac
  · split at this <;> simp_all
theorem others_eq {a : Ask} {i : ℕ} (hi : i < a.N) : a.others i = (List.range (a.N - 1)).map (partner i) := by
  unfold Ask.others
  rw [List.erase_eq_eraseIdx_of_idxOf (i := i) (by have := List.Nodup.idxOf_getElem (List.nodup_range (n := a.N)) i (by simpa); rwa [List.getElem_range] at this)]
  refine List.ext_getElem (by simp [List.length_eraseIdx, hi]) fun k _ _ => ?_
  rw [List.getElem_eraseIdx, List.getElem_map, List.getElem_range]; unfold partner; split <;> simp [*]
theorem transfers_spec {s a} (hs : ShapeIs s a) : s.transfers ⦃ r => r.val = 341 ⦄ := by
  unfold setup.shape.Shape.transfers; rw [hs.1, late_eq]; have := columns_val; step*
theorem places_spec {s a} (hs : ShapeIs s a) : s.places ⦃ r => r.val = 686 ⦄ := by unfold setup.shape.Shape.places; rw [hs.1]; step*
theorem trees_spec {s a} (hs : ShapeIs s a) : s.trees ⦃ r => r.val = 25792 ⦄ := by
  unfold setup.shape.Shape.trees trees.message_bytes; rw [hs.1, late_eq]; have := columns_val; step*
theorem refused {α : Type} (e) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual α
    (core.convert.FromSame error.Abort) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame]
theorem slice_bytes {s b : Slice U8} {i j w k : ℕ} (h : s.val = b.val.slice i j) (hi : i = w * k) (hj : j = i + w) :
    bytes s.val = ((bytes b.val).drop (w * k)).take w := by
  rw [h, hj, hi]; simp [List.slice, bytes, List.map_take, List.map_drop]
theorem isqrt_spec (x : U64) : core.num.U64.isqrt x ⦃ r => r.val = Nat.sqrt x.val ⦄ := by
  have := Nat.sqrt_le_self x.val; have := MoulinUnaided.Ring.lt64 x
  exact (spec_ok _).2 (Nat.mod_eq_of_lt (by omega))
variable {s : setup.shape.Shape} {a : Ask}
theorem bound_range (h : a.Fits) : 0 ≤ a.bound ∧ a.bound < 2 ^ 62 := by
  obtain ⟨-, -, -, h⟩ := h
  have : Nat.sqrt (a.N * 2 ^ 32) < 2 ^ 19 := Nat.sqrt_lt'.2 (by omega)
  have p : (Moulin.P : ℤ) = 16476570255361 := rfl
  unfold Ask.bound; rw [p]; omega
set_option maxHeartbeats 800000 in
theorem bound_spec (hs : ShapeIs s a) : s.bound ⦃ r => r.val = a.bound ⦄ := by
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
  step as ⟨root, e3⟩; step as ⟨i4, e4⟩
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

theorem limbs_eq (a b c : ℕ) : ((a : ℕ) : ZQ) + ((b + c * 2 ^ 44 + 2 ^ 128 * 0 : ℕ) : ZQ) * ((2 ^ 44 : ℕ) : ZQ) = ((a + 2 ^ 44 * b + 2 ^ 88 * c : ℕ) : ZQ) := by
  rw [← Nat.cast_mul, ← Nat.cast_add]; congr 1; ring
theorem centred_lt (v : ZQ) : |v.valMinAbs| < 2 ^ 190 := by
  have := ZMod.natAbs_valMinAbs_le v
  have q := Q_eq
  rw [Int.abs_eq_natAbs]; omega
variable [I : Arith.Laws]
theorem lanes_spec (x : Slice U64) (hs : ShapeIs s a) (hx : x.length = 36) : setup.rows.lanes s x ⦃ r => outcome (ints ·.val) r = lanes a (nats x.val) ⦄ := by
  unfold setup.rows.lanes lanes
  have b := bound_range hs.2.2.2
  generalize hw : (fun l => (((nats x.val)[3 * l]! + 2 ^ 44 * (nats x.val)[3 * l + 1]! + 2 ^ 88 * (nats x.val)[3 * l + 2]! : ℕ) : ZQ).valMinAbs) = w
  have t := tie_lanes_val
  refine spec_bind (Pₘ := fun y => ints y.1.val = (List.range 12).map (fun l => Int.bmod (w l) (2 ^ 64)) ∧ Mask y.2 (∃ l < 12, a.bound < |w l|)) ?_ ?_
  · unfold setup.rows.lanes_loop
    refine index_loop _ (fun k (y : alloc.vec.Vec I64 × U64) => ints y.1.val = (List.range k).map (fun l => Int.bmod (w l) (2 ^ 64)) ∧ Mask y.2 (∃ l < k, a.bound < |w l|))
      _ _ _ _ (by simp) ⟨rfl, Mask.zero.congr (by simp)⟩ ?_ ?_
    · rintro l it it' ⟨out, off⟩ hl e ⟨h1, h2⟩
      dsimp only at h1 h2
      have : out.val.length = l.val := by simpa [ints] using congrArg List.length h1
      have get (i : Usize) (hi : i.val < x.val.length) : x.val[i.val].val = (nats x.val)[i.val]! := by simp [nats, hi]
      simp only [setup.rows.lanes_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, Std.lift]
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
      · rw [ho, List.range_succ, List.map_append, ← h1, List.map_singleton, ← hy, ← hi16]; simp [ints]
      · rw [hi14, hi13, hy]
        exact ⟨fun q => q.elim (fun ⟨j, h, h'⟩ => ⟨j, by omega, h'⟩) fun h => ⟨_, by omega, h⟩, fun ⟨j, h, h'⟩ =>
          (Nat.lt_succ_iff_lt_or_eq.1 h).imp (fun q => ⟨j, q, h'⟩) fun (q : j = l.val) => q ▸ h'⟩
    · rintro it it' ⟨out, off⟩ e h
      simp only [setup.rows.lanes_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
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

theorem ties_spec [C : Code.Laws] {s y R} (x : Slice (alloc.vec.Vec zq.Zq)) (w : Slice I64) (h : SecondIs a s y) (hx : List.Forall₂ (AreZ ·.val ·) x.val R)
    (hR : ∀ y ∈ R, 23 ≤ y.length) (hw : w.length = 12) : s.ties x w ⦃ r => outcome id r = y.ties R (ints w.val) ⦄ := by
  unfold setup.rows.Second.ties Second.ties
  have e0 := hx.length_eq; have t := tie_lanes_val; have c := h.1; have := c.length; have := h.2.1
  refine spec_bind (Pₘ := fun z => IsZ z (R.map Code.total).sum) ?_ fun z hz => ?_
  · unfold setup.rows.Second.ties_loop0
    refine index_loop _ (fun k z => IsZ z ((R.take k).map Code.total).sum) _ _ _ _ (by simp) isZ_zero ?_ ?_
    · intro j it it' z hj e hz
      have hj : j.val < x.val.length := by simpa using hj
      simp only [setup.rows.Second.ties_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      step as ⟨v, hv⟩
      step with C.total v.deref _ (by rw [deref_val, hv]; exact hx.get hj (by omega)) (hR _ (List.get_mem ..)) as ⟨u, hu⟩
      step with I.add_assign hz hu as ⟨r, hr⟩
      exact ⟨r, rfl, hr.congr (by rw [List.take_add_one, List.getElem?_eq_getElem (by omega), List.map_append, List.sum_append]; simp)⟩
    · intro it it' z e hz
      simp only [setup.rows.Second.ties_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, by simpa [e0] using hz⟩
  refine spec_bind (Pₘ := fun z => IsZ z ((R.map Code.total).sum - ∑ l ∈ Finset.range 12, y.chi[l]! * (ints w.val)[l]!)) ?_ fun z hz => ?_
  · unfold setup.rows.Second.ties_loop1
    refine index_loop _ (fun k z => IsZ z ((R.map Code.total).sum - ∑ l ∈ Finset.range k, y.chi[l]! * (ints w.val)[l]!)) _ _ _ _ (by simp) (by simpa using hz) ?_ ?_
    · intro l it it' z hl e hz
      simp only [setup.rows.Second.ties_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      step as ⟨u, hu⟩; step as ⟨i, hi⟩; step with I.from_i64 _ as ⟨v, hv⟩
      step with I.mul (hu ▸ c.get (i := l.val) (by omega)) hv as ⟨p, hp⟩; step with I.sub_assign hz hp as ⟨r, hr⟩
      refine ⟨r, rfl, hr.congr ?_⟩
      rw [Finset.sum_range_succ, sub_sub, hi, getElem!_pos (ints w.val) _ (by simp only [ints, List.length_map]; scalar_tac)]; simp [ints]
    · intro it it' z e hz
      simp only [setup.rows.Second.ties_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, t ▸ hz⟩
  step with I.any hz as ⟨i, hi⟩
  rw [check_eq, need, sub_eq_zero] at *
  split
  · rw [if_pos (hi.1 (by scalar_tac))]; exact (spec_ok _).2 rfl
  · rw [if_neg fun q => by have := hi.2 q; scalar_tac]; exact (spec_ok _).2 rfl

theorem listed_spec (b : Slice U8) (n count : Usize) (hn : n.val = a.N) (hN : a.N ≤ 32) (hc : count.val ≤ 23) (hb : b.length = a.N * ((132 * count.val + 7) / 8)) :
    setup.rows.listed b n count ⦃ r => Alike (fun x y => List.Forall₂ (AreZ ·.val ·) x.val y ∧ y.length = a.N ∧ ∀ p ∈ y, p.length = count.val) r
      (listed a (bytes b.val) count.val) ⦄ := by
  unfold setup.rows.listed listed
  have := usize_big
  step with I.size count (by omega) as ⟨size, hs⟩
  rw [← hs] at hb ⊢
  generalize hf : (fun i => ((bytes b.val).drop (size.val * i)).take size.val) = f
  refine spec_bind (Pₘ := fun y => match ((List.range a.N).map f).mapM (unpackZ count.val) with
    | some v => y.2 = true ∧ List.Forall₂ (AreZ ·.val ·) y.1.val v ∧ v.length = a.N ∧ ∀ p ∈ v, p.length = count.val | none => y.2 = false) ?_ ?_
  · unfold setup.rows.listed_loop
    refine index_loop _ (fun k (y : alloc.vec.Vec (alloc.vec.Vec zq.Zq) × Bool) => y.1.val.length ≤ k ∧ match ((List.range k).map f).mapM (unpackZ count.val) with
      | some v => y.2 = true ∧ List.Forall₂ (AreZ ·.val ·) y.1.val v ∧ v.length = k ∧ ∀ p ∈ v, p.length = count.val | none => y.2 = false)
      _ _ _ _ (by simp) ⟨by simp, rfl, .nil, rfl, nofun⟩ ?_ ?_
    · rintro j it it' ⟨out, fits⟩ hj e ⟨h0, h⟩
      dsimp only at h0 h
      have := Nat.mul_le_mul_left size.val (show j.val + 1 ≤ a.N by omega)
      have := Nat.mul_le_mul (show size.val ≤ 380 by omega) hN
      have := Nat.mul_comm size.val a.N; have := Nat.mul_add_one size.val j.val
      simp only [setup.rows.listed_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      step as ⟨i, hi⟩; step as ⟨i1, hi1⟩; step as ⟨i2, hi2⟩; rw [hi1] at hi2
      step as ⟨p, hp, _⟩; step with I.unpack p count (by omega) as ⟨o, ho⟩
      rw [slice_bytes hp hi (by omega), show _ = f j.val from congrFun hf _] at ho
      rw [List.range_succ, List.map_append, List.mapM_append, List.map_singleton, List.mapM_cons, List.mapM_nil]
      generalize ((List.range j.val).map f).mapM (unpackZ count.val) = m at *
      generalize hu : unpackZ count.val (f j.val) = u at *
      cases ho with
      | none => exact (spec_ok _).2 ⟨_, rfl, by dsimp only; omega, by cases m <;> rfl⟩
      | some hv =>
        step as ⟨out1, h1⟩
        refine ⟨_, rfl, by simp [h1]; omega, ?_⟩
        cases m with
        | none => exact h
        | some v =>
          refine ⟨h.1, h1 ▸ List.rel_append h.2.1 (.cons hv .nil), by simp [h.2.2.1], fun p hp => ?_⟩
          rcases List.mem_append.1 hp with q | q
          · exact h.2.2.2 p q
          · rw [List.mem_singleton.1 q]; exact (unpackZ_length hu).1
    · rintro it it' ⟨out, fits⟩ e h
      simp only [setup.rows.listed_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, hn ▸ h.2⟩
  rintro ⟨out, fits⟩ h
  simp only [Std.uncurry_apply_pair, check_eq, bind_tc_ok, cut, hf]
  generalize ((List.range a.N).map f).mapM (unpackZ count.val) = m at *
  cases m with
  | none =>
    obtain rfl : fits = false := h
    simp only [Bool.false_eq_true, if_false, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, refused]; exact (spec_ok _).2 rfl
  | some v =>
    obtain rfl : fits = true := h.1
    simp only [if_true, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    exact (spec_ok _).2 h.2

end Refine.GlazeLasting.Setup.Tested
