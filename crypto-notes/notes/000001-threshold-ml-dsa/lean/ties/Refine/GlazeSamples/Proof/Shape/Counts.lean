import Refine.GlazeSamples.Statement.Shape
import Refine.GlazeSamples.Proof.Params
import Refine.GlazeLasting.Proof.Setup.HandOver
import Refine.GlazeLasting.Proof.Setup.Tests.Small
/-! # Roles and lengths of a set-up -/
noncomputable section
namespace Refine.GlazeSamples.Shape.Own
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_samples Classical
open GlazeLasting.Setup (Ask Grows handedFor big32 eq_iff_val grows_spec handedFor_le offset_le erase_succ values_len answer_spec groups_le)
open GlazeLasting.Setup.Prg (before)
open GlazeLasting.Setup.Tested (isqrt_spec)
open MoulinUnaided.Prog.Pl (slots_val)
variable {s : setup.shape.Shape} {a : Ask}

@[step] theorem keyed_spec : params.Form.SAMPLES.keyed ⦃ r => r.val = 8192 ⦄ := Params.Own.formed.2.2.2.2.2.1
@[step] theorem dealt_spec : params.Form.SAMPLES.dealt ⦃ r => r.val = 143360 ⦄ := Params.Own.formed.2.2.2.2.2.2.1
@[step] theorem long_spec : params.Form.SAMPLES.long ⦃ r => r.val = 9984 ⦄ := Params.Own.formed.2.2.1
@[step] theorem digit_spec : params.Form.SAMPLES.digit ⦃ r => r.val = 11 ⦄ := Params.Own.formed.2.2.2.2.1
theorem base_val : params.BASE.val = 216 := by simp [params.BASE]
theorem wide_val : setup.shape.WIDE.val = 5 := by simp [setup.shape.WIDE]
theorem deal_val : setup.shape.DEAL.val = 11 := by simp [setup.shape.DEAL]
theorem tie_lanes_val : params.TIE_LANES.val = 12 := by simp [params.TIE_LANES]
theorem columns_val : params.COLUMNS.val = 20 := by simp [params.COLUMNS]
theorem squared_val : setup.shape.SQUARED.val = 4 := by simp [setup.shape.SQUARED]
theorem four_wide : params.OWN_LANES * wide.BYTES ⦃ r => r.val = 88 ⦄ := by unfold params.OWN_LANES wide.BYTES; step; simp_all
@[step] theorem shape_grows (x y : Usize) : s.grows x y ⦃ b => b = true ↔ Grows x.val y.val ⦄ := grows_spec x y
@[step] theorem per_pair_spec : setup.shape.PER_PAIR ⦃ r => r.val = 54 ⦄ := by unfold setup.shape.PER_PAIR; have := base_val; step*
@[step] theorem handed_for_spec (h j : Usize) : s.handed_for h j ⦃ r => r.val = handedFor h.val j.val ⦄ := by
  unfold setup.shape.Shape.handed_for handedFor
  have := base_val; have := wide_val; have := big32
  step as ⟨b, hb⟩
  cases b <;> simp only [Bool.false_eq_true, false_iff, true_iff, if_true, if_false] at hb ⊢ <;> simp only [hb, if_true, if_false] <;> step*
@[step] theorem column_220 (r c : Usize) (hc : c.val = 220) : glaze_lasting.setup.transfers.column_bytes r c ⦃ x => x.val = if r.val = 1 then 75 else 48 ⦄ := by
  unfold glaze_lasting.setup.transfers.column_bytes glaze_lasting.setup.transfers.SPENT
  have := GlazeLasting.Setup.base_val; have : glaze_lasting.setup.transfers.SUMS.val = 20 := by simp [glaze_lasting.setup.transfers.SUMS]
  by_cases c : r = 1#usize
  · rw [if_pos c, if_pos (by scalar_tac)]; step*
  · rw [if_neg c, if_neg (by scalar_tac)]; step*
@[step] theorem turn_220 (t : Usize) (g : Bool) (c : Usize) (hc : c.val = 220) :
    glaze_lasting.setup.transfers.bytes t g c ⦃ r => r.val = if g = true ↔ t.val % 2 = 1 then [1188, 17280 + 1950, 32, 560, 17280 + 1248, 32, 560].getD t.val 0 else 0 ⦄ := by
  unfold glaze_lasting.setup.transfers.bytes
  have := GlazeLasting.Setup.base_val; have : glaze_lasting.setup.transfers.SEED.val = 32 := by simp [glaze_lasting.setup.transfers.SEED]
  have := big32
  have : glaze_lasting.setup.transfers.DEPTH.val = 8 := by simp [glaze_lasting.setup.transfers.DEPTH]
  step as ⟨i, hi⟩
  have e : (g != decide (i = 1#usize)) = true ↔ ¬ (g = true ↔ t.val % 2 = 1) := by
    have : i = 1#usize ↔ t.val % 2 = 1 := by rw [eq_iff_val, hi]; rfl
    cases g <;> simp [this]
  by_cases c : g = true ↔ t.val % 2 = 1
  swap
  · rw [if_pos (e.2 c), if_neg c]; simp
  rw [if_neg (mt e.1 (not_not.2 c)), if_pos c]
  split <;> rename_i e
  · rw [e]; exact spec_mono (values_len _ (by omega)) fun r hr => by rw [hr, GlazeLasting.Setup.base_val]; rfl
  iterate 2
    rw [e]
    step as ⟨i1, h1⟩; step as ⟨i2, h2⟩; rw [this] at h1
    step as ⟨i3, h3⟩; step as ⟨i4, h4⟩; step as ⟨i5, h5⟩; step as ⟨i6, h6⟩; step as ⟨i7, h7⟩; step with column_220 _ _ hc as ⟨i8, h8⟩
    rw [h7, h6] at h8; norm_num at h8; rw [h4] at h5; rw [h1, h2] at h3
    have : i5.val * i8.val ≤ 26 * 90 := Nat.mul_le_mul (by omega) (by omega)
    step as ⟨i9, h9⟩; step as ⟨r, hr⟩
    rw [hr, h9, h3, h5, h8]; rfl
  · rw [e]; simpa
  · rw [e]; simpa
  · rw [e]; exact answer_spec
  · rw [e]; exact answer_spec
  · rw [List.getD_eq_default _ _ (by simp only [imp_false] at *; simp; omega)]; simp
theorem source_spec (i : Usize) (h : i.val < 2 ^ 20) : s.source i ⦃ r => r.val = GlazeLasting.Setup.source i.val ⦄ := by
  unfold setup.shape.Shape.source GlazeLasting.Setup.source
  have := squared_val; have := slots_val; have := big32
  have m : setup.shape.SQUARED.val * moulin_mpc.layout.SLOTS.val = 65536 := by rw [squared_val, slots_val]
  step as ⟨x, hx⟩; step as ⟨y, hy⟩
  omega
theorem proves_spec (r x y : Usize) : s.proves r x y ⦃ b => b = true ↔ r.val = GlazeLasting.Setup.proves (Grows x.val y.val) ⦄ := by
  unfold setup.shape.Shape.proves
  step as ⟨g, hg⟩
  rw [← propext hg]
  have := MoulinUnaided.Wire.fromBool .Usize g
  simp only [lift, bind_tc_ok]
  generalize UScalar.cast_fromBool .Usize g = i at *
  unfold setup.shape.PROVES GlazeLasting.Setup.proves
  refine spec_bind (Pₘ := fun z : Usize => z.val = if g = true then 18 else 15) ?_ fun z hz => (spec_ok _).2 ?_
  · clear hg; step as ⟨z, hz⟩ <;> cases g <;> simp at this <;> simp [*]
  · rw [decide_eq_true_eq, eq_iff_val, hz]; cases g <;> simp
theorem common_spec (r : Usize) : s.common r ⦃ b => b = true ↔ r.val < 11 ∨ r.val = 12 ∨ 19 ≤ r.val ⦄ := by
  unfold setup.shape.Shape.common setup.shape.DEAL setup.shape.LISTS setup.shape.TOSS
  split_ifs <;> simp <;> scalar_tac
theorem turn_le (r g) : turn r g ≤ 19230 := by
  unfold turn; split_ifs <;> try omega
  generalize r - 11 = t
  rcases t with _ | _ | _ | _ | _ | _ | _ | t <;> simp
theorem linked_le (r x y) : linked r x y ≤ 800000 := by
  have := turn_le r (Grows x y); unfold linked keys; dsimp only; split_ifs <;> omega
variable (hs : ShapeIs s a)
include hs
@[step] theorem handed_spec (h : Usize) : s.handed h ⦃ r => r.val = a.handed h.val ⦄ := by
  obtain ⟨-, -, hN, -, -, -, h32⟩ := hs
  unfold setup.shape.Shape.handed setup.shape.Shape.handed_loop
  refine index_loop _ (fun i c => c.val = (((List.range i).erase h.val).map (handedFor h.val)).sum) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' c hi e hc
    have := offset_le h.val i.val; have := handedFor_le h.val i.val; have := big32
    rw [erase_succ]
    simp only [setup.shape.Shape.handed_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    split
    · next n =>
      have : i.val ≠ h.val := by simpa [eq_iff_val] using n
      step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      exact ⟨y, rfl, by simp [this, hy, hc, hx]⟩
    · next n =>
      have : i.val = h.val := by simpa [eq_iff_val] using n
      exact (spec_ok _).2 ⟨c, rfl, by simp [this, hc]⟩
  · intro it it' c e hc
    simp only [setup.shape.Shape.handed_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨c, rfl, by rw [hc, hN]; rfl⟩
@[step] theorem near_spec (d j : Usize) (hj : j.val < 2 ^ 16) : s.near d j ⦃ b => b = true ↔ a.Near d.val j.val ⦄ := by
  obtain ⟨-, hT, hN, -, -, h4, h32⟩ := hs
  unfold setup.shape.Shape.near Ask.Near
  have := big32; have := Nat.mod_lt d.val (show 0 < a.N by omega)
  step as ⟨i, hi⟩; step as ⟨i1, hi1⟩; step as ⟨i2, hi2⟩; step as ⟨i3, hi3⟩
  rw [decide_eq_true_eq, UScalar.lt_equiv, hi3, hi2, hi, hi1, hN, hT]
@[step] theorem sums_spec : s.sums ⦃ r => r.val = a.sums ⦄ := by
  obtain ⟨hf, hT, hN, -⟩ := hs
  unfold setup.shape.Shape.sums Ask.sums
  rw [hf]
  split <;> rename_i c
  · rw [if_pos (by scalar_tac)]; exact dealt_spec
  · rw [if_neg (by scalar_tac)]; simp
@[step] theorem dealt_by_spec (d : Usize) (hd : d.val < 2 ^ 16) : s.dealt_by d ⦃ r => nats r.val = a.dealtBy d.val ⦄ := by
  have ⟨hf, hT, hN, _, _, h4, h32⟩ := hs
  unfold setup.shape.Shape.dealt_by setup.shape.Shape.dealt_by_loop
  have := big32
  rw [hf]
  step as ⟨i, hi⟩; step as ⟨i1, hi1⟩
  have : i1.val * s.threshold.val ≤ 143360 * 32 := Nat.mul_le_mul (by rw [hi1, hi]; exact Nat.div_le_self ..) (by omega)
  step as ⟨i2, hi2⟩; step as ⟨i3, hi3⟩; step as ⟨i4, hi4⟩
  refine index_loop _ (fun i v => nats v.val = (List.range i).filter (a.Near · d.val)) _ _ _ _ (by simp) (by simp [nats]) ?_ ?_
  · intro x it it' v hx e hv
    have len : v.val.length ≤ x.val := by
      have := congrArg List.length hv; rw [nats, List.length_map] at this; rw [this]; exact (List.length_filter_le ..).trans (by simp)
    simp only [setup.shape.Shape.dealt_by_loop.body, e, bind_tc_ok, List.range_succ, List.filter_append]
    refine spec_bind (near_spec (s := ⟨params.Form.SAMPLES, s.threshold, s.parties⟩) ⟨rfl, hs.2⟩ x d hd) fun b hb => ?_
    cases b
    · exact (spec_ok _).2 ⟨v, rfl, by simp [hv, show ¬ a.Near x.val d.val by simpa using hb]⟩
    · simp only [if_true, lift, bind_tc_ok]
      step as ⟨u, hu⟩
      refine ⟨u, rfl, ?_⟩
      have : (UScalar.cast .U32 x).val = x.val := by scalar_tac
      simp [hu, nats, this, ← hv, show a.Near x.val d.val by simpa using hb]
  · intro it it' v e hv
    simp only [setup.shape.Shape.dealt_by_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨v, rfl, by rw [hv, hi4]; rfl⟩
@[step] theorem triangle_spec : s.triangle ⦃ r => r.val = 135168 ⦄ := by unfold setup.shape.Shape.triangle; rw [hs.1]; step*
@[step] theorem first_group_spec : s.first_group ⦃ r => r.val = 14 ⦄ := by
  have sv := slots_val; have := squared_val; have := usize_big
  unfold setup.shape.Shape.first_group
  rw [hs.1]
  step as ⟨k, hk⟩
  step as ⟨i, hi⟩
  step with triangle_spec hs as ⟨t, ht⟩
  step as ⟨u, hu⟩
  step as ⟨c, hc⟩
  rw [sv, hu, hi, hk, ht] at hc
  step as ⟨r, hr⟩
  omega

theorem grouped_spec (j h t c : Usize) (hj : j.val < a.N) (hh : h.val < a.N) (ne : j.val ≠ h.val) (ht : t.val < 54) (hc : c.val < 9) :
    s.grouped j h t c ⦃ r => r.val = a.grouped j.val h.val t.val c.val ⦄ := by
  have := big32
  have sv := slots_val
  obtain ⟨-, -, n, fit⟩ := id hs
  have N := fit.2.2.2
  unfold setup.shape.Shape.grouped
  refine spec_bind (Pₘ := fun x : Usize × Usize => x.1.val = min j.val h.val ∧ x.2.val = max j.val h.val) (by split <;> simp <;> scalar_tac) ?_
  rintro ⟨l, u⟩ ⟨el, eu⟩
  dsimp only at el eu
  have lu : l.val < u.val ∧ u.val < a.N := by omega
  obtain ⟨b1, b2⟩ := before a.N (by omega) l.val (by omega)
  have b3 := (groups_le fit).1
  have b4 : l.val * (2 * a.N - l.val - 1) ≤ 32 * 64 := Nat.mul_le_mul (by omega) (by omega)
  unfold Ask.grouped
  rw [← el, ← eu, b1]
  simp only [uncurry_apply_pair]
  step as ⟨i0, e0⟩; step as ⟨i1, e1⟩; step as ⟨i2, e2⟩
  have e2 : i2.val = 2 * a.N - l.val - 1 := by omega
  refine spec_bind (Usize.mul_spec (by rw [e2]; omega)) fun i3 e3 => ?_
  rw [e2] at e3
  generalize l.val * (2 * a.N - l.val - 1) = m at b4 e3
  clear b1 b2 e0 e1 e2
  step*

set_option maxHeartbeats 800000 in
theorem bound_spec : s.bound ⦃ r => r.val = a.bound ⦄ := by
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

@[step] theorem masks_spec : s.masks ⦃ r => r.val = 8204 ⦄ := by unfold setup.shape.Shape.masks; rw [hs.1]; have := tie_lanes_val; have := big32; step*
@[step] theorem transfers_spec : s.transfers ⦃ r => r.val = 220 ⦄ := by
  unfold setup.shape.Shape.transfers; rw [hs.1]; have := columns_val; have := big32; step*
@[step] theorem places_spec : s.places ⦃ r => r.val = 8207 ⦄ := by
  unfold setup.shape.Shape.places params.TOSSED; rw [hs.1]; have := tie_lanes_val; have := big32; step*
theorem trees_spec : s.trees ⦃ r => (r.val[0]!).val = 10240 ∧ (r.val[1]!).val = 8960 ∧ nats r.val = [10240, 8960] ⦄ := by
  unfold setup.shape.Shape.trees params.Form.impl.depths; rw [hs.1, Params.Own.samples_eq]; have := columns_val; have := big32
  simp only [bind_tc_ok]
  step as ⟨i, hi⟩
  have hi : i.val = 6 := by simp [hi]
  step as ⟨i1, h1⟩; step as ⟨i2, h2⟩; step as ⟨i3, h3⟩
  have h3 : i3.val = 5 := by simp [h3]
  step as ⟨i4, h4⟩; step as ⟨i5, h5⟩
  simp_all [nats]
theorem differences_spec : s.differences ⦃ r => r.val = 17472 ⦄ := by
  unfold setup.shape.Shape.differences; rw [hs.1]
  have : (UScalar.cast .Usize params.DIFFERENCE_BITS).val = 14 := by unfold params.DIFFERENCE_BITS; scalar_tac
  have := big32
  step as ⟨i, hi⟩
  simp only [lift, bind_tc_ok]
  step as ⟨j, hj⟩; step as ⟨k, hk⟩
  simp_all
theorem keys_spec : s.keys ⦃ r => r.val = keys ⦄ := by
  unfold setup.shape.Shape.keys keys
  have := columns_val; have := big32
  refine spec_bind (trees_spec hs) fun t ht => ?_
  step as ⟨i, hi⟩
  refine spec_bind (trees_spec hs) fun u hu => ?_
  step as ⟨i1, h1⟩
  have e0 : i.val = 10240 := by rw [hi, ← ht.1, getElem!_pos t.val 0 (by simp)]
  have e1 : i1.val = 8960 := by rw [h1, ← hu.2.1, getElem!_pos u.val 1 (by simp)]
  step as ⟨i2, h2⟩; step as ⟨i3, h3⟩
  refine spec_bind (differences_spec hs) fun i4 h4 => spec_bind four_wide fun i5 h5 => ?_
  step as ⟨i6, h6⟩
  have : i3.val * i6.val = 702400 := by rw [h3, h6, h4, h5, columns_val]
  step as ⟨i7, h7⟩; step as ⟨r, hr⟩
  omega
theorem turn_spec (r : Usize) (g : Bool) : s.turn r g ⦃ x => x.val = turn r.val g ⦄ := by
  unfold setup.shape.Shape.turn turn
  have := deal_val
  split
  · refine spec_bind (Pₘ := fun i : Usize => i.val = 18) (by unfold setup.shape.PROVES; step as ⟨x, hx⟩; simp [hx]) fun i hi => ?_
    split
    · step as ⟨j, hj⟩; step as ⟨k, hk⟩
      refine spec_mono (turn_220 _ _ _ hk) fun x hx => ?_
      rw [hx, hj, deal_val]
      by_cases c : g = true ↔ (r.val - 11) % 2 = 1
      · rw [if_pos c, if_pos ⟨by scalar_tac, by scalar_tac, c⟩]
      · rw [if_neg c, if_neg fun h => c h.2.2]
    · rw [if_neg (fun h => by scalar_tac)]; simp
  · rw [if_neg (fun h => by scalar_tac)]; simp
theorem linked_spec (r x y : Usize) : s.linked r x y ⦃ n => n.val = linked r.val x.val y.val ⦄ := by
  unfold setup.shape.Shape.linked linked
  have := GlazeLasting.tag_val; have := big32
  step as ⟨g, hg⟩
  refine spec_bind (turn_spec hs r g) fun i hi => spec_bind (proves_spec r x y) fun p hp => ?_
  rw [propext hg] at hi
  have := turn_le r.val (Grows x.val y.val)
  refine spec_bind (Pₘ := fun z : Usize => z.val = if r.val = GlazeLasting.Setup.proves (Grows x.val y.val) then keys else 0) ?_ fun z hz => ?_
  · cases p
    · rw [if_neg (by simp), if_neg (by simpa using hp)]; simp
    · rw [if_pos rfl, if_pos (hp.1 rfl)]; exact keys_spec hs
  have : z.val ≤ 721600 := by rw [hz, keys]; split <;> omega
  step as ⟨n, hn⟩
  rw [← hi, ← hz, ← hn]
  split
  · rw [if_pos (by scalar_tac)]; step*
  · rw [if_neg (by scalar_tac)]; simp
theorem span_spec (r x y : Usize) (b : Slice U8) (i : Usize) (hi : i.val < 2 ^ 31) :
    s.span r x y b i ⦃ o => o.map (fun p => (p.1.val, p.2.val)) = span r.val x.val y.val (bytes b.val) i.val ⦄ := by
  unfold setup.shape.Shape.span span
  have := big32; have := linked_le r.val x.val y.val
  refine spec_bind (linked_spec hs r x y) fun n hn => spec_bind (proves_spec r x y) fun p hp => ?_
  rw [← hn] at this ⊢
  rw [bytes_length]
  cases p
  · rw [if_neg (by simp), if_neg (show ¬ r.val = _ by simpa using hp)]
    step as ⟨e, he⟩
    split
    · step as ⟨f, hf⟩; rw [if_pos (by scalar_tac)]; simp [hf]
    · rw [if_neg (by scalar_tac)]; simp
  · rw [if_pos rfl, if_pos (hp.1 rfl)]
    step as ⟨e, he⟩
    split
    · rw [if_neg (by scalar_tac)]; simp
    step as ⟨f, hf⟩; step as ⟨u, hu⟩; step as ⟨j, hj⟩; step as ⟨v, hv⟩
    simp only [lift, bind_tc_ok]
    have l : i.val + 1 < b.val.length := by scalar_tac
    have c : (UScalar.cast .Usize (core.num.U16.from_le_bytes (Array.make 2#usize [u, v]))).val = number (((bytes b.val).drop i.val).take 2) := by
      rw [show ∀ w : U16, (UScalar.cast .Usize w).val = w.val from fun w => by scalar_tac, u16_from_le, hu, hv]
      congr 1
      rw [show (bytes b.val).drop i.val = bytes (b.val.drop i.val) from List.map_drop.symm, List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons l]
      simp only [hj]; rfl
    have c16 : (UScalar.cast .Usize (core.num.U16.from_le_bytes (Array.make 2#usize [u, v]))).val < 2 ^ 16 := by scalar_tac
    rw [← c]
    generalize UScalar.cast .Usize _ = w at *
    step as ⟨z, hz⟩; step as ⟨t, ht⟩
    split
    · step as ⟨q, hq⟩; rw [if_pos (by scalar_tac)]; simp [hf, hq, hz, add_assoc]
    · rw [if_neg (by scalar_tac)]; simp

end Refine.GlazeSamples.Shape.Own
