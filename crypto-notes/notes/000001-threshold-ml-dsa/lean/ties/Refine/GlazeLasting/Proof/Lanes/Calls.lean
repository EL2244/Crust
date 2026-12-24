import Refine.GlazeLasting.Proof.Lanes.Lane
/-! # Shares and claims -/
noncomputable section
namespace Refine.GlazeLasting.Lanes
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting Classical
open Glaze (F Four Runs Flow cshake stream firstKept draws)
open Glaze.Argument (sample)
open Mldsa (Gives)
open MoulinUnaided (Word)
open MoulinUnaided.Wire (Holding)
open Coin (Has word_zero word_one)

open Finset

variable {l : layout.Layout} {L : Layout} {x : claims.Lanes} {y : Lanes}
theorem vec_get {α : Type} [Inhabited α] (v : alloc.vec.Vec α) (i : Usize) (hi : i.val < v.val.length) : v.index_usize i ⦃ r => r = v.val[i.val]! ⦄ := by
  step as ⟨r, hr⟩
  rw [hr, getElem!_pos v.val i.val hi]
/-- What the calls read of lane a. -/
structure Reads (L : Layout) (u : claims.Lane) (v : Lane) : Prop where
  scale : Has u.scale.val L.squares (v.scale[·]!)
  linear : Has u.linear.val (L.squares + 1) (v.linear[·]!)
  place : u.place.val.length = L.squares ∧ ∀ s < L.squares, u.place.val[s]!.val = v.place[s]! ∧ v.place[s]! < L.squares
  constant : Word u.constant v.constant
theorem lane_at (h : LanesIs x L y) (a : Usize) (ha : a.val < 5) : x.lanes.index_usize a ⦃ u => Reads L u y.lanes[a.val]! ⦄ := by
  have e := h.lanes.length_eq
  have f := h.fits.2.2.1
  step as ⟨u, hu⟩
  have g : LaneIs u y.lanes[a.val]! := by rw [hu, getElem!_pos y.lanes _ (by omega)]; exact List.Forall₂.get h.lanes (by omega) (by omega)
  obtain ⟨f1, f2, f3, f4⟩ := h.fits.2.2.2 y.lanes[a.val]! (by rw [getElem!_pos y.lanes _ (by omega)]; exact List.getElem_mem _)
  have n : u.place.val.length = L.squares := by rw [← f2, ← g.2.1, nats_length]
  refine ⟨f1 ▸ Has.of g.1, f3 ▸ Has.of g.2.2.1, ⟨n, fun s hs => ⟨?_, ?_⟩⟩, g.2.2.2⟩
  · rw [← g.2.1, getElem!_pos _ s (by omega), getElem!_pos _ s (by simp; omega)]; simp [nats]
  · rw [getElem!_pos _ s (by omega)]; exact f4 _ (List.getElem_mem _)
theorem spare_at (h : LanesIs x L y) (a : Usize) (ha : a.val < 5) : x.spare.index_usize a ⦃ r => r.val = L.spare y.group a.val 0 ⦄ := by
  step as ⟨r, hr⟩
  have := congrArg (·[a.val]?) h.spare
  simp only [nats, List.getElem?_map, List.getElem?_range ha, Option.map_some, List.getElem?_eq_getElem (show a.val < x.spare.val.length by simpa using ha),
    Option.some.injEq] at this
  rw [hr, this]
theorem place_at {u v} (h : Reads L u v) (s : Usize) (hs : s.val < L.squares) : u.place.index_usize s ⦃ r => r.val = v.place[s.val]! ⦄ :=
  spec_mono (vec_get _ s (h.place.1 ▸ hs)) fun r hr => hr ▸ (h.place.2 s hs).1

theorem shares_row [Ext] (hL : L.Fits) (h : LanesIs x L y) {slots : Slice U64} {a} (hs : Holding slots.val a) (hu : L.used ≤ a.length) (k : Usize) (hk : k.val < 5)
    {u} (r : Reads L u y.lanes[k.val]!) {out : alloc.vec.Vec U64} {z} (ho : Holding out.val z) (hz : z.length ≤ 2 ^ 20) :
    claims.Lanes.shares_loop0_loop0 ⟨0#usize, u.scale.len⟩ x.first x.spare slots out k u.scale u.place ⦃ o => Holding o.val (z ++ (List.range L.squares).map fun s =>
      y.lanes[k.val]!.scale[s]! * a[L.source y.coin s]! - a[L.spare y.group k.val y.lanes[k.val]!.place[s]!]!) ⦄ := by
  have := hL.squares_le; have := hL.used_le; have := r.scale.1
  have n : u.scale.len.val = L.squares := by simpa using r.scale.1
  unfold claims.Lanes.shares_loop0_loop0
  refine index_loop _ (fun j (o : alloc.vec.Vec U64) => Holding o.val (z ++ (List.range j).map fun s =>
      y.lanes[k.val]!.scale[s]! * a[L.source y.coin s]! - a[L.spare y.group k.val y.lanes[k.val]!.place[s]!]!)) _ _ _ _ (by simp) (by simpa using ho) ?_ ?_
  · intro s it it' o hj e ho
    have b1 := Layout.source_lt_used h.fits.1 (show s.val ≤ L.squares by omega)
    have b2 := Layout.spare_lt h.fits.2.1 hk (r.place.2 s (by omega)).2.le
    have e1 := Layout.source_add (L := L) y.coin s.val
    have e2 := Layout.spare_add (L := L) y.group k.val y.lanes[k.val]!.place[s.val]!
    have e3 := h.named.2.2
    have lo := Coin.holding_length ho
    simp only [List.length_append, List.length_map, List.length_range] at lo
    simp only [claims.Lanes.shares_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step with vec_at r.scale s (by omega) as ⟨f, hf⟩
    step as ⟨i1, hi1⟩
    step with slice_at (Has.of hs) i1 (by omega) as ⟨f1, hf1⟩
    step with MoulinUnaided.fp_mul hf hf1 as ⟨f2, hf2⟩
    step with spare_at h k hk as ⟨i2, hi2⟩
    step with place_at r s (by omega) as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step with slice_at (Has.of hs) i4 (by omega) as ⟨f3, hf3⟩
    step with MoulinUnaided.fp_sub hf2 hf3 as ⟨f4, hf4⟩
    refine spec_bind (MoulinUnaided.secret_push _ o f4 (by have := usize_big; omega)) fun o1 ho1 => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [ho1, List.range_succ, List.map_append, ← List.append_assoc]
    refine Coin.holding_append ho (congrArg (fun x => [x]) (Coin.Word.congr hf4 ?_))
    rw [show i1.val = L.source y.coin s.val by omega, show i4.val = L.spare y.group k.val y.lanes[k.val]!.place[s.val]! by omega]
  · intro it it' o e ho
    simp only [claims.Lanes.shares_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [n] at ho⟩
theorem shares_ok [Ext] {slots : Slice U64} {a} (hL : L.Fits) (h : LanesIs x L y) (hs : Holding slots.val a) (hu : L.used ≤ a.length) :
    x.shares slots ⦃ r => Holding r.val (y.shares L a) ⦄ := by
  have := hL.squares_le; have := Coin.lanes_val
  unfold claims.Lanes.shares claims.Lanes.shares_loop0 Lanes.shares
  step with lane_at h 0#usize (by simp) as ⟨u, hu0⟩
  have := hu0.scale.1
  step as ⟨i1, hi1⟩
  simp only [Coin.secret_new, bind_tc_ok]
  refine index_loop _ (fun j (o : alloc.vec.Vec U64) => Holding o.val ((List.range j).flatMap fun k => (List.range L.squares).map fun s =>
      y.lanes[k]!.scale[s]! * a[L.source y.coin s]! - a[L.spare y.group k y.lanes[k]!.place[s]!]!)) _ _ _ _ (by simp) rfl ?_ ?_
  · intro k it it' o hj e ho
    simp only [claims.Lanes.shares_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step with lane_at h k (by omega) as ⟨u, r⟩
    refine spec_bind (shares_row hL h hs hu k (by omega) r ho ?_) fun o1 ho1 => (spec_ok _).2 ⟨_, rfl, ?_⟩
    · simp only [List.length_flatMap, List.length_map, List.length_range, List.map_const', List.sum_replicate, smul_eq_mul]
      have := Nat.mul_le_mul (show k.val ≤ 5 by omega) hL.squares_le
      omega
    · rwa [List.range_succ, List.flatMap_append, List.flatMap_singleton]
  · intro it it' o e ho
    simp only [claims.Lanes.shares_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [Coin.lanes_val] at ho⟩

theorem terms_push {v : List (Usize × U64)} {s : Terms} (h : TermsAre v s) {i a n f} (hi : i.val = n) (ha : Word a f) : TermsAre (v ++ [(i, a)]) (s ++ [(n, f)]) :=
  List.rel_append h (.cons ⟨hi, ha⟩ .nil)
theorem minus_one : moulin_core.field.Fp.Insts.CoreOpsArithNegFp.neg moulin_core.field.Fp.ONE ⦃ r => Word r (-1 : F) ⦄ := MoulinUnaided.fp_neg word_one
variable {r : program.Record} {ρ : Record} {sums : Slice U64} {df : List F}
theorem equation_spec (hl : LayoutIs l L) (h : LanesIs x L y) (hr : RecordIs r L ρ) (hs : Holding sums.val df) (hd : df.length = 5 * L.squares) (k : Usize) (hk : k.val < 5) :
    x.equation l r sums k ⦃ c => Check.ClaimIs c (y.equation L ρ df k.val) ⦄ := by
  have := hl.fits.squares_le; have := hl.fits.used_le; have := Coin.lanes_val; have := hl.fits.2.2.2.1
  have e3 := h.named.2.2; have e4 := h.named.2.1; have g := h.fits.2.1
  have big := usize_big
  unfold claims.Lanes.equation claims.Lanes.equation_loop0 claims.Lanes.equation_loop1 Lanes.equation
  step with Coin.squares_spec hl as ⟨all, ha⟩
  step with lane_at h k hk as ⟨u, rd⟩
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  rw [Coin.lanes_val] at hi2
  step as ⟨i3, hi3⟩
  step with vec_at (Has.of hr.2.2.1) i3 (by rw [hr.2.2.2.2.2]; omega) as ⟨f, hf⟩
  step with MoulinUnaided.fp_sub hf rd.constant as ⟨value, hv⟩
  rw [show i3.val = 5 * y.group + k.val by omega] at hv
  step as ⟨i4, hi4⟩
  refine spec_bind (Pₘ := fun v => TermsAre v.val ((List.range (L.squares + 1)).map fun s => (L.source y.coin s, y.lanes[k.val]!.linear[s]!)))
    (index_loop _ (fun j (v : alloc.vec.Vec (Usize × U64)) => TermsAre v.val ((List.range j).map fun s => (L.source y.coin s, y.lanes[k.val]!.linear[s]!)))
      _ _ _ _ (by simp) .nil ?_ ?_) fun t1 ht1 => ?_
  · intro s it it' v hj e hv
    have b1 := Layout.source_lt_used h.fits.1 (show s.val ≤ L.squares by omega)
    have e1 := Layout.source_add (L := L) y.coin s.val
    have lo := hv.length_eq
    simp only [List.length_map, List.length_range] at lo
    simp only [claims.Lanes.equation_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨j1, hj1⟩
    step with vec_at rd.linear s (by omega) as ⟨w, hw⟩
    step as ⟨v1, hv1⟩
    exact ⟨_, rfl, by rw [hv1, List.range_succ, List.map_append]; exact terms_push hv (by omega) hw⟩
  · intro it it' v e hv
    simp only [claims.Lanes.equation_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [hi4, ha] at hv⟩
  have l1 : t1.val.length ≤ 92 := by rw [ht1.length_eq]; simp; omega
  generalize (List.range (L.squares + 1)).map (fun s => (L.source y.coin s, y.lanes[k.val]!.linear[s]!)) = T at *
  generalize ρ.spare[5 * y.group + k.val]! - y.lanes[k.val]!.constant = V at *
  refine spec_bind (index_loop _ (fun j (p : alloc.vec.Vec (Usize × U64) × U64) => p.1.val.length = t1.val.length + j ∧ TermsAre p.1.val (T ++ (List.range j).map fun s =>
      (L.spare y.group k.val y.lanes[k.val]!.place[s]!, -(2 * L.weight y.lanes[k.val]!.place[s]! * df[k.val * L.squares + s]!))) ∧
      Word p.2 (V + ∑ s ∈ range j, L.weight y.lanes[k.val]!.place[s]! * df[k.val * L.squares + s]! ^ 2))
      (fun p => p.1.val.length = t1.val.length + L.squares ∧ TermsAre p.1.val (T ++ (List.range L.squares).map fun s =>
      (L.spare y.group k.val y.lanes[k.val]!.place[s]!, -(2 * L.weight y.lanes[k.val]!.place[s]! * df[k.val * L.squares + s]!))) ∧
      Word p.2 (V + ∑ s ∈ range L.squares, L.weight y.lanes[k.val]!.place[s]! * df[k.val * L.squares + s]! ^ 2))
      _ _ _ (by simp) ⟨rfl, by simpa using ht1, by simpa using hv⟩ ?_ ?_) ?_
  · rintro s it it' ⟨v, w⟩ hj e ⟨h0, h1, h2⟩
    have b2 := Layout.spare_lt h.fits.2.1 hk (rd.place.2 s (by omega)).2.le
    have e2 := Layout.spare_add (L := L) y.group k.val y.lanes[k.val]!.place[s.val]!
    have b3 := Nat.mul_le_mul_right L.squares (show k.val ≤ 4 by omega)
    dsimp only at h0 h1 h2
    simp only [claims.Lanes.equation_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step with place_at rd s (by omega) as ⟨j0, hj0⟩
    step with Coin.weight_spec hl j0 as ⟨a, ha0⟩
    step as ⟨j1, hj1⟩
    rw [ha] at hj1
    step as ⟨j2, hj2⟩
    step with slice_at (Has.of hs) j2 (by omega) as ⟨a1, ha1⟩
    step with MoulinUnaided.fp_mul ha0 ha1 as ⟨a2, ha2⟩
    step with spare_at h k hk as ⟨j3, hj3⟩
    step with place_at rd s (by omega) as ⟨j4, hj4⟩
    step as ⟨j5, hj5⟩
    step with MoulinUnaided.fp_add ha2 ha2 as ⟨a3, ha3⟩
    step with MoulinUnaided.fp_neg ha3 as ⟨a4, ha4⟩
    step as ⟨v1, hv1⟩
    step as ⟨j6, hj6⟩
    rw [ha] at hj6
    step as ⟨j7, hj7⟩
    step with slice_at (Has.of hs) j7 (by omega) as ⟨a5, ha5⟩
    step with MoulinUnaided.fp_mul ha2 ha5 as ⟨a6, ha6⟩
    step with MoulinUnaided.fp_add h2 ha6 as ⟨a7, ha7⟩
    rw [hj0, hj2, hj1] at ha4 ha7
    rw [hj7, hj6] at ha7
    refine ⟨_, rfl, by simp [hv1, h0]; omega, ?_, Coin.Word.congr ha7 (by rw [sum_range_succ]; ring)⟩
    rw [hv1, List.range_succ, List.map_append, ← List.append_assoc]
    exact terms_push h1 (by omega) (Coin.Word.congr ha4 (by ring))
  · rintro it it' ⟨v, w⟩ e hv
    simp only [claims.Lanes.equation_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [ha] at hv⟩
  rintro ⟨t2, w⟩ ⟨h0, h1, h2⟩
  have b2 := Layout.spare_lt h.fits.2.1 hk (le_refl L.squares)
  have e2 := Layout.spare_add (L := L) y.group k.val L.squares
  dsimp only at h0 h1 h2
  step with spare_at h k hk as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  step with minus_one as ⟨f1, hf1⟩
  step as ⟨t3, ht3⟩
  exact ⟨by rw [ht3]; exact terms_push h1 (by omega) hf1, h2⟩

end Refine.GlazeLasting.Lanes
