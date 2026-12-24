import Refine.GlazeLasting.Statement.SetupDesk
import Refine.GlazeLasting.Proof.Use.Arith
import Refine.GlazeLasting.Proof.Use.Streams
import Refine.MoulinUnaided.Proof.ToolsFields
import Refine.MoulinUnaided.Proof.ToolsPads
import Refine.MoulinUnaided.Proof.CoreBytes
/-! # Roles and lengths of a set-up -/
noncomputable section
namespace Refine.GlazeLasting.Setup
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical
variable {s : setup.shape.Shape} {a : Ask}

theorem big32 : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
@[simp] theorem base_val : params.BASE.val = 216 := by simp [params.BASE]
@[simp] theorem wide_val : setup.shape.WIDE.val = 5 := by simp [setup.shape.WIDE]
@[simp] theorem lift_val : setup.shape.LIFT.val = 10 := by simp [setup.shape.LIFT]
@[simp] theorem deal_val : setup.shape.DEAL.val = 11 := by simp [setup.shape.DEAL]
@[simp] theorem toss_val : setup.shape.TOSS.val = 19 := by simp [setup.shape.TOSS]
@[simp] theorem last_val : setup.shape.LAST.val = 23 := by simp [setup.shape.LAST]
@[simp] theorem tie_lanes_val : params.TIE_LANES.val = 12 := by simp [params.TIE_LANES]
theorem eq_iff_val (x y : Usize) : x = y ↔ x.val = y.val := by constructor <;> intro h <;> scalar_tac
@[step] theorem size_spec (n : Usize) (h : n.val ≤ 2 ^ 24) : zq.bytes n ⦃ r => r.val = (132 * n.val + 7) / 8 ⦄ := by
  unfold zq.bytes
  have : zq.BITS.val = 132 := by simp [zq.BITS]
  have := big32
  step*
@[step] theorem partner_spec (own k : Usize) (h : k.val < 2 ^ 16) : setup.rows.partner own k ⦃ r => r.val = partner own.val k.val ⦄ := by
  unfold setup.rows.partner partner
  have c (p : Bool) : (UScalar.cast_fromBool .Usize p).val = if p then 1 else 0 := MoulinUnaided.Wire.fromBool _ p
  have := c (decide (k ≥ own)); have := big32
  simp only [lift, bind_tc_ok]
  generalize UScalar.cast_fromBool .Usize (decide (k ≥ own)) = u at *
  simp only [decide_eq_true_eq] at *
  step as ⟨r, hr⟩ <;> split_ifs at * <;> scalar_tac
theorem others_get {i k : ℕ} (hi : i < a.N) (hk : k + 1 < a.N) : (a.others i)[k]? = some (if k < i then k else k + 1) := by
  have : (List.range a.N).idxOf i = i := by simpa using List.nodup_range.idxOf_getElem i (show i < (List.range a.N).length by simpa using hi)
  rw [Ask.others, List.erase_eq_eraseIdx_of_idxOf (i := i) this, List.getElem?_eraseIdx]
  split <;> rw [List.getElem?_range (by omega)]
theorem others_length {i : ℕ} (hi : i < a.N) : (a.others i).length = a.N - 1 := by simp [Ask.others, List.length_erase, hi]
theorem others_eq {i : ℕ} (hi : i < a.N) : a.others i = (List.range (a.N - 1)).map (partner i) := by
  refine List.ext_getElem? fun k => ?_
  by_cases hk : k + 1 < a.N
  · rw [others_get hi hk, List.getElem?_map, List.getElem?_range (by omega)]; rfl
  · rw [List.getElem?_eq_none (by rw [others_length hi]; omega), List.getElem?_eq_none (by simp; omega)]
theorem mem_others {i j : ℕ} : j ∈ a.others i ↔ j ≠ i ∧ j < a.N := by simp [Ask.others, List.nodup_range.mem_erase_iff]

@[step] theorem grows_spec (x y : Usize) : setup.transfers.grows x y ⦃ b => b = true ↔ Grows x.val y.val ⦄ := by
  unfold setup.transfers.grows Grows
  simp only [lift, bind_tc_ok, spec_ok, decide_eq_true_eq, eq_iff_iff, eq_iff_val, UScalar.val_and, UScalar.val_xor, gt_iff_lt, UScalar.lt_equiv]
  have : (x.val ^^^ y.val) &&& (1#usize).val = (x.val + y.val) % 2 := by
    rw [show (1#usize).val = 1 from rfl, Nat.and_one_is_mod, Nat.xor_mod_two_eq]
  rw [this]; rfl
@[step] theorem shape_grows (x y : Usize) : s.grows x y ⦃ b => b = true ↔ Grows x.val y.val ⦄ := grows_spec x y
@[step] theorem per_pair_spec : setup.shape.PER_PAIR ⦃ r => r.val = 54 ⦄ := by unfold setup.shape.PER_PAIR; have := base_val; step*
@[step] theorem handed_for_spec (h j : Usize) : s.handed_for h j ⦃ r => r.val = handedFor h.val j.val ⦄ := by
  unfold setup.shape.Shape.handed_for handedFor
  have := base_val; have := wide_val; have := big32
  step as ⟨b, hb⟩
  cases b <;> simp only [Bool.false_eq_true, false_iff, true_iff, if_true, if_false] at hb ⊢ <;> simp only [hb, if_true, if_false] <;> step*
theorem handedFor_le (h j) : handedFor h j ≤ 1296 := by unfold handedFor; split <;> omega
theorem sum_le {l : List ℕ} {f : ℕ → ℕ} {c} (h : ∀ x, f x ≤ c) : (l.map f).sum ≤ l.length * c := by
  simpa using List.sum_le_card_nsmul (l.map f) c (by simpa using fun x _ => h x)
theorem erase_succ (i j : ℕ) : (List.range (i + 1)).erase j = (List.range i).erase j ++ if i = j then [] else [i] := MoulinUnaided.Wire.erase_range_succ i j
theorem offset_le (h j) : (((List.range j).erase h).map (handedFor h)).sum ≤ j * 1296 :=
  (sum_le (handedFor_le h)).trans (Nat.mul_le_mul_right _ (List.length_erase_le.trans (by simp)))
variable (hs : ShapeIs s a)
include hs
theorem handed_le (h) : a.handed h ≤ 32 * 1296 := (offset_le h a.N).trans (Nat.mul_le_mul_right _ hs.2.2.2.2.2.2)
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
    simp only [setup.shape.Shape.handed_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨c, rfl, by rw [hc, hN]; rfl⟩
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
    refine spec_bind (near_spec (s := ⟨params.Form.LATE, s.threshold, s.parties⟩) ⟨rfl, hs.2⟩ x d hd) fun b hb => ?_
    cases b
    · exact (spec_ok _).2 ⟨v, rfl, by simp [hv, show ¬ a.Near x.val d.val by simpa using hb]⟩
    · simp only [if_true, lift, bind_tc_ok]
      step as ⟨u, hu⟩
      refine ⟨u, rfl, ?_⟩
      have : (UScalar.cast .U32 x).val = x.val := by scalar_tac
      simp [hu, nats, this, ← hv, show a.Near x.val d.val by simpa using hb]
  · intro it it' v e hv
    simp only [setup.shape.Shape.dealt_by_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨v, rfl, by rw [hv, hi4]; rfl⟩
omit hs in
theorem dealtBy_lt {d x} (h : x ∈ a.dealtBy d) : x < 143360 := by
  unfold Ask.dealtBy at h; generalize 143360 = n at *; exact List.mem_range.1 (List.mem_of_mem_filter h)
omit hs in
theorem dealtBy_length (d) : (a.dealtBy d).length ≤ 143360 := (List.length_filter_le ..).trans List.length_range.le
@[step] theorem transfers_spec : s.transfers ⦃ r => r.val = 341 ⦄ := by
  unfold setup.shape.Shape.transfers; rw [hs.1, late_eq]; have := columns_val; step*
@[step] theorem places_spec : s.places ⦃ r => r.val = 686 ⦄ := by unfold setup.shape.Shape.places; rw [hs.1]; step*
omit hs in
@[step] theorem message_bytes_spec (d : Usize) (h : d.val ≤ 16) : trees.message_bytes d ⦃ r => r.val = 64 * d.val + 128 ⦄ := by
  unfold trees.message_bytes; step*
@[step] theorem trees_spec : s.trees ⦃ r => r.val = 25792 ⦄ := by
  unfold setup.shape.Shape.trees; rw [hs.1, late_eq]; have := columns_val; step*
omit hs in
theorem values_len (n : Usize) (h : n.val ≤ 2 ^ 24) : (do let v ← moulin_core.pack.Vector.values n; moulin_core.pack.Vector.len v) ⦃ r => r.val = (44 * n.val + 7) / 8 ⦄ := by
  refine spec_bind (MoulinUnaided.Wire.vector_values n) fun v hv => ?_
  have e : v.count.val = n.val ∧ v.bits.val = 44 := ⟨congrArg (·.count) hv, (congrArg (·.bits) hv).trans MoulinUnaided.Wire.clog_p⟩
  have := big32
  refine spec_mono (MoulinUnaided.Wire.vector_len (by rw [e.1, e.2]; omega)) fun r hr => ?_
  rw [hr, MoulinUnaided.Wire.Form.len, MoulinUnaided.Wire.formOf, e.1, e.2, Nat.mul_comm]
omit hs in
@[step] theorem column_spec (r c : Usize) (hc : c.val = 341) : setup.transfers.column_bytes r c ⦃ x => x.val = if r.val = 1 then 90 else 63 ⦄ := by
  unfold setup.transfers.column_bytes setup.transfers.SPENT
  have := base_val; have : setup.transfers.SUMS.val = 20 := by simp [setup.transfers.SUMS]
  by_cases c : r = 1#usize
  · rw [if_pos c, if_pos (by scalar_tac)]; step*
  · rw [if_neg c, if_neg (by scalar_tac)]; step*
omit hs in
@[step] theorem tree_count : setup.transfers.TREES ⦃ x => x.val = 27 ⦄ := by
  unfold setup.transfers.TREES
  have := base_val; have : setup.transfers.DEPTH.val = 8 := by simp [setup.transfers.DEPTH]
  step*
omit hs in
@[step] theorem answer_spec : setup.transfers.ANSWER ⦃ x => x.val = 560 ⦄ := by
  unfold setup.transfers.ANSWER
  have : setup.transfers.SUMS.val = 20 := by simp [setup.transfers.SUMS]
  step*
omit hs in
@[step] theorem turn_bytes_spec (t : Usize) (g : Bool) (c : Usize) (hc : c.val = 341) :
    setup.transfers.bytes t g c ⦃ r => r.val = turnBytes t.val g ⦄ := by
  unfold setup.transfers.bytes turnBytes
  have := base_val; have : setup.transfers.SEED.val = 32 := by simp [setup.transfers.SEED]
  have := big32
  have : setup.transfers.DEPTH.val = 8 := by simp [setup.transfers.DEPTH]
  step as ⟨i, hi⟩
  have e : (g != decide (i = 1#usize)) = true ↔ ¬ (g = true ↔ t.val % 2 = 1) := by
    have : i = 1#usize ↔ t.val % 2 = 1 := by rw [eq_iff_val, hi]; rfl
    cases g <;> simp [this]
  by_cases c : g = true ↔ t.val % 2 = 1
  swap
  · rw [if_pos (e.2 c), if_neg c]; simp
  rw [if_neg (mt e.1 (not_not.2 c)), if_pos c]
  split <;> rename_i e
  · rw [e]; exact spec_mono (values_len _ (by omega)) fun r hr => by rw [hr, base_val]; rfl
  iterate 2
    rw [e]
    step as ⟨i1, h1⟩; step as ⟨i2, h2⟩; rw [this] at h1
    step as ⟨i3, h3⟩; step as ⟨i4, h4⟩; step as ⟨i5, h5⟩; step as ⟨i6, h6⟩; step as ⟨i7, h7⟩; step as ⟨i8, h8⟩
    rw [h7, h6] at h8; norm_num at h8; rw [h4] at h5; rw [h1, h2] at h3
    have : i5.val * i8.val ≤ 26 * 90 := Nat.mul_le_mul (by omega) (by omega)
    step as ⟨i9, h9⟩; step as ⟨r, hr⟩
    rw [hr, h9, h3, h5, h8]; rfl
  · rw [e]; simpa
  · rw [e]; simpa
  · rw [e]; exact answer_spec
  · rw [e]; exact answer_spec
  · rw [List.getD_eq_default _ _ (by simp only [imp_false] at *; simp; omega)]; simp
omit hs in
theorem proves_at (g : Bool) : Array.index_usize setup.shape.PROVES (UScalar.cast_fromBool .Usize g) ⦃ x => x.val = proves g ⦄ := by
  have := MoulinUnaided.Wire.fromBool .Usize g
  generalize UScalar.cast_fromBool .Usize g = i at *
  unfold setup.shape.PROVES proves
  step as ⟨x, hx⟩
  · split_ifs at this <;> simp [this]
  · cases g <;> simp at this <;> simp [hx, this]
@[step] theorem turn_spec (r : Usize) (g : Bool) : s.turn r g ⦃ x => x.val = turnIn r.val g ⦄ := by
  unfold setup.shape.Shape.turn turnIn
  have := deal_val
  split
  · refine spec_bind (Pₘ := fun i : Usize => i.val = 18) (by unfold setup.shape.PROVES; step as ⟨x, hx⟩; simp [hx]) fun i hi => ?_
    split
    · rw [if_pos (by scalar_tac)]
      step as ⟨j, hj⟩; step as ⟨k, hk⟩
      exact spec_mono (turn_bytes_spec _ _ _ hk) fun x hx => by rw [hx, hj, deal_val]
    · rw [if_neg (by scalar_tac)]; simp
  · rw [if_neg (by scalar_tac)]; simp
omit hs in
theorem turnIn_le (r g) : turnIn r g ≤ 19620 := by
  unfold turnIn turnBytes; split_ifs <;> try omega
  generalize r - 11 = t
  rcases t with _ | _ | _ | _ | _ | _ | _ | t <;> simp
omit hs in
theorem linked_le (r x y) : linked r x y ≤ 400000 := by
  have := turnIn_le r (Grows x y); unfold linked; dsimp only; split_ifs <;> omega
@[step] theorem linked_spec (r x y : Usize) : s.linked r x y ⦃ n => n.val = linked r.val x.val y.val ⦄ := by
  unfold setup.shape.Shape.linked linked
  have := columns_val; have := tag_val; have := big32
  step as ⟨g, hg⟩
  rw [← propext hg]
  step as ⟨i, hi⟩
  have := turnIn_le r.val g
  simp only [lift, bind_tc_ok]
  refine spec_bind (proves_at g) fun j hj => spec_bind (Pₘ := fun z : Usize => z.val = turnIn r.val g + if r.val = proves g then 25792 + 350889 else 0) ?_ fun z hz => ?_
  · split
    · rw [if_pos (by scalar_tac)]; step*
    · rw [if_neg (by scalar_tac)]; simpa
  · rw [← hz]
    have : z.val ≤ 400000 := by rw [hz]; split <;> omega
    split
    · rw [if_pos (by scalar_tac)]; step*
    · rw [if_neg (by scalar_tac)]; simp
@[step] theorem summed_spec (r h : Usize) : setup.summed s r h ⦃ n => n.val = a.summed r.val h.val ⦄ := by
  unfold setup.summed Ask.summed
  split <;> rename_i e
  · rw [if_pos e]
    have := handed_le hs h.val
    exact spec_bind (handed_spec hs h) fun i hi => spec_mono (values_len i (by omega)) fun r hr => by rw [hr, hi]
  · rw [if_neg (by omega), if_pos e]
    exact spec_bind (sums_spec hs) fun i hi => spec_mono (size_spec i (by rw [hi, Ask.sums]; split <;> omega)) fun r hr => by rw [hr, hi]
  · rename_i e'; rw [if_neg e', if_neg e]; simp
end Refine.GlazeLasting.Setup
