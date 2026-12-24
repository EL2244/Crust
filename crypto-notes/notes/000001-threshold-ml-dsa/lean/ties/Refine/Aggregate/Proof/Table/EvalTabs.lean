import Refine.Aggregate.Proof.Table.EvalBase
open Aggregate.Iop Refine.Aggregate.Math aggregate_verify.table.eval

namespace Refine.Aggregate.Table.Eval
open Aeneas Aeneas.Std Result Aeneas.Std.WP Aggregate.Iop aggregate_verify
open Aggregate.Iop.Fields (K E2 E4)
open Refine.Aggregate.Terms hiding pt

set_option linter.unusedSectionVars false

theorem push_scaled_spec (o : alloc.vec.Vec El) (x : El) (col : Slice El) (h : o.length + col.length ≤ 2 ^ 20) :
    push_scaled o x col ⦃ v =>
      v.val.map toE4 = o.val.map toE4 ++ (col.val.map toE4).map fun z => toE4 x * z ⦄ := by
  have hmax : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  unfold push_scaled push_scaled_loop
  refine range_loop _ col.length (fun i (v : alloc.vec.Vec El) =>
    v.val.map toE4 = o.val.map toE4 ++ ((col.val.take i).map toE4).map fun z => toE4 x * z) _ _ _ (by simp) rfl
    (by simp) ?_ ?_
  · intro i it it' v hi e hv
    unfold push_scaled_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    have hl := congrArg List.length hv
    simp only [List.length_map, List.length_append, List.length_take] at hl
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨w, hw⟩
    refine ⟨_, rfl, ?_⟩
    rw [hw, List.map_append, hv, List.take_add_one, List.getElem?_eq_getElem hi]
    simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil, hb, ha, List.append_assoc]
  · intro it v e hv
    unfold push_scaled_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hv, List.take_length]⟩

theorem outer_table_spec (sel lo col : Slice El) (h1 : sel.length ≤ 4) (h2 : lo.length ≤ 64) (h3 : col.length ≤ 64) :
    outer_table sel lo col ⦃ v => v.val.map toE4 =
      outerBlocks (sel.val.map toE4) (lo.val.map toE4) (col.val.map toE4) sel.length ⦄ := by
  have hmax : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  have m1 : sel.length * lo.length ≤ 4 * 64 := Nat.mul_le_mul h1 h2
  have m2 : sel.length * lo.length * col.length ≤ 4 * 64 * 64 := Nat.mul_le_mul m1 h3
  have m3 : lo.length * col.length ≤ 64 * 64 := Nat.mul_le_mul h2 h3
  unfold outer_table outer_table_loop0
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  generalize hS : sel.val.map toE4 = S
  generalize hR : lo.val.map toE4 = R
  generalize hC : col.val.map toE4 = C
  have lS : S.length = sel.length := by simp [← hS]
  have lR : R.length = lo.length := by simp [← hR]
  have lC : C.length = col.length := by simp [← hC]
  refine range_loop _ sel.length (fun i (v : alloc.vec.Vec El) => v.val.map toE4 = outerBlocks S R C i) _ _ _
    (by simp) rfl (by simp [outerBlocks_zero, alloc.vec.Vec.with_capacity]) ?_ ?_
  · intro s it it' v hs e hv
    unfold outer_table_loop0.body outer_table_loop0_loop0
    dsimp only; rw [e]; simp only [bind_tc_ok]
    have hs' : s.val < S.length := lS ▸ hs
    have l0 := outerBlocks_length S R C hs'.le
    have m4 : s.val * (R.length * C.length) ≤ 4 * (64 * 64) := Nat.mul_le_mul (by omega) (by rw [lR, lC]; exact m3)
    refine spec_bind (range_loop _ lo.length
      (fun r (w : alloc.vec.Vec El) => w.val.map toE4 = outerBlocks S R C s.val ++ outerRows S[s.val] R C r)
      (fun w => w.val.map toE4 = outerBlocks S R C (s.val + 1)) _ _ (by simp) rfl
      (by rw [hv, outerRows_zero, List.append_nil]) ?_ ?_) fun w hw => (spec_ok _).2 ⟨_, rfl, hw⟩
    · intro r it it' w hr e hw
      unfold outer_table_loop0_loop0.body
      dsimp only; rw [e]; simp only [bind_tc_ok]
      have hr' : r.val < R.length := lR ▸ hr
      have hl := congrArg List.length hw
      rw [List.length_map, List.length_append, l0, outerRows_length _ _ _ hr'.le] at hl
      have m5 : r.val * C.length ≤ 64 * 64 := Nat.mul_le_mul (by omega) (by omega)
      step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      step as ⟨z, hz⟩
      step with push_scaled_spec as ⟨u, hu⟩
      refine ⟨_, rfl, ?_⟩
      rw [hu, hw, outerRows_succ _ _ _ hr', List.append_assoc, hC, hz, hx, hy]
      subst hS hR
      simp
    · intro it w e hw
      unfold outer_table_loop0_loop0.body
      dsimp only; rw [e]; simp only [bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rw [hw, outerBlocks_succ _ _ _ hs', lR]⟩
  · intro it v e hv
    unfold outer_table_loop0.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hv⟩

theorem type_table_spec (p : Slice El) (n : Usize) (h : p.length ≤ 32) :
    type_table p n ⦃ v => Tab v.val n.val (eqv p.length (pt4 p.val)) ⦄ := by
  unfold type_table type_table_loop
  refine range_loop _ n.val (fun i (v : alloc.vec.Vec El) => Tab v.val i (eqv p.length (pt4 p.val))) _ _ _
    rfl rfl ⟨by simp [alloc.vec.Vec.with_capacity], fun i hi => absurd hi (by omega)⟩ ?_ ?_
  · intro i it it' v hi e hv
    unfold type_table_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    have := hv.1
    step as ⟨a, ha⟩
    step as ⟨w, hw⟩
    refine ⟨_, rfl, by simp [hw, hv.1], fun j hj => ?_⟩
    rw [pt4_lt (by simp [hw]; omega)]
    simp only [hw]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · rw [List.getElem_append_left (by omega), hv.get]
    · rw [List.getElem_append_right (by omega)]; simp [hv.1, ha]
  · intro it v e hv
    unfold type_table_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hv⟩

def Part (l : List El) (P : ℕ → E4) (o n : ℕ) : Prop := l.length = n ∧ ∀ b < n, pt4 l b = drop o P b

theorem Part.whole (l : List El) : Part l (pt4 l) 0 l.length := ⟨rfl, fun b _ => by simp [Aggregate.Iop.drop]⟩

theorem Part.take {l : List El} {P : ℕ → E4} {o n : ℕ} (h : Part l P o n) {m : ℕ} (hm : m ≤ n) :
    Part (l.take m) P o m := by
  refine ⟨by simp [h.1, hm], fun b hb => ?_⟩
  rw [← h.2 b (by omega), pt4_lt (by simp [h.1]; omega), pt4_lt (by rw [h.1]; omega), List.getElem_take]

theorem Part.drop {l : List El} {P : ℕ → E4} {o n : ℕ} (h : Part l P o n) (m : ℕ) :
    Part (l.drop m) P (o + m) (n - m) := by
  refine ⟨by simp [h.1], fun b hb => ?_⟩
  rw [pt4_lt (by simp [h.1]; omega), List.getElem_drop, ← pt4_lt, h.2 _ (by omega)]
  simp [Aggregate.Iop.drop, add_assoc]

theorem eq_table_part (s : Slice El) (e : El) {P : ℕ → E4} {o n : ℕ} (h : Part s.val P o n) (hn : n ≤ 31)
    (he : toE4 e = 1) : field.eq_table s e ⦃ v => Tab v.val (2 ^ n) (eqv n (drop o P)) ⦄ := by
  have hl : s.length = n := h.1
  refine spec_mono (Field.eq_table_spec s e (by omega)) fun v hv => ⟨?_, fun i hi => ?_⟩
  · simpa [Field.length_eqTab, hl] using congrArg List.length hv
  · rw [pt4, hv, hl, he]
    exact (Field.pt_eqTab _ _ hi).trans ((one_mul _).trans (Field.eqv_congr h.2 i))

theorem outer_part (L : TermList E4) (P : ℕ → E4) (rb : ℕ) (hrb : rb ≤ 6) (sel lo col : alloc.vec.Vec El)
    (h1 : Tab sel.val (2 ^ 2) (eqv 2 (drop (L.MU + L.M) P))) (h2 : Tab lo.val (2 ^ rb) (eqv rb (drop L.MU P)))
    (h3 : Tab col.val (2 ^ 6) (eqv 6 (drop 0 P))) :
    outer_table sel.deref lo.deref col.deref ⦃ v => OuterOk L P rb v.val ⦄ := by
  have p : 2 ^ rb ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) hrb
  refine spec_mono (outer_table_spec _ _ _ (by simp [deref_val, h1.1]) (by simp [deref_val, h2.1]; omega)
    (by simp [deref_val, h3.1])) fun v hv => ?_
  simp only [deref_val, Slice.length] at hv
  have a1 : (sel.val.map toE4).length = 4 := by simp [h1.1]
  have a2 : (lo.val.map toE4).length = 2 ^ rb := by simp [h2.1]
  have a3 : (col.val.map toE4).length = 64 := by simp [h3.1]
  rw [h1.1] at hv
  refine ⟨?_, fun s hs r hr c hc => ?_⟩
  · have := congrArg List.length hv
    rw [List.length_map, outerBlocks_length _ _ _ (by omega), a2, a3] at this
    exact this
  · have := pt_outerBlocks (sel.val.map toE4) (lo.val.map toE4) (col.val.map toE4) (s := s) (a2 ▸ hr) (a3 ▸ hc)
      (n := 2 ^ 2) (by omega) (by omega)
    rw [a2, a3, ← hv] at this
    refine this.trans ?_
    have e : drop 0 P = P := funext fun k => by simp [drop]
    rw [TermList.low, ← h1.2 s hs, ← h2.2 r hr, ← e, ← h3.2 c hc]
    rfl

theorem cast32 (x : U32) : (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have : x.val < 2 ^ 32 := by scalar_tac
  rcases System.Platform.numBits_eq with e | e <;> simp only [UScalarTy.numBits, e] <;> omega

theorem tables_spec (t : table.terms.Terms 4#usize) (p : Slice El) (h : (absTerms t).Formed) :
    Terms.tables t p ⦃ r =>
      if p.length = t.mu_max.val + t.m_max.val + 2 + t.lty.val then ∃ tb, r = .Ok tb ∧ TabOk (absTerms t) (pt4 p.val) tb
      else ∃ e, r = .Err e ⦄ := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := h
  have hmax : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  have eMU : (absTerms t).MU = t.mu_max.val := rfl
  have eM : (absTerms t).M = t.m_max.val := rfl
  have eT : (absTerms t).lty = t.lty.val := rfl
  have eN : (absTerms t).types.length = t.types.length := by simp [absTerms]
  generalize absTerms t = L at *
  unfold Terms.tables
  simp only [Std.lift, bind_tc_ok]
  have c1 := cast32 t.mu_max
  have c2 := cast32 t.m_max
  have c3 := cast32 t.lty
  generalize UScalar.cast .Usize t.mu_max = mu at c1 ⊢
  generalize UScalar.cast .Usize t.m_max = m at c2 ⊢
  generalize UScalar.cast .Usize t.lty = lty at c3 ⊢
  rw [if_neg (by scalar_tac), if_neg (by scalar_tac), if_neg (by scalar_tac), if_neg (by scalar_tac),
    if_neg (by scalar_tac)]
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  by_cases hp : p.length = t.mu_max.val + t.m_max.val + 2 + t.lty.val
  swap
  · rw [if_pos (by scalar_tac)]
    exact (spec_ok _).2 (by rw [if_neg hp]; exact ⟨_, rfl⟩)
  rw [if_neg (by scalar_tac)]
  simp only [if_pos hp]
  have W := Part.whole p.val
  generalize pt4 p.val = P at W ⊢
  step as ⟨pc, rest, _, _, hpc, hrest⟩
  have Pc : Part pc.val P 0 L.MU := by rw [hpc, c1, eMU]; exact W.take (by scalar_tac)
  have Rest : Part rest.val P L.MU (L.M + 2 + L.lty) := by
    have := W.drop mu.val
    rw [← hrest, zero_add, c1, ← eMU] at this
    convert this using 1; scalar_tac
  have := Rest.1
  step as ⟨pr, rest1, _, _, hpr, hrest1⟩
  have Pr : Part pr.val P L.MU L.M := by rw [hpr, c2, ← eM]; exact Rest.take (by omega)
  have Rest1 : Part rest1.val P (L.MU + L.M) (2 + L.lty) := by
    have := Rest.drop m.val
    rw [← hrest1, c2, ← eM] at this
    convert this using 1; omega
  have := Rest1.1
  step as ⟨ps, pt, _, _, hps, hpt⟩
  have Ps : Part ps.val P (L.MU + L.M) 2 := by rw [hps]; exact Rest1.take (by simp)
  have Pt : Part pt.val P (L.MU + L.M + 2) L.lty := by
    have := Rest1.drop 2
    rw [hpt]; simpa using this
  have := Pc.1
  have := Pr.1
  step as ⟨s, hs, _⟩
  step as ⟨e0, he0⟩
  refine spec_bind (eq_table_part s e0 (P := P) (o := 0) (n := 6) (by rw [hs]; simpa [List.slice] using Pc.take h1)
    (by omega) he0) fun col hcol => ?_
  step as ⟨e1, he1⟩
  refine spec_bind (eq_table_part ps e1 Ps (by omega) he1) fun sel hsel => ?_
  step as ⟨s1, hs1, _⟩
  step as ⟨e2, he2⟩
  refine spec_bind (eq_table_part s1 e2 (P := P) (o := L.MU) (n := 5)
    (by rw [hs1]; simpa [List.slice] using Pr.take (m := 5) (by omega)) (by omega) he2) fun lo5 hlo5 => ?_
  step as ⟨s2, hs2, _⟩
  step as ⟨e3, he3⟩
  refine spec_bind (eq_table_part s2 e3 (P := P) (o := L.MU) (n := 6)
    (by rw [hs2]; simpa [List.slice] using Pr.take h3) (by omega) he3) fun lo6 hlo6 => ?_
  step as ⟨v2, hv2⟩
  obtain rfl : v2 = lo5 := by simpa [Array.make] using hv2
  refine spec_bind (outer_part L P 5 (by omega) _ _ _ hsel hlo5 hcol) fun o5 ho5 => ?_
  step as ⟨v4, hv4⟩
  obtain rfl : v4 = lo6 := by simpa [Array.make] using hv4
  refine spec_bind (outer_part L P 6 (by omega) _ _ _ hsel hlo6 hcol) fun o6 ho6 => ?_
  step as ⟨s9, hs9, _⟩
  step as ⟨e4, he4⟩
  refine spec_bind (eq_table_part s9 e4 (hs9 ▸ Pc.drop 6) (by omega) he4) fun chi hchi => ?_
  step as ⟨s10, hs10, _⟩
  step as ⟨e5, he5⟩
  refine spec_bind (eq_table_part s10 e5 (hs10 ▸ Pr.drop 5) (by omega) he5) fun r5 hr5 => ?_
  step as ⟨s11, hs11, _⟩
  step as ⟨e6, he6⟩
  refine spec_bind (eq_table_part s11 e6 (hs11 ▸ Pr.drop 6) (by omega) he6) fun r6 hr6 => ?_
  have lt : pt.length = L.lty := Pt.1
  refine spec_bind (type_table_spec pt _ (by omega)) fun ty hty => (spec_ok _).2 ⟨_, rfl, ?_, ?_, ?_, ?_⟩
  · exact hchi
  · intro j hj
    have : j < 2 := by simpa using hj
    interval_cases j
    · exact hr5
    · exact hr6
  · intro j hj
    have : j < 2 := by simpa using hj
    interval_cases j
    · exact ho5
    · exact ho6
  · refine ⟨hty.1.trans (by simp [eN]), fun i hi => (hty.2 i (by simpa [eN] using hi)).trans ?_⟩
    rw [lt]
    exact Field.eqv_congr Pt.2 i

end Refine.Aggregate.Table.Eval
