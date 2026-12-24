import Refine.Pingo.Proof.Engine.Check.Batch
import Refine.Pingo.Proof.Engine.Check.Wide
/-! # The values at the nodes -/
noncomputable section
namespace Refine.Pingo.Eng
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Engine (Bit Triple up)
open Finset (range)
open pingo.engine
variable (τ : Tower)

abbrev LeafOne := Std.Array (Std.Array U64 1#usize) 27#usize
def sumsVal (s : Std.Array (Std.Array U32 8#usize) 15#usize) : τ.E := ∑ e ∈ range 15, τ.z ^ e * ∑ i ∈ range 8, plane τ (g2 s e i).val
theorem add_inner_small_spec (p : LeafOne) (x m : Runs) {y} (hm : IsMasks τ m y) (hp : Below p.val 32) : check.add_inner_small p x m ⦃ r =>
    Below r.val 32 ∧ rows τ r.val 0 15 0 = rows τ p.val 0 15 0 + ∑ i ∈ range 32, runAt τ x i * y i ⦄ := by
  have l4 (s) (k c d : Usize) (hk : k.val + 8 ≤ 32) (hc : c.val < 8) (hd : d.val < 8) :
      check.add_inner_small_loop0_loop0_loop0_loop0 ⟨0#usize, 8#usize⟩ x m s k c d ⦃ r =>
        sumsVal τ r = sumsVal τ s + ∑ i ∈ range 8, τ.z ^ d.val * plane τ (g2 x d.val (k.val + i)).val * (bitE τ (g2 m c.val (k.val + i)).val 0 * τ.z ^ c.val) ⦄ := by
    unfold check.add_inner_small_loop0_loop0_loop0_loop0
    refine index_loop _ (fun q r => sumsVal τ r = sumsVal τ s + ∑ i ∈ range q, τ.z ^ d.val * plane τ (g2 x d.val (k.val + i)).val *
      (bitE τ (g2 m c.val (k.val + i)).val 0 * τ.z ^ c.val)) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro i it it' r hi e ih
      have hi : i.val < 8 := by simpa using hi
      simp only [check.add_inner_small_loop0_loop0_loop0_loop0.body, e, bind_tc_ok, lift]
      step as ⟨a, ha⟩
      iterate 2 (step with idx as ⟨_, h0⟩; subst h0)
      step as ⟨b, hb⟩
      iterate 2 (step with idx as ⟨_, h0⟩; subst h0)
      step as ⟨f, hf⟩
      iterate 2 (step with idx as ⟨_, h0⟩; subst h0)
      step with idx_mut as ⟨u, bk, hu, h0⟩; subst h0
      step with upd as ⟨v, hv⟩
      refine ⟨_, rfl, ?_⟩
      have key : sumsVal τ (r.set f v) = sumsVal τ r + τ.z ^ f.val * plane τ ((g2 x d.val a.val).val &&& (g2 m c.val b.val).val) := by
        have one (e : ℕ) (j : ℕ) : plane τ (g2 (r.set f v) e j).val = plane τ (g2 r e j).val +
            if e = f.val ∧ j = i.val then plane τ ((g2 x d.val a.val).val &&& (g2 m c.val b.val).val) else 0 := by
          rw [g2_row _ _ (by simp; omega)]
          split
          · subst e
            rw [hv, row_set _ _ (by simpa using hi)]
            split
            · subst j; rw [if_pos ⟨rfl, rfl⟩, UScalar.val_xor, UScalar.val_and, plane_xor]; rfl
            · rw [if_neg (by omega), add_zero, hu, g2]
          · rw [if_neg (by omega), add_zero]
        simp only [sumsVal, one, Finset.sum_add_distrib, mul_add, ite_and]
        congr 1
        rw [Finset.sum_eq_single f.val (fun e _ h => by simp [h]) (fun h => absurd (Finset.mem_range.2 (by omega)) h)]
        simp [hi]
      rw [key, ih, Finset.sum_range_succ, plane_mask τ _ (g2 m c.val b.val).val (U32.lt_succ_max _) (hm.1 _ hc _ (by omega)), ha, hb, hf]; ring
    · intro it it' r e ih
      simp only [check.add_inner_small_loop0_loop0_loop0_loop0.body, e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, ih⟩
  have l3 (s) (k c : Usize) (hk : k.val + 8 ≤ 32) (hc : c.val < 8) : check.add_inner_small_loop0_loop0_loop0 ⟨0#usize, 8#usize⟩ x m s k c ⦃ r =>
      sumsVal τ r = sumsVal τ s + ∑ i ∈ range 8, runAt τ x (k.val + i) * (bitE τ (g2 m c.val (k.val + i)).val 0 * τ.z ^ c.val) ⦄ := by
    unfold check.add_inner_small_loop0_loop0_loop0
    refine index_loop _ (fun q r => sumsVal τ r = sumsVal τ s + ∑ i ∈ range 8, (∑ d ∈ range q, τ.z ^ d * plane τ (g2 x d (k.val + i)).val) *
      (bitE τ (g2 m c.val (k.val + i)).val 0 * τ.z ^ c.val)) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro d it it' r hd e ih
      simp only [check.add_inner_small_loop0_loop0_loop0.body, e, bind_tc_ok]
      step with l4 r k c d hk hc (by simpa using hd) as ⟨r', hr⟩
      refine ⟨_, rfl, ?_⟩
      rw [hr, ih, add_assoc, ← Finset.sum_add_distrib]
      exact congrArg _ (Finset.sum_congr rfl fun i _ => by rw [Finset.sum_range_succ _ d.val, add_mul])
    · intro it it' r e ih
      simp only [check.add_inner_small_loop0_loop0_loop0.body, e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, ih⟩
  have l2 (s) (k : Usize) (hk : k.val + 8 ≤ 32) : check.add_inner_small_loop0_loop0 ⟨0#usize, 8#usize⟩ x m s k ⦃ r =>
      sumsVal τ r = sumsVal τ s + ∑ i ∈ range 8, runAt τ x (k.val + i) * y (k.val + i) ⦄ := by
    unfold check.add_inner_small_loop0_loop0
    refine index_loop _ (fun q r => sumsVal τ r = sumsVal τ s + ∑ i ∈ range 8, runAt τ x (k.val + i) *
      ∑ c ∈ range q, bitE τ (g2 m c (k.val + i)).val 0 * τ.z ^ c) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro c it it' r hc e ih
      simp only [check.add_inner_small_loop0_loop0.body, e, bind_tc_ok]
      step with l3 r k c hk (by simpa using hc) as ⟨r', hr⟩
      refine ⟨_, rfl, ?_⟩
      rw [hr, ih, add_assoc, ← Finset.sum_add_distrib]
      exact congrArg _ (Finset.sum_congr rfl fun i _ => by rw [Finset.sum_range_succ _ c.val, mul_add])
    · intro it it' r e ih
      simp only [check.add_inner_small_loop0_loop0.body, e, bind_tc_ok, spec_ok]
      refine ⟨_, rfl, ih.trans (congrArg _ (Finset.sum_congr rfl fun i hi => congrArg _ (hm.2 _ ?_)))⟩
      have := Finset.mem_range.1 hi; omega
  have l1 (s) : check.add_inner_small_loop0 ⟨⟨0#usize, check.SIDE⟩, 8#usize⟩ x m s ⦃ r => sumsVal τ r = sumsVal τ s + ∑ i ∈ range 32, runAt τ x i * y i ⦄ := by
    unfold check.add_inner_small_loop0
    refine Sq.step_loop _ (fun q r => 8 ∣ q ∧ sumsVal τ r = sumsVal τ s + ∑ i ∈ range q, runAt τ x i * y i) _ _ _ _ _ (by simp) (by simp) (by simp) ?_ ?_
    · rintro k it it' r hk e ⟨i0, ih⟩
      rw [side] at hk ⊢
      simp only [check.add_inner_small_loop0.body, e, bind_tc_ok]
      step with l2 r k (by omega) as ⟨r', hr⟩
      rw [show min (k.val + (8#usize).val) 32 = k.val + 8 by simp; omega]
      exact ⟨_, rfl, by omega, by rw [hr, ih, Finset.sum_range_add, add_assoc]⟩
    · rintro it it' r e ⟨_, ih⟩
      simp only [check.add_inner_small_loop0.body, e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, by rw [ih, side]⟩
  have k2 (s) (o : LeafOne) (c : Usize) (hc : c.val < 15) (ho : Below o.val 32) : check.add_inner_small_loop1_loop0 ⟨0#usize, 8#usize⟩ o s c ⦃ r =>
      Below r.val 32 ∧ ∀ e, poly τ (at2 r.val e 0) = poly τ (at2 o.val e 0) + if e = c.val then ∑ i ∈ range 8, plane τ (g2 s e i).val else 0 ⦄ := by
    unfold check.add_inner_small_loop1_loop0
    refine index_loop _ (fun q (r : LeafOne) => Below r.val 32 ∧ ∀ e, poly τ (at2 r.val e 0) = poly τ (at2 o.val e 0) +
      if e = c.val then ∑ i ∈ range q, plane τ (g2 s e i).val else 0) _ _ _ _ (by simp) ⟨ho, by simp⟩ ?_ ?_
    · rintro i it it' r hi e ⟨i1, ih⟩
      have hi : i.val < 8 := by simpa using hi
      simp only [check.add_inner_small_loop1_loop0.body, e, bind_tc_ok, lift]
      iterate 4 (step with idx as ⟨_, h0⟩; subst h0)
      step with idx_mut as ⟨u, bk, hu, h0⟩; subst h0
      step with upd as ⟨v, hv⟩
      have lt : (g2 s c.val i.val).val < 2 ^ 32 := U32.lt_succ_max _
      have one (e : ℕ) : at2 (r.set c v).val e 0 = if e = c.val then at2 r.val e 0 ^^^ (g2 s c.val i.val).val else at2 r.val e 0 := by
        have := g2_row r c (by simp; omega) v e 0
        rw [at2, ← g2, this]
        split
        · subst e
          rw [hv, row_set _ _ (by simp), if_pos (show 0 = (0#usize).val from rfl), UScalar.val_xor, UScalar.cast_val_eq,
            Nat.mod_eq_of_lt (a := ((s.val[c.val]!).val[i.val]!).val) (lt.trans (by simp [UScalarTy.numBits]))]; rfl
        · rfl
      refine ⟨_, rfl, fun e he k hk => ?_, fun e => ?_⟩
      · obtain rfl : k = 0 := by simpa using hk
        rw [one]; split
        exacts [Nat.xor_lt_two_pow (i1 e he 0 hk) lt, i1 e he 0 hk]
      · rw [one]
        split
        · subst e; rw [poly_xor, ih, if_pos rfl, poly_plane τ lt, Finset.sum_range_succ, add_assoc]
        · rw [ih, if_neg ‹_›]
    · intro it it' r e ih
      simp only [check.add_inner_small_loop1_loop0.body, e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, ih⟩
  unfold check.add_inner_small
  simp only [steps check.SIDE 8#usize (by simp), bind_tc_ok]
  step with l1 as ⟨s, hs⟩
  have z : sumsVal τ (Array.repeat 15#usize (Array.repeat 8#usize 0#u32)) = 0 := Finset.sum_eq_zero fun e he => by
    rw [Finset.sum_eq_zero fun i hi => by
      rw [g2_repeat (N := 8#usize) (M := 15#usize) _ _ _ (Finset.mem_range.1 he) (Finset.mem_range.1 hi)]; exact plane_zero τ, mul_zero]
  rw [z, zero_add] at hs
  unfold check.add_inner_small_loop1
  refine index_loop _ (fun q (r : LeafOne) => Below r.val 32 ∧ ∀ e, poly τ (at2 r.val e 0) = poly τ (at2 p.val e 0) +
    if e < q then ∑ i ∈ range 8, plane τ (g2 s e i).val else 0) _ _ _ _ (by simp) ⟨hp, by simp⟩ ?_ ?_
  · rintro c it it' r hc e ⟨i1, ih⟩
    simp only [check.add_inner_small_loop1.body, e, bind_tc_ok]
    step with k2 s r c (by simpa using hc) i1 as ⟨r', h1, h2⟩
    refine ⟨_, rfl, h1, fun f => ?_⟩
    rw [h2, ih]
    by_cases q : f = c.val
    · rw [if_neg (by omega), if_pos q, if_pos (by omega), add_zero]
    · rw [if_neg q, add_zero]; congr 2; simp; omega
  · rintro it it' r e ⟨i1, ih⟩
    simp only [check.add_inner_small_loop1.body, e, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, i1, ?_⟩
    rw [← hs, rows, rows, sumsVal, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun f hf => by rw [zero_add, ih, if_pos (show f < (15#usize).val from Finset.mem_range.1 hf), mul_add]

def leafVal (wide : Bool) (l : LeafOne) : τ.E := if wide then leavesAt τ l.val 0 else rows τ l.val 0 15 0
def LeafOk (wide : Bool) (l : LeafOne) : Prop := wide = false → Below l.val 32
def RightRun (wide : Bool) (r : Runs) (y : ℕ → τ.E) : Prop := if wide then ∀ i < 32, runAt τ r i = y i else IsMasks τ r y
theorem RightRun.congr {τ wide r y y'} (h : RightRun τ wide r y) (e : ∀ i < 32, y i = y' i) : RightRun τ wide r y' := by
  cases wide
  exacts [⟨h.1, fun i hi => (h.2 i hi).trans (e i hi)⟩, fun i hi => (h i hi).trans (e i hi)]
theorem add_any (wide : Bool) (l : LeafOne) (x r : Runs) {X Y : ℕ → τ.E} (hl : LeafOk wide l) (hx : ∀ i < 32, runAt τ x i = X i) (hr : RightRun τ wide r Y) :
    (if wide then check.add_inner l x r else check.add_inner_small l x r) ⦃ o => LeafOk wide o ∧
      leafVal τ wide o = leafVal τ wide l + ∑ i ∈ range 32, X i * Y i ⦄ := by
  cases wide
  · exact spec_mono (add_inner_small_spec τ l x r hr (hl rfl)) fun o ho => ⟨fun _ => ho.1, ho.2.trans (congrArg _
      (Finset.sum_congr rfl fun i hi => by rw [hx i (Finset.mem_range.1 hi)]))⟩
  · exact spec_mono (add_inner_spec τ l x r) fun o ho => ⟨nofun, ho.trans (congrArg _
      (Finset.sum_congr rfl fun i hi => by rw [hx i (Finset.mem_range.1 hi), hr i (Finset.mem_range.1 hi)]))⟩
theorem scaled_any (wide : Bool) {a x : Runs} {u y} (ha : RightRun τ wide a u) (hx : RightRun τ wide x y) (s : U8) :
    check.add_scaled a x s ⦃ r => RightRun τ wide r fun i => u i + τ.byte s.val * y i ⦄ := by
  cases wide
  · exact add_scaled_masks τ ha hx s
  · exact spec_mono (add_scaled_spec τ a x s) fun r hr i hi => by rw [hr i hi, ha i hi, hx i hi]
theorem right_runs_spec {y n Y} (h : IsRight τ y n Y) (wide : Bool) (hw : wide = false ↔ IsSmall y) (s k : Usize) (hs : s.val ≤ n) (hk : k.val ≤ 32) :
    check.Right.runs y s k ⦃ r => RightRun τ wide r fun i => if i < k.val then Y (s.val + i) else 0 ⦄ := by
  cases y with
  | Small y => obtain rfl := hw.2 trivial; exact small_runs_of τ h s k hs hk
  | Wide v =>
    obtain rfl : wide = true := by cases wide; exacts [(hw.1 rfl).elim, rfl]
    exact vector_runs_spec τ h s k hk
theorem lag_node {b j m : ℕ} (hb : b ≤ 8) (hj : j < b) (hm : m < b) : Engine.lag τ.byte b j (τ.byte m) = if j = m then 1 else 0 := by
  unfold Engine.lag
  split
  · subst j
    refine Finset.prod_eq_one fun k hk => div_self (sub_ne_zero.2 fun e => ?_)
    have := Finset.mem_erase.1 hk
    exact this.1 (byte_inj τ (by omega) (by have := Finset.mem_range.1 this.2; omega) e).symm
  · exact Finset.prod_eq_zero (i := m) (Finset.mem_erase.2 ⟨Ne.symm ‹_›, Finset.mem_range.2 hm⟩) (by simp)
theorem scale_table (b : Usize) (hb : 2 ≤ b.val ∧ b.val ≤ 8) (e : Usize) (he : e.val = b.val - 1) (s : alloc.vec.Vec U8) (hs : s.length = e.val * b.val) :
    check.Claim.values_loop0 ⟨0#usize, e⟩ b s ⦃ r => r.length = e.val * b.val ∧
      ∀ m < e.val, ∀ j < b.val, τ.byte (r.val[m * b.val + j]!).val = Engine.lag τ.byte b.val j (τ.byte (b.val + m)) ⦄ := by
  have big := @usize_big
  have inner (o : alloc.vec.Vec U8) (m : Usize) (hm : m.val < e.val) (ho : o.length = e.val * b.val) :
      check.Claim.values_loop0_loop0 ⟨0#usize, b⟩ b o m ⦃ r => r.length = e.val * b.val ∧ (∀ i < m.val * b.val, r.val[i]! = o.val[i]!) ∧
        ∀ j < b.val, τ.byte (r.val[m.val * b.val + j]!).val = Engine.lag τ.byte b.val j (τ.byte (b.val + m.val)) ⦄ := by
    have fit : m.val * b.val + b.val ≤ e.val * b.val := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hm
    have top : e.val * b.val ≤ 8 * 8 := Nat.mul_le_mul (by omega) hb.2
    unfold check.Claim.values_loop0_loop0
    refine index_loop _ (fun q (r : alloc.vec.Vec U8) => r.length = e.val * b.val ∧ (∀ i < m.val * b.val, r.val[i]! = o.val[i]!) ∧
      ∀ j < q, τ.byte (r.val[m.val * b.val + j]!).val = Engine.lag τ.byte b.val j (τ.byte (b.val + m.val))) _ _ _ _ (by simp) ⟨ho, by simp, by simp⟩ ?_ ?_
    · rintro j it it' r hj e' ⟨i1, i2, i3⟩
      simp only [check.Claim.values_loop0_loop0.body, e', bind_tc_ok, lift]
      step as ⟨a, ha⟩
      step with weight_spec τ j b _ hj (by omega) as ⟨w, hw⟩
      step as ⟨p, hp⟩
      step as ⟨q, hq⟩
      step as ⟨_, bk, _, h0⟩; subst h0
      rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega), ha] at hw
      have lq : q.val < r.val.length := by show _ < r.length; omega
      refine ⟨_, rfl, by simpa using i1, fun i hi => ?_, fun k hk => ?_⟩
      · rw [alloc.vec.Vec.set_val_eq, bang_set _ _ _ _ lq, if_neg (by omega), i2 i hi]
      · rw [alloc.vec.Vec.set_val_eq, bang_set _ _ _ _ lq]
        split
        · rw [hw, show k = j.val by omega]
        · exact i3 k (by omega)
    · rintro it it' r e' ih
      simp only [check.Claim.values_loop0_loop0.body, e', bind_tc_ok, spec_ok]
      exact ⟨_, rfl, ih⟩
  unfold check.Claim.values_loop0
  refine index_loop _ (fun q (r : alloc.vec.Vec U8) => r.length = e.val * b.val ∧
    ∀ m < q, ∀ j < b.val, τ.byte (r.val[m * b.val + j]!).val = Engine.lag τ.byte b.val j (τ.byte (b.val + m))) _ _ _ _ (by simp) ⟨hs, by simp⟩ ?_ ?_
  · rintro m it it' r hm e' ⟨i1, i2⟩
    simp only [check.Claim.values_loop0.body, e', bind_tc_ok]
    step with inner as ⟨r', h1, h2, h3⟩
    refine ⟨_, rfl, h1, fun k hk j hj => ?_⟩
    by_cases q : k = m.val
    · rw [q]; exact h3 j hj
    · have : k * b.val + b.val ≤ m.val * b.val := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
      rw [h2 _ (by omega)]; exact i2 k (by omega) j hj
  · rintro it it' r e' ih
    simp only [check.Claim.values_loop0.body, e', bind_tc_ok, spec_ok]
    exact ⟨_, rfl, ih⟩

end Refine.Pingo.Eng
