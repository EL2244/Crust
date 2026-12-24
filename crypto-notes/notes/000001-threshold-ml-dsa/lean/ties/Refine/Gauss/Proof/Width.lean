import Refine.Gauss.Proof.Ladder
import Refine.Gauss.Proof.Table
import Refine.Gauss.Proof.Weights
/-! # Ladder, Table and the patterns -/
set_option linter.unusedSimpArgs false
namespace Refine.Gauss
open Aeneas Aeneas.Std Result Aeneas.Std.WP gauss Finset Rust Rime.Lemmas.Sampler

theorem blk_table {v : ℕ × ℕ} (h : Allowed v) : tableOf (weights v.1 v.2) = some ((blk v.1 v.2).thr, (blk v.1 v.2).al) ∧
    ∀ c < 256, 0 ≤ (blk v.1 v.2).thr.getD c 0 ∧ (blk v.1 v.2).thr.getD c 0 < 2 ^ 96 ∧ (blk v.1 v.2).al.getD c 0 < 256 := by
  obtain ⟨thr, al, ht, -, -, hb, -⟩ := alias_exact _ (WAll.weightsOK_all _ _ h.1 h.2.1 h.2.2)
  have e1 : (blk v.1 v.2).thr = thr := by unfold blk; dsimp only; rw [ht, Option.getD_some]
  have e2 : (blk v.1 v.2).al = al := by unfold blk; dsimp only; rw [ht, Option.getD_some]
  rw [e1, e2]
  exact ⟨ht, hb⟩
theorem blk_m (num den : ℕ) : (blk num den).m = ladder num den := by unfold blk; dsimp only
theorem narrow_blk {v : ℕ × ℕ} (h : Allowed v) : Narrow (blk v.1 v.2) := by
  refine ⟨?_, fun l => ?_, (blk_table h).2⟩ <;> rw [blk_m]
  · rw [ladder_len]; exact ladderJ_le h
  · exact ladder_small _ _ l

theorem bit_spec (x : U128) (b : Usize) (h : b.val < 128) :
    width.bit x b ⦃ r => r.val = (x.val.testBit b.val).toNat ⦄ := by
  unfold width.bit
  step as ⟨i, hi⟩
  simp only [Std.lift, bind_tc_ok, spec_ok]
  have : (i &&& 1#u128).val = i.val % 2 := Scalar.and_low (k := 1) rfl
  rw [UScalar.cast_val_eq, this, hi, Nat.toNat_testBit, Nat.shiftRight_eq_div_pow]
  simp; omega
theorem four_bits (a b c d : Bool) (j : ℕ) (hj : j < 4) :
    ((a.toNat + 2 * b.toNat + 4 * c.toNat + 8 * d.toNat) % 16).testBit j = [a, b, c, d].getD j false := by
  revert a b c d; interval_cases j <;> decide
theorem row_spec (entry : Array U128 256#usize) (b : Usize) (h : b.val < 128) : width.row entry b
    ⦃ r => ∀ c < 256, ((r.val[c / 4]!).val % 16).testBit (c % 4) = (entry.val[c]!).val.testBit b.val ⦄ := by
  unfold width.row width.row_loop
  refine range_loop _ 64 (fun i (r : Array U8 64#usize) => ∀ c < 4 * i,
    ((r.val[c / 4]!).val % 16).testBit (c % 4) = (entry.val[c]!).val.testBit b.val) _ ⟨0#usize, 64#usize⟩ _ rfl (by simp)
    (by simp) ?_ ?_
  · rintro k it it' r hk e hr
    simp only [width.row_loop.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    step with at_spec as ⟨x0, h0⟩
    refine spec_bind (bit_spec x0 b h) fun y0 g0 => ?_
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step with at_spec as ⟨x1, h1⟩
    refine spec_bind (bit_spec x1 b h) fun y1 g1 => ?_
    have := Bool.toNat_le (x0.val.testBit b.val); have := Bool.toNat_le (x1.val.testBit b.val)
    step as ⟨z1, k1⟩
    step as ⟨s1, t1⟩
    step as ⟨i9, hi9⟩
    step as ⟨i10, hi10⟩
    step with at_spec as ⟨x2, h2⟩
    refine spec_bind (bit_spec x2 b h) fun y2 g2 => ?_
    have := Bool.toNat_le (x2.val.testBit b.val)
    step as ⟨z2, k2⟩
    step as ⟨s2, t2⟩
    step as ⟨i15, hi15⟩
    step as ⟨i16, hi16⟩
    step with at_spec as ⟨x3, h3⟩
    refine spec_bind (bit_spec x3 b h) fun y3 g3 => ?_
    have := Bool.toNat_le (x3.val.testBit b.val)
    step as ⟨z3, k3⟩
    step as ⟨s3, t3⟩
    step with put_spec as ⟨a, ha⟩
    refine ⟨_, rfl, fun c hc => ?_⟩
    rw [ha]
    split_ifs with q
    · rw [t3, t2, t1, k3, k2, k1, g0, g1, g2, g3, four_bits _ _ _ _ _ (Nat.mod_lt _ (by decide)), h0, h1, h2, h3,
        hi16, hi15, hi10, hi9, hi4, hi3, hi, ← q]
      have hc4 : c % 4 < 4 := Nat.mod_lt _ (by decide)
      obtain ⟨j, hj⟩ : ∃ j, c % 4 = j := ⟨_, rfl⟩
      have ec : c = 4 * (c / 4) + j := by omega
      rw [hj] at hc4 ⊢
      conv_rhs => rw [ec]
      interval_cases j <;> rfl
    · exact hr c (by omega)
  · rintro it r e hr
    simp only [width.row_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, hr⟩
theorem patterns_spec (entry : Array U128 256#usize) (p : Array (Array U8 64#usize) 104#usize) :
    width.Width.new_loop ⟨0#usize, width.ENTRY_BITS⟩ entry p ⦃ r => ∀ b < 104, ∀ c < 256,
      (((r.val[b]!).val[c / 4]!).val % 16).testBit (c % 4) = (entry.val[c]!).val.testBit b ⦄ := by
  unfold width.Width.new_loop
  refine range_loop _ 104 (fun i (r : Array (Array U8 64#usize) 104#usize) => ∀ b < i, ∀ c < 256,
    (((r.val[b]!).val[c / 4]!).val % 16).testBit (c % 4) = (entry.val[c]!).val.testBit b) _ _ p
    (by unfold width.ENTRY_BITS; rfl) (by simp) (by simp) ?_ ?_
  · rintro k it it' r hk e hr
    simp only [width.Width.new_loop.body, e, bind_tc_ok]
    refine spec_bind (row_spec entry k (by omega)) fun a ha => ?_
    step with put_spec as ⟨a1, h1⟩
    refine ⟨_, rfl, fun b hb c hc => ?_⟩
    rw [h1]
    split_ifs with q
    · rw [q]; exact ha c hc
    · exact hr b (by omega) c hc
  · rintro it r e hr
    simp only [width.Width.new_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, hr⟩

theorem sum_getD (m : List ℕ) (few : m.length ≤ 12) (g : ℕ → ℕ) :
    ∑ l ∈ range 12, m.getD l 0 * g l = ∑ l ∈ range m.length, m.getD l 0 * g l :=
  (sum_subset (range_subset_range.2 few) fun l _ hl => by
    rw [List.getD_eq_default _ _ (by simpa using hl), Nat.zero_mul]).symm
theorem sum_all (m : List ℕ) : ∑ l ∈ range m.length, m.getD l 0 = m.sum := by
  induction m with
  | nil => rfl
  | cons x m ih => rw [List.length_cons, sum_range_succ', List.sum_cons, ← ih, add_comm]; rfl

/-- Width::new for any table whose parts the single functions give. -/
theorem new_core (num den : U64) (B : Blk) (hB : Narrow B) (h0 : 0 < den.val) (h1 : den.val ≤ 4 * num.val)
    (h2 : num.val ≤ 8321499136 * den.val)
    (hl : ∀ n d : U128, n.val = num.val → d.val = den.val → width.count_levels n d ⦃ j => j.val = B.m.length ⦄)
    (hm : ∀ (n d : U128) (j : Usize), n.val = num.val → d.val = den.val → j.val = B.m.length →
      width.make_ladder n d j ⦃ m => ∀ l < 12, (m.val[l]!).val = B.m.getD l 0 ⦄)
    (ht : ∀ m : Slice U8, m.val.map (·.val) = B.m → (do
      let a ← weights.weights num den m
      width.table a) ⦃ e => ∀ c < 256, (e.val[c]!).val = entryOf B c ⦄) :
    width.Width.new num den ⦃ w => WidthIs w B ⦄ := by
  have few := hB.few
  have en := core.convert.num.FromU128U64.from_val_eq num
  have ed := core.convert.num.FromU128U64.from_val_eq den
  have bn : num.val < 2 ^ 64 := num.bv.isLt
  have bd : den.val < 2 ^ 64 := den.bv.isLt
  unfold width.Width.new
  simp only [Std.lift, bind_tc_ok]
  generalize core.convert.num.FromU128U64.from num = n at en ⊢
  generalize core.convert.num.FromU128U64.from den = d at ed ⊢
  step
  step as ⟨i, hi⟩
  step
  step as ⟨i1, e1⟩
  have e1' : i1.val = 8321499136 := by rw [e1]; simp [U128.size, U128.numBits]
  have : i1.val * d.val ≤ 8321499136 * 2 ^ 64 := by rw [e1']; omega
  step as ⟨i2, e2⟩
  rw [e1'] at e2
  step
  refine spec_bind (hl n d en ed) fun j hj => ?_
  refine spec_bind (hm n d j en ed hj) fun m em => ?_
  refine spec_bind (sums_spec m (B.m.getD · 0) em hB.small) ?_
  rintro ⟨bits, most⟩ ⟨eb, eo⟩
  dsimp only at eb eo ⊢
  step as ⟨s, hs, hs'⟩
  have es : s.val.map (·.val) = B.m := by
    have ls : s.val.length = B.m.length := by rw [← hj]; simpa using hs'
    refine List.ext_getElem (by rw [List.length_map, ls]) fun l a b => ?_
    rw [List.getElem_map, ← List.getD_eq_getElem _ 0 b, ← em l (by omega), ← getElem!_pos s.val l (ls ▸ b), hs]
    simp [List.slice, List.getElem!_eq_getElem?_getD, List.getElem?_take, hj, b]
  rw [← bind_assoc]
  refine spec_bind (ht s es) fun e he => ?_
  refine spec_bind (patterns_spec e _) fun p hp => ?_
  have mo : (most.val : ℤ) = ∑ l ∈ range B.m.length, (B.m.getD l 0 : ℤ) * 2 ^ l := by
    rw [eo, sum_getD _ few]; push_cast; rfl
  have ml := most_le few hB.small
  step as ⟨i3, e3⟩
  have e3' : i3.val = 2 ^ 23 := by rw [e3]; simp [U32.size, U32.numBits]
  step as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  refine ⟨hB, hj, em, ?_, ?_, fun b hb c hc => by rw [← he c hc]; exact hp b hb c hc⟩ <;> dsimp only
  · rw [eb, ← sum_all]; simpa using sum_getD _ few fun _ => 1
  · rw [half_div, ← mo]; omega
theorem width_spec (num den : U64) (h : Allowed (num.val, den.val)) :
    width.Width.new num den ⦃ w => WidthIs w (blk num.val den.val) ⦄ := by
  have bd : den.val < 2 ^ 64 := den.bv.isLt
  refine new_core num den _ (narrow_blk h) h.1 h.2.1 h.2.2 (fun n d en ed => ?_) (fun n d j en ed hj => ?_) fun m hm => ?_
  · refine spec_mono (levels_spec n d (ed ▸ bd) (by rw [en, ed]; exact h.2.2)) fun j hj => ?_
    rw [hj, en, ed, blk_m, ladder_len]
  · rw [blk_m, ladder_len] at hj
    rw [blk_m, ← en, ← ed]
    exact ladder_spec n d j (ed ▸ bd) (by rw [hj, en, ed]) (hj ▸ ladderJ_le h)
  · rw [blk_m] at hm
    exact spec_bind (weights_spec num den m h hm) fun a ha =>
      table_spec a _ _ _ (WAll.weightsOK_all _ _ h.1 h.2.1 h.2.2) ha (blk_table h).1

end Refine.Gauss
