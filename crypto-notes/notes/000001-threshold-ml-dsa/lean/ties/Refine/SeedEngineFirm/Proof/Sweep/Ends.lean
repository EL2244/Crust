import Refine.SeedEngineFirm.Proof.Sweep.Acc
import Refine.SeedEngineFirm.Proof.Sweep.Layout
/-! # Empty sums, reductions, and the sums at the end -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Pass
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Classical Finset
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.firm.sweep (Logs Table Job Drawn Units)
open seed_engine.firm.sweep (Sums)
variable {m c n : ℕ} {J : Job} {s : Weights} {w : ℕ → Weights} {x : ℕ → ℕ → ℕ → ℕ} {I : Finset ℕ} {S : Sums} {e : small.Small} {L : Logs}

theorem pick5 (a b c d f k : Usize) (h : k.val < 5) : Array.index_usize (Array.make 5#usize [a, b, c, d, f]) k ⦃ r => r.val = [a.val, b.val, c.val, d.val, f.val][k.val]! ⦄ :=
  spec_mono (Residue.at_spec _ k h) fun r hr => by rw [hr, ← Gr.nats_at]; rfl
theorem sums_new (W : Words64) (he : IsSmall e m) (hL : IsLogs m L) (hJ : Sized J) : Sums.new e L J ⦃ Acc m J s w x ∅ 0 0 ⦄ := by
  have := umax W
  have bits : System.Platform.numBits = 64 := W
  obtain ⟨o1, o2⟩ := order_bounds he.1
  obtain ⟨s1, s2, s3⟩ := hJ.sumLen_lt
  have := hJ.len
  have := hJ.count
  have := hJ.place
  have kind := hJ.kind
  have em := he.2.1
  have m8 := he.1.bounds.2.1
  have ho := hL.order
  have l0 : (J.lens.val[0]!).val = len0 J := (Gr.nats_at ..).symm
  unfold Sums.new
  refine spec_bind (Pₘ := fun r : Usize => r.val = sumLen J) ?_ fun len el => ?_
  · split <;> rename_i c
    · step as ⟨i, ei⟩
      refine spec_bind (cell_spec J.lens _ hJ.count.1) fun a ea => ?_
      replace ea : a.val = len0 J := ea ▸ l0
      step as ⟨b, eb⟩
      step as ⟨r, er⟩
      rw [er, sumLen, wordsIn_short (by rw [c]; rfl), eb, ei, ea]; rfl
    · exact spec_mono (cell_spec J.lens _ hJ.count.1) fun a ea => by rw [ea, sumLen_long fun d => c (UScalar.eq_of_val_eq d)]; exact l0
  have : len.val * L.order.val ≤ len.val * 256 := Nat.mul_le_mul_left _ (by omega)
  step as ⟨i, ei⟩
  unfold firm.sweep.BY_WEIGHT
  step as ⟨i1, e1⟩
  refine spec_bind (Pₘ := fun z : small.Small × Bool × Usize => z.1 = e ∧ z.2.2.val = planesOf m z.2.1) (by split <;> simp [planesOf, ho, em]) ?_
  rintro ⟨_, b, first⟩ ⟨rfl, ef⟩
  dsimp only at ef em
  have : planesOf m b ≤ 256 := by unfold planesOf; split <;> omega
  have er : J.lens.len.val = rows J := rfl
  have er' : J.lens.val.length = rows J := rfl
  refine spec_bind (pick5 _ _ _ _ _ _ kind) fun i2 e2 => ?_
  have : i2.val * len.val ≤ 256 * len.val := Nat.mul_le_mul_right _ (by rw [e2]; interval_cases J.class.val <;> simp <;> omega)
  step as ⟨i3, e3⟩
  refine spec_bind (fromElem_spec _ _ rfl i3) fun v hv => ?_
  rw [z_new, bind_tc_ok]
  step as ⟨i4, e4⟩
  refine spec_bind (pick5 _ _ _ _ _ _ kind) fun i5 e5 => ?_
  have : i5.val * len.val ≤ 256 * len.val := Nat.mul_le_mul_right _ (by rw [e5]; interval_cases J.class.val <;> simp <;> omega)
  step as ⟨i6, e6⟩
  refine spec_bind (fromElem_spec _ _ rfl i6) fun v1 hv1 => ?_
  simp only [z_new, bind_tc_ok, lift]
  refine spec_bind (pick5 _ _ _ _ _ _ kind) fun i8 e8 => ?_
  have e7 := flag_val J.own
  have := Bool.toNat_le J.own
  have : i8.val ≤ 3 := by rw [e8]; interval_cases J.class.val <;> simp
  have : J.own.toNat * i8.val ≤ 1 * 3 := Nat.mul_le_mul (by omega) this
  step as ⟨i9, e9⟩
  have : i9.val * len.val ≤ 3 * len.val := Nat.mul_le_mul_right _ (by rw [e9, e7]; omega)
  step as ⟨i10, e10⟩
  refine spec_bind (fromElem_spec _ _ rfl i10) fun v2 hv2 => ?_
  have e11 := flag_val (decide (J.class = 4#usize))
  have : (decide (J.class = 4#usize)).toNat * len.val ≤ 1 * len.val := Nat.mul_le_mul_right _ (Bool.toNat_le _)
  step as ⟨i12, e12⟩
  refine spec_bind (fromElem_spec _ _ rfl i12) fun v3 hv3 => (spec_ok _).2 ?_
  have eb : decide (UScalar.cast_fromBool .Usize b = 1#usize) = b := by have := flag_val b; cases b <;> simp <;> scalar_tac
  have lp : v2.val.length = J.own.toNat * (each (isShort J) * sumLen J) := by
    rw [hv2, List.length_replicate, e10, e9, e7, e8, el, mul_assoc]
    cases o : J.own
    · simp
    · have := hJ.own o
      by_cases c : J.class.val = 2
      · simp [c, short_iff.2 c, each]
      · rw [each_long c]; interval_cases J.class.val <;> simp at c ⊢
  refine ⟨el, lp, ?_, fun c => ⟨⟨?_, ?_⟩, fun p _ => ?_, fun _ p _ => ?_⟩, fun c => ⟨⟨el, ?_⟩, fun k _ i _ => ?_, fun d _ p _ => ?_, fun _ => ⟨fun j _ => ?_, fun p _ => ?_⟩⟩,
    fun c => ⟨?_, fun j _ => ?_⟩, fun c => ⟨?_, fun j _ => ?_⟩⟩ <;> try dsimp only
  · rw [hv3, List.length_replicate, e12, e11, el]
    by_cases c : J.class = 4#usize
    · simp [c]
    · simp [c, show J.class.val ≠ 4 from fun d => c (UScalar.eq_of_val_eq d)]
  · simp [hv, e3, e2, c, eb, ef]
  · rw [lp, each_long (by omega), el, one_mul]
  · simp [bitSum, hv, bit_zeros]
  · simp [hv2, bit_zeros]
  · rcases c with c | c
    · simp [Bool.eq_false_iff.2 (mt short_iff.1 (show J.class.val ≠ 2 by omega)), hv, e3, e2, c, el, er]
    · simp [short_iff.2 c, hv1, e6, e5, c, el, e4, er, mul_assoc]
  · simp only [cellOf, hv, hv1, zero_rep (z := 0#u64) rfl, zero_rep (z := 0#u32) rfl, ite_self, zero_le]
  · simp only [cellOf, hv, hv1, zero_rep (z := 0#u64) rfl, zero_rep (z := 0#u32) rfl, ite_self, sum_empty, Nat.ModEq.refl]
  · simp only [hv2, zero_rep (z := 0#u64) rfl, zero_le]
  · simp only [hv2, zero_rep (z := 0#u64) rfl, sum_empty]
  · simp [hv1, e6, e5, c, el, em, sumLen_long (show J.class.val ≠ 2 by omega)]
  · simp only [pt32, hv1, zero_rep (z := 0#u32) rfl]; simp
  · simp [hv1, e6, e5, c]
  · simp only [hv3, zero_rep (z := 0#u128) rfl]; simp

theorem reduce_short (y : Slice U32) (n : Usize) (h : n.val ≤ y.val.length) : firm.sweep.reduce_short y n
    ⦃ r => r.val.length = y.val.length ∧ ∀ j, (r.val[j]!).val = if j < n.val then (y.val[j]!).val % 1021 else (y.val[j]!).val ⦄ := by
  unfold firm.sweep.reduce_short firm.sweep.reduce_short_loop
  refine spec_mono (each_loop _ (fun j (v : U32) => v.val = (y.val[j]!).val % 1021) n y h ?_ ?_) fun r h =>
    ⟨h.1, fun j => by split; exacts [h.2.1 j ‹_›, by rw [h.2.2 j (by omega)]]⟩
  · intro i it it' u hi nx l g
    simp only [firm.sweep.reduce_short_loop.body, nx, bind_tc_ok]
    refine spec_bind (at_slice u i (by omega)) fun a ha => spec_bind (fp.reduce_spec a) fun b hb => ?_
    step as ⟨s, hs⟩
    exact ⟨_, by rw [hs], by rw [hb, ha, g]⟩
  · intro it it' y nx
    simp only [firm.sweep.reduce_short_loop.body, nx, bind_tc_ok]; rfl
theorem reduce_words (y : Slice U64) (n : Usize) (h : n.val ≤ y.val.length) : firm.sweep.reduce_words y n
    ⦃ r => r.val.length = y.val.length ∧ ∀ j, (r.val[j]!).val = if j < n.val then (y.val[j]!).val % q else (y.val[j]!).val ⦄ := by
  unfold firm.sweep.reduce_words firm.sweep.reduce_words_loop
  refine spec_mono (each_loop _ (fun j (v : U64) => v.val = (y.val[j]!).val % q) n y h ?_ ?_) fun r h =>
    ⟨h.1, fun j => by split; exacts [h.2.1 j ‹_›, by rw [h.2.2 j (by omega)]]⟩
  · intro i it it' u hi nx l g
    simp only [firm.sweep.reduce_words_loop.body, nx, bind_tc_ok, lift]
    refine spec_bind (at_slice u i (by omega)) fun a ha => spec_bind (reduce_word_spec a) fun b hb => ?_
    step as ⟨s, hs⟩
    exact ⟨_, by rw [hs], by rw [U32.cast_U64_val_eq, hb, ha, g]⟩
  · intro it it' y nx
    simp only [firm.sweep.reduce_words_loop.body, nx, bind_tc_ok]; rfl
theorem reduce_big (y : Slice U128) : firm.sweep.reduce_big y
    ⦃ r => r.val.length = y.val.length ∧ ∀ j < y.val.length, (r.val[j]!).val = (y.val[j]!).val % Large.P ⦄ := by
  unfold firm.sweep.reduce_big firm.sweep.reduce_big_loop
  refine spec_mono (each_loop _ (fun j (v : U128) => v.val = (y.val[j]!).val % Large.P) _ y le_rfl ?_ ?_) fun r h => ⟨h.1, h.2.1⟩
  · intro i it it' u hi nx l g
    have hi : i.val < y.val.length := hi
    simp only [firm.sweep.reduce_big_loop.body, nx, bind_tc_ok, lift]
    refine spec_bind (at_slice u i (by omega)) fun a ha => spec_bind (Large.reduce_long_spec a) fun b hb => ?_
    step as ⟨s, hs⟩
    exact ⟨_, by rw [hs], by rw [LargeDraw.cast128, hb, ha, g]⟩
  · intro it it' y nx
    simp only [firm.sweep.reduce_big_loop.body, nx, bind_tc_ok]; rfl
theorem same_vals {ty} {a b : List (UScalar ty)} (l : a.length = b.length) (h : ∀ j : ℕ, (a[j]!).val = (b[j]!).val) : a = b :=
  List.ext_getElem l fun j p q => UScalar.eq_of_val_eq (by simpa only [getElem!_pos a j p, getElem!_pos b j q] using h j)
/-- The sums after a reduction of the first a short sums and the first b long sums. -/
theorem Acc.reduced (h : Acc m J s w x I c n S) {u : alloc.vec.Vec U32} {v : alloc.vec.Vec U64} {long : Bool} {a b : ℕ}
    (h1 : u.val.length = S.short.val.val.length ∧ ∀ j, (u.val[j]!).val = if j < a then (S.short.val.val[j]!).val % 1021 else (S.short.val.val[j]!).val)
    (h2 : v.val.length = S.words.val.val.length ∧ ∀ j, (v.val[j]!).val = if j < b then (S.words.val.val[j]!).val % q else (S.words.val.val[j]!).val)
    (ha : a = if J.«class» = 2#usize then S.short.val.val.length else 0) (hb : b = if long ∧ J.«class» = 1#usize then S.words.val.val.length else 0) :
    Acc m J s w x I (if J.«class».val = 2 ∨ long ∧ J.«class».val = 1 then 0 else c) n { S with words := ⟨v⟩, short := ⟨u⟩ } := by
  have e1 (k : J.class.val ≠ 2) : u.val = S.short.val.val := same_vals h1.1 fun j => by
    rw [if_neg fun d => k (by rw [d]; rfl)] at ha; rw [h1.2, if_neg (by omega)]
  have e2 (k : ¬ (long ∧ J.class.val = 1)) : v.val = S.words.val.val :=
    same_vals h2.1 fun j => by rw [if_neg fun d => k ⟨d.1, by rw [d.2]; rfl⟩] at hb; rw [h2.2, if_neg (by omega)]
  refine ⟨h.len, h.plain, h.big, fun k => by simpa only [WordsFit, e2 (by omega)] using h.bits k, fun k => ?_, fun k => by simpa only [e1 (by omega)] using h.numbers k,
    fun k => by simpa only [e1 (by omega), if_neg (show ¬ (J.class.val = 2 ∨ long ∧ J.class.val = 1) by omega)] using h.large k⟩
  obtain ⟨⟨g0, g1⟩, g2, g3, g4⟩ := h.cells k
  have fit : CellsFit J { S with words := ⟨v⟩, short := ⟨u⟩ } := ⟨g0, by simpa only [h1.1, h2.1] using g1⟩
  by_cases r : J.class.val = 2 ∨ long ∧ J.class.val = 1
  · have cell (k) (hk : k < each (isShort J)) (i) (hi : i < rows J * sumLen J) :
        cellOf J { S with words := ⟨v⟩, short := ⟨u⟩ } k i = cellOf J S k i % bound (isShort J) := by
      rcases r with r | r
      · have := row_le (n := rows J * sumLen J) hk
        simp only [cellOf, short_iff.2 r, if_true, each, bound] at *
        rw [if_pos (UScalar.eq_of_val_eq r)] at ha; rw [h1.2, if_pos (by omega)]
      · simp only [cellOf, Bool.eq_false_iff.2 (mt short_iff.1 (show J.class.val ≠ 2 by omega)), Bool.false_eq_true, if_false, bound] at *
        rw [if_pos ⟨r.1, UScalar.eq_of_val_eq r.2⟩] at hb; rw [h2.2, if_pos (by omega)]
    have pos : 0 < bound (isShort J) ∧ bound (isShort J) ≤ topOf J := by unfold topOf; cases isShort J <;> decide
    refine ⟨fit, fun k hk i hi => by rw [cell k hk i hi, if_pos r]; have := Nat.mod_lt (cellOf J S k i) pos.1; omega, fun d hd p hp => ?_, g4⟩
    rw [cell _ (Nat.mod_lt _ (each_pos _).1) _ (by
      have := row_le (n := sumLen J) hd
      have : (skipOf J + p) / each (isShort J) < sumLen J := by unfold skipOf sumLen wordsIn; cases isShort J <;> simp [each] <;> omega
      omega)]
    exact (Nat.mod_modEq ..).trans (g3 d hd p hp)
  · simp only [if_neg r, cellOf, e1 (by omega), e2 (by tauto)]
    exact ⟨fit, g2, g3, g4⟩
theorem sums_reduce (h : Acc m J s w x I c n S) (long : Bool) :
    Sums.reduce S J.«class» long ⦃ Acc m J s w x I (if J.«class».val = 2 ∨ long ∧ J.«class».val = 1 then 0 else c) n ⦄ := by
  generalize e : (if J.«class».val = 2 ∨ long ∧ J.«class».val = 1 then 0 else c) = c'
  unfold Sums.reduce
  simp only [z_read, z_lend, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (Polys.lend_vec _) fun ⟨u, bu⟩ ⟨gu, hu⟩ => ?_
  rw [uncurry_apply_pair]
  split <;> refine spec_bind (reduce_short u _ (by simp [gu])) fun u' h1 => spec_bind (Polys.lend_vec _) fun ⟨v, bv⟩ ⟨gv, hv⟩ => ?_ <;> rw [uncurry_apply_pair] <;>
    repeat' split
  · exact absurd (‹_ = 2#usize›.symm.trans ‹_ = 1#usize›) (by simp)
  all_goals exact spec_bind (reduce_words v _ (by simp [gv])) fun v' h2 => (spec_ok _).2 (e ▸
    h.reduced (long := long) (by rwa [hu, ← gu]) (by rwa [hv, ← gv]) (by simp [*]) (by simp [*]))
theorem Acc.lowered (h : Acc m J s w x I c n S) (hJ : Sized J) {v : alloc.vec.Vec U128}
    (h1 : v.val.length = S.big.val.val.length ∧ ∀ j < S.big.val.val.length, (v.val[j]!).val = (S.big.val.val[j]!).val % Large.P) :
    Acc m J s w x I (if J.«class».val = 4 then 0 else c) n { S with big := ⟨v⟩ } := by
  refine ⟨h.len, h.plain, h1.1.trans h.big, h.bits, fun k => by rw [if_neg (by omega)]; exact h.cells k, h.numbers, fun k => ⟨(h.large k).1, fun j hj => ?_⟩⟩
  dsimp only
  rw [h1.2 j (by rw [h.big, if_pos k, sumLen_long (by omega)]; exact hj), ZMod.natCast_mod, if_pos k]
  exact ⟨(Nat.mod_lt _ (by decide)).le.trans (by decide), ((h.large k).2 j hj).2⟩

end Refine.SeedEngineFirm.Proof.Pass
