import Refine.SeedEngineFirm.Proof.Sweep.Ends
/-! # The sums at the end of a pass -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Pass
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Classical Finset
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.firm.sweep (Logs Table Job Drawn Units)
open seed_engine.firm.sweep (Sums)
variable {m c n : ℕ} {J : Job} {s : Weights} {w : ℕ → Weights} {x : ℕ → ℕ → ℕ → ℕ} {I : Finset ℕ} {S : Sums} {e : small.Small} {L : Logs}

theorem plane_spec (into src : Slice U64) (a b k : Usize) (ha : a.val + k.val ≤ into.val.length) (hb : b.val + k.val ≤ src.val.length) :
    firm.sweep.add_plane into a src b k ⦃ r => r.val.length = into.val.length ∧ ∀ j, (r.val[j]!).val =
      if a.val ≤ j ∧ j < a.val + k.val then (into.val[j]!).val ^^^ (src.val[b.val + (j - a.val)]!).val else (into.val[j]!).val ⦄ := by
  have := into.property
  have := src.property
  unfold firm.sweep.add_plane firm.sweep.add_plane_loop
  refine spec_mono (put_loop (·.val) (·.val) (fun _ => True) _ (fun i (v : U64) => v.val = (into.val[a.val + i]!).val ^^^ (src.val[b.val + i]!).val) a.val k into
    ha trivial ?_ ?_) fun r h => ⟨h.1, fun j => ?_⟩
  · intro i it it' y hi nx l _ g
    simp only [firm.sweep.add_plane_loop.body, nx, bind_tc_ok, lift]
    step as ⟨i1, e1⟩
    refine spec_bind (at_slice src i1 (by omega)) fun u hu => ?_
    step as ⟨i3, e3⟩
    refine spec_bind (at_slice y i3 (by omega)) fun v hv => ?_
    step as ⟨r, hr⟩
    exact ⟨_, _, rfl, by rw [hr, Slice.set_val_eq, e3], by rw [UScalar.val_xor, hv, hu, e3, e1, g]⟩
  · intro it it' y nx
    simp only [firm.sweep.add_plane_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl⟩
  · split
    · have := h.2.1 (j - a.val) (by omega)
      rwa [show a.val + (j - a.val) = j by omega] at this
    · rw [h.2.2 j (by omega)]
theorem planes_add (he : IsSmall e m) (u : U8) {y : K} (hu : IsE m u y) (src : Slice U64) (a len : Usize) (ha : a.val * len.val + len.val ≤ src.val.length)
    (P : Slice U64) (hP : P.val.length = m * len.val) : firm.sweep.add_planes e u src a len P ⦃ r => r.val.length = m * len.val ∧
      ∀ p < 64 * len.val, pt m m len.val r.val p = pt m m len.val P.val p + bitK (bit src.val (64 * (a.val * len.val) + p)) * y ⦄ := by
  have := P.property
  have := src.property
  have em := he.2.1
  have m8 := he.1.bounds.2.1
  unfold firm.sweep.add_planes firm.sweep.add_planes_loop
  refine index_loop _ (fun i (r : Slice U64) => r.val.length = m * len.val ∧ ∀ d, ∀ p < 64 * len.val, bitK (bit r.val (64 * (d * len.val) + p)) =
    bitK (bit P.val (64 * (d * len.val) + p)) + if d < i then bitK (bit src.val (64 * (a.val * len.val) + p)) * bitK (u.val.testBit d) else 0) _ _ _ _ (by simp)
    ⟨hP, by simp⟩ ?_ ?_
  · rintro d it it' r hd nx ⟨l, g⟩
    have := row_le (n := len.val) (em ▸ hd)
    simp only [firm.sweep.add_planes_loop.body, nx, bind_tc_ok]
    step as ⟨i, ei⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    have fin (k : Usize) (hk : k.val = if u.val.testBit d.val then len.val else 0) : (do let y ← firm.sweep.add_plane r i src i1 k; ok (cont (it', y)) :
        Result (ControlFlow (Span × Slice U64) (Slice U64))) ⦃ z => ∃ r', z = cont (it', r') ∧ r'.val.length = m * len.val ∧ ∀ d', ∀ p < 64 * len.val,
          bitK (bit r'.val (64 * (d' * len.val) + p)) = bitK (bit P.val (64 * (d' * len.val) + p)) +
            if d' < d.val + 1 then bitK (bit src.val (64 * (a.val * len.val) + p)) * bitK (u.val.testBit d') else 0 ⦄ := by
      have : k.val ≤ len.val := by split at hk <;> omega
      refine spec_bind (plane_spec r src i i1 k (by omega) (by omega)) fun r' ⟨l', g'⟩ => (spec_ok _).2 ⟨_, rfl, l'.trans l, fun d' p hp => ?_⟩
      rw [xor_plane (y := fun j => (src.val[i1.val + j]!).val) this (ei ▸ g') d' hp, g d' p hp, add_assoc]
      by_cases f : d' = d.val
      · rw [if_neg (by omega), if_pos f, if_pos (by omega), zero_add, f, bitOf, upTo, bit_at src.val, hk, e1]
        cases u.val.testBit d.val <;> simp [show p / 64 < len.val by omega]
      · rw [if_neg f, add_zero]; exact congrArg _ (if_congr (by omega) rfl rfl)
    have b : i3 = 1#u8 ↔ u.val.testBit d.val = true := by
      have : i3.val = (u.val.testBit d.val).toNat := by rw [e3, UScalar.val_and, e2]; exact Gr.bit_val ..
      cases f : u.val.testBit d.val <;> simp [f] at this ⊢ <;> scalar_tac
    split <;> rename_i c
    · exact fin len (by rw [if_pos (b.1 c)])
    · exact fin _ (by rw [if_neg (mt b.2 c)]; rfl)
  · rintro it it' r nx ⟨l, g⟩
    simp only [firm.sweep.add_planes_loop.body, nx, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, l, fun p hp => ?_⟩
    rw [pt, pt, ← hu.2, inE, digits_eq _ hu.1, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun d hd => by rw [g d p hp, if_pos (em ▸ mem_range.1 hd), add_mul, mul_assoc]; rfl
theorem bits_spec (he : IsSmall e m) (hL : IsLogs m L) (S : Sums) (len : Usize) (h0 : 0 < len.val)
    (h : S.words.val.val.length = planesOf m (decide (S.by_weight = 1#usize)) * len.val) (P : Slice U64) (hP : P.val = List.replicate (m * len.val) 0#u64) :
    firm.sweep.by_bits e L S len P ⦃ r => r.val.length = m * len.val ∧
      ∀ p < 64 * len.val, pt m m len.val r.val p = bitSum m (decide (S.by_weight = 1#usize)) len.val S.words.val.val p ⦄ := by
  have := order_bounds he.1
  unfold firm.sweep.by_bits
  rw [z_read, bind_tc_ok]
  step as ⟨k, hk⟩
  have hk : k.val = planesOf m (decide (S.by_weight = 1#usize)) := by rw [hk, vec_len_val, h, Nat.mul_div_cancel _ h0]
  unfold firm.sweep.by_bits_loop
  refine index_loop _ (fun i (y : Logs × Slice U64) => y.1 = L ∧ y.2.val.length = m * len.val ∧ ∀ p < 64 * len.val, pt m m len.val y.2.val p =
    ∑ a ∈ range i, bitK (bit S.words.val.val (64 * (a * len.val) + p)) * weightOf m (decide (S.by_weight = 1#usize)) a) _ _ _ _ (by simp)
    ⟨rfl, by simp [hP], by simp [pt, hP, bit_zeros]⟩ ?_ ?_
  · rintro a it it' ⟨L, r⟩ ha nx ⟨rfl, l, g⟩
    simp only [firm.sweep.by_bits_loop.body, nx, bind_tc_ok, z_read]
    rw [hk] at ha
    refine spec_bind (Pₘ := fun z : Logs × U8 => z.1 = L ∧ IsE m z.2 (weightOf m (decide (S.by_weight = 1#usize)) a.val)) ?_ ?_
    · split <;> rename_i c <;> simp only [planesOf, weightOf, c, decide_true, decide_false, if_true, Bool.false_eq_true, if_false] at ha ⊢
      · exact spec_bind (Residue.at_spec _ a (by simp; omega)) fun u hu => (spec_ok _).2 ⟨rfl, hu ▸ hL.exp _ ha⟩
      · exact spec_bind (isE_pow he.1 a ha) fun u hu => (spec_ok _).2 ⟨rfl, hu⟩
    rintro ⟨_, u⟩ ⟨rfl, hu⟩
    exact spec_bind (planes_add he u hu _ a len (by rw [deref_val, h]; exact row_le ha) r l) fun r' ⟨l', g'⟩ =>
      (spec_ok _).2 ⟨_, rfl, rfl, l', fun p hp => by rw [g' p hp, g p hp, sum_range_succ, deref_val]⟩
  · rintro it it' ⟨_, r⟩ nx ⟨_, l, g⟩
    simp only [firm.sweep.by_bits_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, l, by rwa [hk] at g⟩

theorem weigh_long (src : Slice U64) (a : Usize) (u : U32) {y : Fq} (hu : IsQ u y) (out : Slice U32) {f : ℕ → Fq} (h : ∀ j < out.val.length, IsQ out.val[j]! (f j))
    (ha : 0 < out.val.length → a.val + out.val.length ≤ src.val.length) : firm.sweep.weigh_long src a u out
      ⦃ r => r.val.length = out.val.length ∧ ∀ j < out.val.length, IsQ r.val[j]! (f j + (src.val[a.val + j]!).val * y) ⦄ := by
  have := src.property
  unfold firm.sweep.weigh_long firm.sweep.weigh_long_loop
  refine spec_mono (each_loop _ (fun j (v : U32) => IsQ v (f j + (src.val[a.val + j]!).val * y)) _ out le_rfl ?_ ?_) fun r h => ⟨h.1, h.2.1⟩
  · intro i it it' z hi nx l g
    have hi : i.val < out.val.length := hi
    have := ha (by omega)
    simp only [firm.sweep.weigh_long_loop.body, nx, bind_tc_ok]
    refine spec_bind (at_slice z i (by omega)) fun o ho => ?_
    step as ⟨i2, e2⟩
    refine spec_bind (at_slice src i2 (by omega)) fun v hv => spec_bind (reduce_word_spec v) fun v' hv' =>
      spec_bind (mulQ_spec _ _ (Residue.isQ_of_val hv' (Nat.mod_lt _ (by decide))) hu) fun b hb => spec_bind (addQ_spec _ _ (ho ▸ g ▸ h _ hi) hb) fun d hd => ?_
    step as ⟨s, hs⟩
    exact ⟨_, by rw [hs], by rwa [ZMod.natCast_mod, hv, e2] at hd⟩
  · intro it it' y nx
    simp only [firm.sweep.weigh_long_loop.body, nx, bind_tc_ok]; rfl
theorem weigh_short (W : Words64) (src : Slice U32) {third : ℕ} (hs : src.val.length = 3 * third) (a skip : Usize) (u : U32) {y : Fs} (hu : IsS u y) (out : Slice U32)
    {f : ℕ → Fs} (h : ∀ j < out.val.length, IsS out.val[j]! (f j)) (ha : a.val + (skip.val + out.val.length + 2) / 3 ≤ third) (ho : skip.val + out.val.length < 2 ^ 60) :
    firm.sweep.weigh_short src a skip u out ⦃ r => r.val.length = out.val.length ∧ ∀ j < out.val.length,
      IsS r.val[j]! (f j + (src.val[(skip.val + j) % 3 * third + (a.val + (skip.val + j) / 3)]!).val * y) ⦄ := by
  have := umax W
  have := src.property
  unfold firm.sweep.weigh_short firm.sweep.weigh_short_loop
  step as ⟨n, hn⟩
  have hn : n.val = third := by rw [hn, Slice.len_val, Slice.length, hs]; omega
  refine spec_mono (each_loop _ (fun j (v : U32) => IsS v (f j + (src.val[(skip.val + j) % 3 * third + (a.val + (skip.val + j) / 3)]!).val * y)) _ out le_rfl ?_ ?_)
    fun r h => ⟨h.1, h.2.1⟩
  · intro i it it' z hi nx l g
    have hi : i.val < out.val.length := hi
    simp only [firm.sweep.weigh_short_loop.body, nx, bind_tc_ok]
    step as ⟨p, ep⟩
    refine spec_bind (at_slice z i (by omega)) fun o ho => ?_
    step as ⟨i2, e2⟩
    have : i2.val * n.val ≤ 2 * n.val := Nat.mul_le_mul_right _ (by omega)
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    refine spec_bind (at_slice src i6 (by omega)) fun v hv => spec_bind (fp.reduce_spec v) fun v' hv' =>
      spec_bind (fp.mul_spec _ _ (isS_mod hv') hu) fun b hb => spec_bind (fp.add_spec _ _ (ho ▸ g ▸ h _ hi) hb) fun d hd => ?_
    step as ⟨s, hs⟩
    exact ⟨_, by rw [hs], by rwa [hv, e6, e4, e3, e5, e2, ep, hn, add_assoc] at hd⟩
  · intro it it' y nx
    simp only [firm.sweep.weigh_short_loop.body, nx, bind_tc_ok]; rfl
theorem weigh_q (W : Words64) (hJ : Sized J) (hc : J.«class».val ≠ 2) (hs : IsUnits m J.step s) (S : Sums) (skip : Usize) (out : Slice U32) {k : ℕ}
    (ho : out.val = List.replicate k 0#u32) (h : 0 < k → k = len0 J ∧ S.words.val.val.length = rows J * len0 J) : firm.sweep.weigh J S skip out
      ⦃ r => r.val.length = k ∧ ∀ j < k, IsQ r.val[j]! (∑ d ∈ range (rows J), ((S.words.val.val[d * len0 J + j]!).val : Fq) * s.q ^ d) ⦄ := by
  have := umax W
  have := hJ.len
  have := hJ.count
  unfold firm.sweep.weigh firm.sweep.weigh_loop
  generalize J.step = u at hs
  obtain ⟨u1, u2, u3, u4, u5⟩ := u
  refine index_loop _ (fun i (y : Slice U32 × Bool × U32) => y.2.1 = false ∧ IsQ y.2.2 (s.q ^ i) ∧ y.1.val.length = k ∧
    ∀ j < k, IsQ y.1.val[j]! (∑ d ∈ range i, ((S.words.val.val[d * len0 J + j]!).val : Fq) * s.q ^ d)) _ _ _ _ (by simp)
    ⟨decide_eq_false fun d => hc (by rw [d]; rfl), by simpa using Residue.isQ_one, by simp [ho], fun j hj => by
      rw [ho, get_rep _ hj]; exact Residue.isQ_of_val (n := 0) rfl (by decide)⟩ ?_ ?_
  · rintro d it it' ⟨y, _, a⟩ hd nx ⟨rfl, g1, l, g⟩
    have hd : d.val < rows J := hd
    have := row_le (n := len0 J) hd
    have : d.val * len0 J ≤ 32 * len0 J := Nat.mul_le_mul_right _ (by omega)
    dsimp only at *
    simp only [firm.sweep.weigh_loop.body, nx, bind_tc_ok, Bool.false_eq_true, if_false, z_read]
    refine spec_bind (cell_spec J.lens _ hJ.count.1) fun b eb => ?_
    replace eb : b.val = len0 J := eb ▸ (Gr.nats_at ..).symm
    rw [← eb] at this
    step as ⟨i1, e1⟩
    rw [eb] at e1
    refine spec_bind (weigh_long _ i1 a g1 y (l ▸ g) fun p => by rw [deref_val, (h (l ▸ p)).2, l, (h (l ▸ p)).1]; omega) fun y' ⟨l', g'⟩ =>
      spec_bind (mulQ_spec _ _ g1 hs.2.1) fun a' ha => (spec_ok _).2 ⟨_, rfl, rfl, by rwa [pow_succ], l'.trans l, fun j hj => ?_⟩
    simpa only [sum_range_succ, deref_val, e1] using g' j (l ▸ hj)
  · rintro it it' ⟨y, _, a⟩ nx ⟨_, _, g⟩
    simp only [firm.sweep.weigh_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g⟩
theorem weigh_s (W : Words64) (hJ : Sized J) (hc : J.«class».val = 2) (hs : IsUnits m J.step s) (S : Sums) (h : CellsFit J S) (skip : Usize) (hk : skip.val = skipOf J)
    (out : Slice U32) (ho : out.val = List.replicate (len0 J) 0#u32) : firm.sweep.weigh J S skip out ⦃ r => r.val.length = len0 J ∧ ∀ j < len0 J,
      IsS r.val[j]! (∑ d ∈ range (rows J), (cellOf J S ((skipOf J + j) % 3) (d * sumLen J + (skipOf J + j) / 3) : Fs) * s.s ^ d) ⦄ := by
  have := umax W
  have := hJ.len
  have := hJ.count
  have := hJ.sumLen_lt
  have es := short_iff.2 hc
  obtain ⟨h1, h2⟩ := h
  simp only [es, if_true, cellOf, ← hk] at h2 ⊢
  have el : sumLen J = (skip.val + len0 J + 2) / 3 := by rw [sumLen, wordsIn_short hc, hk, skipOf, es]; rfl
  unfold firm.sweep.weigh firm.sweep.weigh_loop
  generalize J.step = u at hs
  obtain ⟨u1, u2, u3, u4, u5⟩ := u
  refine index_loop _ (fun i (y : Slice U32 × Bool × U32) => y.2.1 = true ∧ IsS y.2.2 (s.s ^ i) ∧ y.1.val.length = len0 J ∧ ∀ j < len0 J, IsS y.1.val[j]!
    (∑ d ∈ range i, ((S.short.val.val[(skip.val + j) % 3 * (rows J * sumLen J) + (d * sumLen J + (skip.val + j) / 3)]!).val : Fs) * s.s ^ d)) _ _ _ _ (by simp)
    ⟨es, by simpa using isS_one, by simp [ho], fun j hj => by rw [ho, get_rep _ hj]; exact isS_zero⟩ ?_ ?_
  · rintro d it it' ⟨y, _, a⟩ hd nx ⟨rfl, g1, l, g⟩
    have hd : d.val < rows J := hd
    have := row_le (n := sumLen J) hd
    dsimp only at *
    simp only [firm.sweep.weigh_loop.body, nx, bind_tc_ok, if_true, z_read]
    rw [← h1] at this
    step as ⟨i1, e1⟩
    rw [h1] at e1 this
    refine spec_bind (weigh_short W _ (third := rows J * sumLen J) (by simpa using h2) i1 skip a g1 y (l ▸ g) (by omega) (by omega)) fun y' ⟨l', g'⟩ =>
      spec_bind (fp.mul_spec _ _ g1 hs.2.2.1) fun a' ha => (spec_ok _).2 ⟨_, rfl, rfl, by rwa [pow_succ], l'.trans l, fun j hj => ?_⟩
    simpa only [sum_range_succ, deref_val, e1] using g' j (l ▸ hj)
  · rintro it it' ⟨y, _, a⟩ nx ⟨_, _, g⟩
    simp only [firm.sweep.weigh_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g⟩
theorem reduced_spec (plain : Slice U64) (skip : Usize) (short : Bool) (out : Slice U32) (h : 0 < out.val.length → skip.val + out.val.length ≤ plain.val.length) :
    firm.sweep.reduced plain skip short out
      ⦃ r => r.val.length = out.val.length ∧ ∀ j < out.val.length, (r.val[j]!).val = (plain.val[skip.val + j]!).val % bound short ⦄ := by
  have := plain.property
  unfold firm.sweep.reduced firm.sweep.reduced_loop
  refine spec_mono (each_loop _ (fun j (v : U32) => v.val = (plain.val[skip.val + j]!).val % bound short) _ out le_rfl ?_ ?_) fun r h => ⟨h.1, h.2.1⟩
  · intro i it it' z hi nx l g
    have hi : i.val < out.val.length := hi
    have := h (by omega)
    simp only [firm.sweep.reduced_loop.body, nx, bind_tc_ok]
    step as ⟨i1, e1⟩
    refine spec_bind (at_slice plain i1 (by omega)) fun v hv => spec_bind (Pₘ := fun r : U32 => r.val = v.val % bound short)
      (by cases short; exacts [reduce_word_spec v, fp.reduce_word_spec v]) fun b hb => ?_
    step as ⟨s, hs⟩
    exact ⟨_, by rw [hs], by rw [hb, hv, e1]⟩
  · intro it it' y nx
    simp only [firm.sweep.reduced_loop.body, nx, bind_tc_ok]; rfl

end Refine.SeedEngineFirm.Proof.Pass
