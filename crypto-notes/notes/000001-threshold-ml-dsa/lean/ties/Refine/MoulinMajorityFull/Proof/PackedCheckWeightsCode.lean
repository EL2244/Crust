import Refine.MoulinMajorityFull.Proof.CheckBase
import Refine.MoulinMajorityFull.Proof.PackedCheckWeights
import Refine.MoulinMajorityFull.Proof.PortZero
import Rust.MoulinMajorityFull.Funs.PackedWeights
open Moulin MoulinMajority.Check moulin_majority_full.field
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Moulin.Proof Finset

theorem kpOf_make (a b c d e f g h : U64) : kpOf (Array.make 8#usize [a, b, c, d, e, f, g, h]) =
    ofCoords ![fpOf a, fpOf b, fpOf c, fpOf d, fpOf e, fpOf f, fpOf g, fpOf h] := by
  unfold kpOf; congr 1; funext i; fin_cases i <;> rfl
def eightAt (f : ℕ → Moulin.Fp) (n : ℕ) : MoulinMajority.Check.Kp := ofCoords fun c => f (n + c.val)

theorem kpok_get {x : field.Kp} (hx : KpOk x) (i : ℕ) (hi : i < 8) : FpOk (x.val[i]'(by simp [x.property]; exact hi)) :=
  hx ⟨i, hi⟩
theorem kpok_make {a b c d e f g h : U64} (ha : FpOk a) (hb : FpOk b) (hc : FpOk c) (hd : FpOk d) (he : FpOk e) (hf : FpOk f)
    (hg : FpOk g) (hh : FpOk h) : KpOk (Array.make 8#usize [a, b, c, d, e, f, g, h]) := by
  intro i; fin_cases i <;> assumption
theorem fp_zero : FpOk field.Fp.ZERO ∧ fpOf field.Fp.ZERO = 0 := by
  unfold field.Fp.ZERO FpOk fpOf; simp
theorem coords_idx (x : field.Kp) (i : ℕ) (hi : i < 8) : fpOf (x.val[i]'(by simp [x.property]; exact hi)) = MoulinMajority.Check.coords (kpOf x) ⟨i, hi⟩ :=
  (coords_kpOf x ⟨i, hi⟩).symm

@[step] theorem turned_spec (x : field.Kp) (hx : KpOk x) (n : Usize) (hn : 0 < n.val) :
    packed.weights.turned x n ⦃ r => KpOk r ∧ kpOf r = turned n.val (kpOf x) ⦄ := by
  have t := Check.is4_iff.1 (show Check.Is4 x (kpOf x) from ⟨hx, rfl⟩)
  unfold packed.weights.turned packed.weights.turned_loop
  refine spec_mono (Check.span_loop _ (fun k (o : field.Kp × field.Kp) => o.1 = x ∧ Check.Midway Check.IsP (Check.part (kpOf x)) Check.IsP
    (Check.part (turned n.val (kpOf x))) o.2.val 8 k) (fun o : field.Kp => Check.Tab Check.IsP o.val 8 (Check.part (turned n.val (kpOf x))))
    _ _ _ (by simp) ⟨rfl, .zero t⟩ ?_ ?_) fun r hr => Check.is4_iff.2 hr
  · rintro c it it' ⟨x', o⟩ _ hc e ⟨hx', h⟩
    obtain rfl : x = x' := hx'.symm
    dsimp only at h
    have hc : c.val < 8 := hc
    have v : Check.part (turned n.val (kpOf x)) c.val =
        if c.val / n.val % 2 = 1 then -Check.part (kpOf x) c.val else Check.part (kpOf x) c.val := by
      rw [Check.part_fin _ ⟨c.val, hc⟩, Check.part_fin _ ⟨c.val, hc⟩, coords_turned]
    simp only [packed.weights.turned_loop.body, e, bind_tc_ok]
    step as ⟨q, eq⟩; step as ⟨b, eb⟩
    split
    · refine spec_bind (Check.tab_array _ _ t hc) fun f hf => ?_
      step with fp_neg_spec f hf.1 as ⟨g, hg, eg⟩; step as ⟨a, ea⟩
      refine ⟨_, rfl, rfl, ?_⟩
      simp only [ea, Array.set_val_eq]
      exact h.set rfl ⟨hg, by rw [v, if_pos (by scalar_tac), eg, hf.2]⟩
    · refine (spec_ok _).2 ⟨_, rfl, rfl, ⟨h.1.1, fun j hj hk => ?_⟩, fun j hj hk => h.2 j hj (by omega)⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · exact h.1.2 j hj hk
      · rw [v, if_neg (by scalar_tac)]; exact h.2 _ hj le_rfl
  · rintro it it' ⟨x', o⟩ e ⟨-, h⟩
    simp only [packed.weights.turned_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h.tab⟩
theorem inverse_spec (x : field.Kp) (hx : KpOk x) :
    packed.weights.inverse x ⦃ r => KpOk r ∧ kpOf r = (kpOf x)⁻¹ ⦄ := by
  unfold packed.weights.inverse
  step as ⟨first, h1, e1⟩; step as ⟨even, h2, e2⟩; step as ⟨second, h3, e3⟩; step as ⟨fourth, h4, e4⟩
  step as ⟨third, h5, e5⟩; step as ⟨n, h6, e6⟩; step as ⟨norm, e7⟩
  step as ⟨p, h8, e8⟩; step as ⟨p', h9, e9⟩
  step with fp_inv_spec norm (e7 ▸ kpok_get h6 0 (by decide)) as ⟨w, h10, e10⟩
  step as ⟨r, h11, e11⟩
  refine ⟨h11, ?_⟩
  rw [e11, e10, e7, e9, e8, ← invC_eq]
  erw [coords_idx n 0 (by decide)]
  rw [e6, e5, e4, e3, e2, e1]
  rfl
theorem power_spec (x : field.Kp) (hx : KpOk x) (e : U64) :
    packed.weights.power x e ⦃ r => KpOk r ∧ kpOf r = kpOf x ^ e.val ⦄ := by
  unfold packed.weights.power
  obtain ⟨o, eo, ho, fo⟩ := spec_imp_exists (kp_of_spec field.Fp.ONE (by unfold field.Fp.ONE FpOk; decide))
  replace fo : kpOf o = 1 := by rw [fo, show fpOf field.Fp.ONE = 1 by unfold field.Fp.ONE fpOf; simp, map_one]
  rw [eo, bind_tc_ok]
  unfold packed.weights.power_loop
  refine loop.spec_decr_nat (fun y => y.2.2.val)
    (fun y => KpOk y.1 ∧ KpOk y.2.1 ∧ kpOf y.1 * kpOf y.2.1 ^ y.2.2.val = kpOf x ^ e.val) _ _ _ ?_ ⟨ho, hx, by rw [fo, one_mul]⟩
  rintro ⟨out, sq, rest⟩ ⟨h1, h2, h3⟩
  dsimp only at h1 h2 h3
  unfold packed.weights.power_loop.body
  dsimp only
  split_ifs with hr
  · step*
    have hbit : i.val = rest.val % 2 := by rw [i_post]; simp [Nat.and_one_is_mod]
    have hr0 : 0 < rest.val := by scalar_tac
    split_ifs with hi
    · step*
      have hrd : rest1.val = rest.val / 2 := by rw [rest1_post, Nat.shiftRight_eq_div_pow]
      have hi1 : rest.val % 2 = 1 := by rw [← hbit, hi]; rfl
      refine ⟨out1_post, square1_post, ?_, by omega⟩
      rw [out1_post1, square1_post1, hrd, ← pow_two, ← pow_mul, mul_assoc, ← pow_succ', ← h3]
      congr 2; omega
    · step*
      have hrd : rest1.val = rest.val / 2 := by rw [rest1_post, Nat.shiftRight_eq_div_pow]
      have hne : i.val ≠ 1 := fun h => hi (UScalar.eq_of_val_eq (by simp [h]))
      have hi0 : rest.val % 2 = 0 := by omega
      refine ⟨h1, square1_post, ?_, by omega⟩
      rw [square1_post1, hrd, ← pow_two, ← pow_mul, ← h3]
      congr 2; omega
  · simp only [spec_ok]
    have : rest.val = 0 := by scalar_tac
    rw [this, pow_zero, mul_one] at h3
    exact ⟨h1, h3⟩
theorem powers_from_spec (x : field.Kp) (hx : KpOk x) (first : U64) (count : Usize) :
    packed.weights.powers_from x first count ⦃ r => Check.Tab Check.Is4 r.val count.val fun i => kpOf x ^ (first.val + i) ⦄ := by
  unfold packed.weights.powers_from
  obtain ⟨n0, e0, hn0, fn0⟩ := spec_imp_exists (power_spec x hx first)
  simp only [e0, bind_tc_ok]
  unfold packed.weights.powers_from_loop
  refine Check.span_loop _ (fun j (s : alloc.vec.Vec field.Kp × field.Kp) =>
    Check.Tab Check.Is4 s.1.val j (fun i => kpOf x ^ (first.val + i)) ∧ KpOk s.2 ∧ kpOf s.2 = kpOf x ^ (first.val + j))
    _ _ _ _ (by scalar_tac) ⟨Check.Tab.nil _, hn0, by simpa using fn0⟩ ?_ ?_
  · rintro i it it' ⟨out, nx⟩ - hi e ⟨h1, h2, h3⟩
    simp only [packed.weights.powers_from_loop.body, e, bind_tc_ok]
    have hl := h1.len
    step as ⟨o1, eo1⟩
    step as ⟨n1, hn1, fn1⟩
    refine ⟨(o1, n1), rfl, ?_, hn1, ?_⟩
    · rw [eo1]
      exact h1.push ⟨h2, h3⟩
    · rw [fn1, h3, ← pow_succ]; congr 1
  · rintro it it' ⟨out, nx⟩ e ⟨h1, -, -⟩
    simp only [packed.weights.powers_from_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1⟩

theorem slot_factors_spec (sigma : field.Kp) (hs : KpOk sigma) (k : Usize) :
    packed.weights.slot_factors sigma k ⦃ r => Check.Tab Check.Is4 r.val k.val fun s => kpOf sigma ^ (s + 1) ⦄ := by
  unfold packed.weights.slot_factors
  refine spec_mono (powers_from_spec sigma hs 1#u64 k) fun r h => h.congr fun i _ => ?_
  simp [add_comm]
theorem over_slots_spec {factors items : Slice field.Kp} {n m : ℕ} {F I : ℕ → MoulinMajority.Check.Kp} (hf : Check.Tab Check.Is4 factors.val n F)
    (hi : Check.Tab Check.Is4 items.val m I) (hnm : n ≤ m) :
    packed.weights.over_slots factors items ⦃ r => Check.Is4 r (∑ s ∈ range n, F s * I s) ⦄ := by
  unfold packed.weights.over_slots packed.weights.over_slots_loop
  simp only [zero_eq, bind_tc_ok]
  have hl := hf.len; have hl' := hi.len
  have z := zF_is
  refine Check.span_loop _ (fun j (s : field.Kp) => Check.Is4 s (∑ e ∈ range j, F e * I e)) _ _ _ _ (by scalar_tac)
    ⟨z.1, by simp [z.2]⟩ ?_ ?_
  · rintro i it it' s - hlt e h
    simp only [packed.weights.over_slots_loop.body, e, bind_tc_ok]
    have hin : i.val < n := by simpa [hl] using hlt
    step with Check.tab_slice factors i hf (by omega) as ⟨a, ha⟩
    step with Check.tab_slice items i hi (by omega) as ⟨b, hb⟩
    step as ⟨p, hp, ep⟩
    step as ⟨q, hq, eq⟩
    refine ⟨q, rfl, hq, ?_⟩
    rw [eq, ep, h.2, ha.2, hb.2, sum_range_succ]
  · intro it it' s e h
    simp only [packed.weights.over_slots_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [hl] using h⟩
theorem by_slots_inner {factors : Slice field.Kp} {values : Slice field.Fp} {k j : Usize} {F : ℕ → MoulinMajority.Check.Kp} {V : ℕ → Moulin.Fp}
    {n : ℕ} (hf : Check.Tab Check.Is4 factors.val k.val F) (hv : Check.Tab Check.IsP values.val n V)
    (hj : k.val * j.val + k.val ≤ n) :
    packed.weights.by_slots_loop0_loop0 ⟨0#usize, k⟩ factors values k j zF ⦃ c =>
      Check.Is4 c (∑ s ∈ range k.val, V (k.val * j.val + s) • F s) ⦄ := by
  unfold packed.weights.by_slots_loop0_loop0
  have hl := hf.len; have hl' := hv.len
  have z := zF_is
  refine Check.span_loop _ (fun e (c : field.Kp) => Check.Is4 c (∑ s ∈ range e, V (k.val * j.val + s) • F s)) _ _ _ _
    (by scalar_tac) ⟨z.1, by simp [z.2]⟩ ?_ ?_
  · rintro i it it' s - hlt e h
    simp only [packed.weights.by_slots_loop0_loop0.body, e, bind_tc_ok]
    step with Check.tab_slice factors i hf (by omega) as ⟨a, ha⟩
    step as ⟨p, ep⟩
    step as ⟨q, eq⟩
    step with Check.tab_slice values q hv (by rw [eq, ep]; nlinarith) as ⟨b, hb⟩
    step as ⟨u, hu, eu⟩
    step as ⟨w, hw, ew⟩
    refine ⟨w, rfl, hw, ?_⟩
    rw [ew, eu, h.2, ha.2, hb.2, sum_range_succ, eq, ep]
  · intro it it' s e h
    simp only [packed.weights.by_slots_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem by_slots_spec {r : field.Kp} {ρ : MoulinMajority.Check.Kp} (hr : Check.Is4 r ρ) (first : U64) {factors : Slice field.Kp}
    {values : Slice field.Fp} {K n : ℕ} {F : ℕ → MoulinMajority.Check.Kp} {V : ℕ → Moulin.Fp} (hf : Check.Tab Check.Is4 factors.val K F)
    (hv : Check.Tab Check.IsP values.val n V) :
    packed.weights.by_slots r first factors values ⦃ t => Check.Is4 t (∑ j ∈ range (if K = 0 then 0 else n / K),
      ρ ^ (first.val + j) * ∑ s ∈ range K, V (K * j + s) • F s) ⦄ := by
  have hl := hf.len; have hl' := hv.len
  have hK : factors.len.val = K := by simp [hl]
  have hN : values.len.val = n := by simp [hl']
  obtain ⟨claims, ec, hc⟩ : ∃ c : Usize, (if factors.len = 0#usize then ok 0#usize else values.len / factors.len) = ok c ∧
      c.val = if K = 0 then 0 else n / K := by
    by_cases hK0 : K = 0
    · have h0 : factors.len = 0#usize := UScalar.eq_of_val_eq (by rw [hK, hK0]; rfl)
      rw [if_pos h0, if_pos hK0]; exact ⟨_, rfl, rfl⟩
    · have h0 : ¬ factors.len = 0#usize := fun h => hK0 (by rw [← hK, h]; rfl)
      rw [if_neg h0, if_neg hK0]
      have : (values.len / factors.len) ⦃ c => c.val = n / K ⦄ := by
        step as ⟨c, hc⟩
        simpa [hN, hK] using hc
      obtain ⟨c, e, hc⟩ := spec_imp_exists this
      exact ⟨c, e, hc⟩
  obtain ⟨w0, ew0, hw0, fw0⟩ := spec_imp_exists (power_spec r hr.1 first)
  unfold packed.weights.by_slots
  simp only [ec, ew0, zero_eq, bind_tc_ok]
  unfold packed.weights.by_slots_loop0
  have z := zF_is
  refine Check.span_loop _ (fun j (s : field.Kp × field.Kp) =>
    Check.Is4 s.1 (∑ e ∈ range j, ρ ^ (first.val + e) * ∑ s ∈ range K, V (K * e + s) • F s) ∧
      Check.Is4 s.2 (ρ ^ (first.val + j))) _ _ _ _ (by scalar_tac) ⟨⟨z.1, by simp [z.2]⟩, hw0, by rw [fw0, hr.2]; simp⟩ ?_ ?_
  · rintro i it it' ⟨tot, wt⟩ - hlt e ⟨h1, h2⟩
    simp only [packed.weights.by_slots_loop0.body, e, zero_eq, bind_tc_ok]
    have hi : i.val < if K = 0 then 0 else n / K := by rw [← hc]; exact hlt
    have hK0 : K ≠ 0 := fun h => by simp [h] at hi
    have hin : K * i.val + K ≤ n := by
      rw [if_neg hK0] at hi
      have := Nat.mul_le_of_le_div K (i.val + 1) n (by omega)
      linarith
    step with by_slots_inner (k := factors.len) (j := i) (hK ▸ hf) hv (by rw [hK]; exact hin) as ⟨cl, hcl⟩
    step as ⟨p, hp, ep⟩
    step as ⟨q, hq, eq⟩
    step as ⟨w1, hw1, ew1⟩
    refine ⟨(q, w1), rfl, ⟨hq, ?_⟩, hw1, ?_⟩
    · rw [eq, ep, h1.2, h2.2, hcl.2, sum_range_succ, hK]
    · rw [ew1, h2.2, hr.2, ← pow_succ]; congr 1
  · rintro it it' ⟨tot, wt⟩ e ⟨h1, -⟩
    simp only [packed.weights.by_slots_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [← hc]; exact h1⟩
end Refine.MoulinMajorityFull.Packed
