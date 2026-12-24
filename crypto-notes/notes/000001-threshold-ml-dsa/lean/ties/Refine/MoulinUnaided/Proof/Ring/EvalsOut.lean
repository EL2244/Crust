import Refine.MoulinUnaided.Proof.Ring.EvalsBack
/-! # src/ring/evals.rs: the coefficients as residues and as integers -/
noncomputable section
namespace Refine.MoulinUnaided.Ring
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust moulin_unaided moulin_mpc Finset
open ring.evals

theorem DigitsOf.lt {d k x} (h : DigitsOf d k x) : ∀ c < 4, (d.val[c]!).val < 2 ^ 61 := fun c hc => by
  by_cases c3 : c = 3
  · have := h.small; rw [c3]; omega
  by_cases ck : c < k
  · exact (h.used c ck).1.trans (aux_range c).2
  · rw [h.unused c (by omega) (by omega)]; omega
theorem grow_small {p m} (hp : PrimeIs p m) (a : U64) (ha : a.val < m) :
    ring.prime.Prime.grow p a ⦃ r => r.val < m ∧ (r.val : ZMod m) = a.val * 2 ^ 64 ⦄ := by
  have := hp.range
  refine spec_mono (grow_spec hp a) fun r hr => ?_
  rw [signed_small (by omega)] at hr
  have := Int.emod_lt_of_pos ((a.val : ℤ) * 2 ^ 64) (show (0 : ℤ) < m by omega)
  exact ⟨by omega, by rw [← Int.cast_natCast, hr, ZMod.intCast_mod, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat]⟩
theorem one_word {a k : ℕ} {x : ℤ} (ha : a < 2 ^ 61) (hk : k ≤ 3) (e : (a : ℤ) - k * 2305843009211662337 = x) (h : |x| < 2 ^ 61) :
    Int.bmod ((a + (2 ^ 64 - k * 2305843009211662337 % 2 ^ 64)) % 2 ^ 64 : ℕ) (2 ^ 64) = x := by
  rw [abs_lt] at h
  unfold Int.bmod
  dsimp only
  split <;> omega
variable [X : Ext]
/-- The result is always a residue, and it is the right one where the sum is small enough. -/
theorem sums_residues {s e k n x p m} (hs : SumsAre s e k n x) (hk : 0 < k) (hp : PrimeIs p m) (out : Slice U64)
    (ho : out.val.length = n) : Sums.residues s p out ⦃ r => r.val.length = n ∧ ∀ i < n,
      (r.val[i]!).val < m ∧ (|x i| ≤ cap k → ((r.val[i]!).val : ℤ) = x i % m) ⦄ := by
  have k3 := hs.shape.2.2.2; have l0 := hs.len; have hm := hp.range; have hv := hp.value
  unfold Sums.residues
  step
  refine spec_bind (back_spec hs) fun b ⟨b1, b2, b3, b4⟩ => spec_bind reciprocals_spec fun a ha => ?_
  refine spec_bind (Pₘ := fun r => r.1 = p ∧ Patch (Array.repeat 4#usize 0#u64).val r.2.val 0 k fun c v =>
    v.val < m ∧ (v.val : ZMod m) = cof k c * 2 ^ 64) ?_ ?_
  · unfold Sums.residues_loop0
    refine cells (fun a : Array U64 4#usize => a.val) (fun _ => True) (fun c v => v.val < m ∧ (v.val : ZMod m) = cof k c * 2 ^ 64) _ _ _ _
      trivial (fun c it it' f hc hn _ hl _ => ?_) (by simp; omega) fun it it' f hn _ h => ?_
    · unfold Sums.residues_loop0.body
      simp only [hn, bind_tc_ok]
      refine spec_bind (cofactor_spec _ (by simpa using b1 ▸ k3) c _ (by omega)) fun u hu => ?_
      dsimp only at hu
      rw [b1, hv] at hu
      refine spec_bind (grow_small hp u (hu ▸ Nat.mod_lt _ (by omega))) fun v hv => ?_
      step as ⟨f', hf'⟩
      exact ⟨f', v, rfl, by simp [hf'], hv.1, by rw [hv.2, hu, ZMod.natCast_mod]⟩
    · unfold Sums.residues_loop0.body
      simp only [hn, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, rfl, b1 ▸ h⟩
  rintro ⟨_, f⟩ ⟨rfl, hf⟩
  refine spec_bind (cofactor_spec b (b1 ▸ k3) _ _ (hv ▸ by omega)) fun u hu => ?_
  rw [b1, hv] at hu
  refine spec_bind (prime_sub hp _ u (by simp; omega) (hu ▸ Nat.mod_lt _ (by omega))) fun v hv' => ?_
  have := Int.emod_lt_of_pos (((0#u64 : U64).val : ℤ) - u.val) (show (0 : ℤ) < m by omega)
  refine spec_bind (grow_small hp v (by omega)) fun g hg => ?_
  have eg : (g.val : ZMod m) = -cof k 3 * 2 ^ 64 := by
    rw [hg.2, ← Int.cast_natCast (R := ZMod m) v.val, hv', ZMod.intCast_mod, hu]; simp
  step as ⟨f', hf'⟩
  have st : Patch f.val f'.val 3 1 fun _ v => v = g := by rw [hf', Array.set_val_eq]; exact .set (by simp) rfl
  have l3 : f'.val[3]! = g := st.2.1 3 le_rfl (by omega)
  have used : ∀ c < k, (f'.val[c]!).val < m ∧ ((f'.val[c]!).val : ZMod m) = cof k c * 2 ^ 64 := fun c hc => by
    rw [st.2.2 c (by omega)]; exact hf.2.1 c (by omega) (by omega)
  have lt : ∀ c < 4, (f'.val[c]!).val < m := fun c hc => by
    by_cases c3 : c = 3
    · rw [c3, l3]; exact hg.1
    by_cases ck : c < k
    · exact (used c ck).1
    · have : (f'.val[c]!).val = 0 := by rw [st.2.2 c (by omega), hf.2.2 c (by omega)]; interval_cases c <;> rfl
      omega
  unfold Sums.residues_loop1
  refine cells (·.val) (fun _ => True) (fun i v => v.val < m ∧ (|x i| ≤ cap k → (v.val : ℤ) = x i % m)) _ _ _ out trivial
    (fun i it it' o hi hn _ hl _ => ?_) (by omega) fun it it' o hn _ h => ?_
  · unfold Sums.residues_loop1.body
    simp only [hn, bind_tc_ok]
    refine spec_bind (digits_spec _ b1 k3 b2 b3 i (by omega) (fun c hc => b4 c hc i (by omega)) ha) fun d hd => ?_
    refine spec_bind (weighed_spec d f' hm.2 fun c hc => ⟨hd.lt c hc, lt c hc⟩) fun w hw => ?_
    refine spec_bind (shrink_spec hp w (by rw [abs_of_nonneg (hw.1 ▸ Int.natCast_nonneg _)]; exact hw.2)) fun r hr => ?_
    step as ⟨o', ho'⟩
    refine ⟨o', r, rfl, by simp [ho'], hr.1, fun small => ?_⟩
    have e := congrArg (Int.cast : ℤ → ZMod m) (aux_crt ⟨hk, k3⟩ hd.used small)
    have e1 := (ZMod.intCast_eq_intCast_iff _ _ _).2 hr.2
    have e2 : ∑ c ∈ range 3, ((d.val[c]!).val : ZMod m) * (f'.val[c]!).val = (∑ c ∈ range k, ((d.val[c]!).val : ZMod m) * cof k c) * 2 ^ 64 := by
      rw [sum_mul, ← sum_subset (range_mono k3) fun c h1 h2 => by
        rw [hd.unused c (by simpa using h2) (mem_range.1 h1)]; simp]
      exact sum_congr rfl fun c hc => by rw [(used c (mem_range.1 hc)).2, mul_assoc]
    rw [hw.1, sum_range_succ] at e1
    push_cast at e e1
    rw [e2, l3, eg, hd.last] at e1
    have unit : IsUnit ((2 : ZMod m) ^ 64) := ((ZMod.isUnit_iff_coprime 2 m).2
      ((Nat.odd_iff.2 (by have := hp.four; omega)).coprime_two_left)).pow _
    have e3 : ((r.val : ℤ) : ZMod m) = (x i : ℤ) := unit.mul_right_cancel (by rw [← e]; push_cast; linear_combination e1)
    rw [← Int.emod_eq_of_lt (a := r.val) (b := m) (by omega) (by omega)]
    exact (ZMod.intCast_eq_intCast_iff _ _ _).1 e3
  · unfold Sums.residues_loop1.body
    simp only [hn, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h.1.trans ho, fun i hi => h.2.1 i (by omega) (by omega)⟩
theorem sums_integers {s e n x} (hs : SumsAre s e 2 n x) (small : ∀ i < n, |x i| ≤ cap 2) :
    Sums.integers s ⦃ r => Ints r.val n x ⦄ := by
  have := hs.primes
  unfold Sums.integers
  step
  refine spec_bind (back_spec hs) fun b ⟨b1, b2, b3, b4⟩ => aux_bind (by simp) fun t T => aux_bind (by simp) fun t' T' => ?_
  have p0 : t.prime.val = 2305843009211662337 := T.prime
  have p1 : t'.prime.val = 2305843009211596801 := T'.prime
  refine spec_bind reciprocals_spec fun a ha => ?_
  step as ⟨z, hz, hz'⟩
  simp only [secret_new, bind_tc_ok]
  unfold Sums.integers_loop
  refine cells (fun o : alloc.vec.Vec I128 => o.val) (fun _ => True) (fun i v => v.val = x i) _ _ _ z trivial
    (fun i it it' o hi hn _ hl _ => ?_) (by scalar_tac) fun it it' o hn _ h => ?_
  · unfold Sums.integers_loop.body
    simp only [hn, bind_tc_ok, aux_deref_mut_eq]
    refine spec_bind (digits_spec _ b1 (by omega) b2 b3 i (by omega) (fun c hc => b4 c hc i (by omega)) ha) fun d hd => ?_
    have e := aux_crt (by omega) hd.used (small i (by omega))
    have sm := abs_le.1 (small i (by omega))
    rw [← hd.last] at e
    have := hd.small; have := hd.lt 0 (by omega); have := hd.lt 1 (by omega)
    step as ⟨d0, h0⟩
    refine spec_bind (wide_spec _ _) fun u hu => ?_
    step as ⟨d1, h1⟩
    refine spec_bind (wide_spec _ _) fun v hv => ?_
    step as ⟨w, hw⟩
    refine spec_bind (wide_spec _ _) fun q hq => ?_
    step as ⟨d3, h3⟩
    step as ⟨k, hk⟩
    step as ⟨r, hr⟩
    step as ⟨y, hy⟩
    have : i.val < o.val.length := by scalar_tac
    step as ⟨_, back, _, t2⟩
    step as ⟨g, hg⟩
    refine ⟨back g, g, rfl, by simp [t2], ?_⟩
    have g0 : d.val[0]! = d0 := get_of h0; have g1 : d.val[1]! = d1 := get_of h1; have g3 : d.val[3]! = d3 := get_of h3
    simp only [sum_range_succ, range_zero, sum_empty, cof, cap, prod_range_succ, prod_empty, aux, g0, g1, g3] at *
    norm_num at e sm
    rw [hg, UScalar.hcast_val_eq, hy, hw, hr, hk, core.num.U128.wrapping_sub_val_eq, core.num.U128.wrapping_add_val_eq,
      core.num.U128.wrapping_mul_val_eq, cast_up, hu, hv, hq, p0, p1]
    simp only [UScalar.size, UScalarTy.numBits, IScalarTy.numBits, Int.bmod]
    split <;> omega
  · unfold Sums.integers_loop.body
    simp only [hn, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h.1.trans (by scalar_tac), fun i hi => h.2.1 i (by omega) (by omega)⟩
theorem sums_words {s e n x} (hs : SumsAre s e 1 n x) (small : ∀ i < n, |x i| ≤ cap 1) :
    Sums.words s ⦃ r => r.val.length = n ∧ ∀ i < n, signed r.val[i]! = x i ⦄ := by
  have := hs.primes
  unfold Sums.words
  step
  refine spec_bind (back_spec hs) fun b ⟨b1, b2, b3, b4⟩ => spec_bind reciprocals_spec fun a ha => ?_
  unfold Sums.words_loop
  refine cells (fun o : alloc.vec.Vec U64 => o.val) (fun _ => True) (fun i v => signed v = x i) _ _ _ b.values trivial
    (fun i it it' o hi hn _ hl old => ?_) (by omega) fun it it' o hn _ h => ?_
  · unfold Sums.words_loop.body
    simp only [hn, bind_tc_ok, aux_deref_mut_eq]
    refine spec_bind (digits_spec ⟨_, _, _, o⟩ b1 (by omega) b2 (hl.trans b3) i (by omega) (x := x i) (fun c hc => ?_) ha) fun d hd => ?_
    · obtain rfl : c = 0 := by omega
      have := b4 0 hc i (by omega)
      dsimp only
      rw [Nat.mul_zero, Nat.zero_add] at this ⊢
      rwa [old]
    have e := aux_crt (by omega) hd.used (small i (by omega))
    have sm := abs_le.1 (small i (by omega))
    rw [← hd.last] at e
    have s3 := hd.small; have s0 := hd.lt 0 (by omega)
    step as ⟨d0, h0⟩
    step as ⟨d3, h3⟩
    refine aux_bind (by simp) fun t T => ?_
    have p0 : t.prime.val = 2305843009211662337 := T.prime
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    have : i.val < o.val.length := by omega
    step as ⟨_, back, _, t2⟩
    refine ⟨back v, v, rfl, by simp [t2], ?_⟩
    have g0 : d.val[0]! = d0 := get_of h0; have g3 : d.val[3]! = d3 := get_of h3
    simp only [sum_range_succ, range_zero, sum_empty, cof, cap, prod_range_succ, prod_empty, aux, g0, g3] at e sm
    rw [g0] at s0; rw [g3] at s3
    norm_num only [if_true, if_false, Nat.cast_ofNat, Nat.cast_one, Nat.cast_mul, mul_one, one_mul, zero_add] at e sm
    have ev : v.val = (d0.val + (2 ^ 64 - d3.val * 2305843009211662337 % 2 ^ 64)) % 2 ^ 64 := by
      rw [hv, hu, core.num.U64.wrapping_sub_val_eq, core.num.U64.wrapping_mul_val_eq, p0]; simp only [UScalar.size, UScalarTy.numBits]
    have := one_word s0 s3 e (abs_lt.2 ⟨by linarith only [sm.1], by linarith only [sm.2]⟩)
    rewrite [← ev] at this
    exact this
  · unfold Sums.words_loop.body
    simp only [hn, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h.1.trans (by omega), fun i hi => h.2.1 i (by omega) (by omega)⟩
end Refine.MoulinUnaided.Ring
