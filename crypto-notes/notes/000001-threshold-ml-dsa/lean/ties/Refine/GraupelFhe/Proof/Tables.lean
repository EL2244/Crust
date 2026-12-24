import Refine.GraupelFhe.Proof.TablesBase
/-! # The constructors form the tables -/
noncomputable section
namespace Refine.GraupelFhe
open Aeneas Aeneas.Std Aeneas.Std.WP Finset Graupel graupel_fhe Rust Result ControlFlow

theorem odd_log_spec (base x q : U64) {p : ℕ} [Fact p.Prime] (hq : q.val = p) {ψ ψ' : ZMod p} (hb : base.val = ψ.val)
    (hx : x.val = ψ'.val) (h : IsPrimitiveRoot ψ 512) (h' : IsPrimitiveRoot ψ' 512) :
    opening.odd_log base x q ⦃ k => k.val % 2 = 1 ∧ k.val < 512 ∧ ψ ^ k.val = ψ' ⦄ := by
  obtain ⟨k0, h1, h2, h3⟩ := h.isPrimitiveRoot_iff.1 h'
  have h4 : k0 % 2 = 1 := by
    by_contra c
    have := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left (show 2 ∣ k0 by omega) h2) (by norm_num)
    omega
  have hp := (Fact.out : p.Prime).one_lt
  unfold opening.odd_log opening.odd_log_loop
  refine loop.spec_decr_nat (fun k => k0 - k.val) (fun k => k.val % 2 = 1 ∧ k.val ≤ k0) _ _ _ ?_ ⟨by simp, by simp; omega⟩
  rintro k ⟨a1, a2⟩
  unfold opening.odd_log_loop.body
  step as ⟨e, he⟩
  step as ⟨y, hy⟩
  rw [he, cast64, hq, val_pow, hb, ZMod.natCast_zmod_val] at hy
  by_cases c : ψ ^ k.val = ψ'
  · have : y = x := by rw [UScalar.eq_equiv, hy, hx, c]
    simp only [this, bne_self_eq_false, Bool.false_eq_true, if_false, spec_ok]
    exact ⟨a1, by omega, c⟩
  · have : (y != x) = true := by
      rw [bne_iff_ne]; rintro rfl
      exact c (ZMod.val_injective _ (hy.symm.trans hx))
    have : k.val ≠ k0 := fun e => c (e ▸ h3)
    simp only [‹(y != x) = true›, if_true]
    step as ⟨k1, hk1⟩
    step
    omega

theorem generator_log_spec (base x : U64) (r : Usize) (q : U64) {p : ℕ} [Fact p.Prime] (hq : q.val = p) {ω ω' : ZMod p}
    (hb : base.val = ω.val) (hx : x.val = ω'.val) (hr : r.val = 7 ∨ r.val = 11) (h : IsPrimitiveRoot ω r.val)
    (h' : IsPrimitiveRoot ω' r.val) :
    opening.generator_log base x r q ⦃ e => e.val < r.val - 1 ∧ ω ^ generator r.val ^ e.val = ω' ⦄ := by
  have : NeZero r.val := ⟨by omega⟩
  obtain ⟨k0, h1, h2, h3⟩ := h.isPrimitiveRoot_iff.1 h'
  obtain ⟨e0, h4, h5⟩ : ∃ e < r.val - 1, generator r.val ^ e % r.val = k0 := by
    have : ∀ r ∈ [7, 11], ∀ k < r, Nat.Coprime k r → ∃ e < r - 1, generator r ^ e % r = k := by decide +kernel
    exact this _ (by simpa using hr) _ h1 h2
  have hp := (Fact.out : p.Prime).one_lt
  unfold opening.generator_log opening.generator_log_loop
  refine loop.spec_decr_nat (fun e => e0 - e.val) (fun e => e.val ≤ e0) _ _ _ ?_ (by simp)
  rintro k a2
  unfold opening.generator_log_loop.body
  step with power_of_generator_spec r k (by omega) as ⟨g, hg⟩
  step as ⟨e, he⟩
  step as ⟨y, hy⟩
  rw [he, cast64, hq, val_pow, hb, ZMod.natCast_zmod_val, hg, ← pow_eq_pow_mod _ h.pow_eq_one] at hy
  by_cases c : ω ^ generator r.val ^ k.val = ω'
  · have : y = x := by rw [UScalar.eq_equiv, hy, hx, c]
    simp only [this, bne_self_eq_false, Bool.false_eq_true, if_false, spec_ok]
    exact ⟨by omega, c⟩
  · have : (y != x) = true := by
      rw [bne_iff_ne]; rintro rfl
      exact c (ZMod.val_injective _ (hy.symm.trans hx))
    have : k.val ≠ e0 := fun e => c (by rw [e, pow_eq_pow_mod _ h.pow_eq_one, h5, h3])
    simp only [‹(y != x) = true›, if_true]
    step as ⟨k1, hk1⟩
    step as ⟨k2, hk2⟩
    step
    omega

theorem brv_facts : ∀ j < 256, Fips204.Ntt.brv j < 256 ∧ Fips204.Ntt.brv (Fips204.Ntt.brv j) = j := by decide +kernel

theorem entryOrder_of {i : ℕ} (hi : i < 8) {ψ : ZMod (prime i)} (h : IsPrimitiveRoot ψ 512) {k : ℕ} (hk : k % 2 = 1)
    (e : ψ ^ k = root i ^ 385) {order : Array U8 256#usize}
    (ho : ∀ j < 256, order.val[j]!.val = Fips204.Ntt.brv ((2 * Fips204.Ntt.brv j + 1) * k % 512 / 2)) : EntryOrder i ψ order := by
  have h1 (j : ℕ) (hj : j < 256) : Digest.Transform.root ψ order.val[j]!.val = Digest.Transform.root (root i ^ 385) j := by
    have : (2 * Fips204.Ntt.brv j + 1) * k % 2 = 1 := by rw [Nat.mul_mod, hk]; omega
    rw [ho j hj, Digest.Transform.root, Digest.Transform.root, (brv_facts _ (by omega)).2, ← e, ← pow_mul,
      show 2 * ((2 * Fips204.Ntt.brv j + 1) * k % 512 / 2) + 1 = (2 * Fips204.Ntt.brv j + 1) * k % 512 by omega,
      ← pow_eq_pow_mod _ h.pow_eq_one, mul_comm]
  refine ⟨h1, fun j hj j' hj' c => ?_⟩
  have h2 := (h1 j hj).symm.trans (c ▸ h1 j' hj')
  have h3 : IsPrimitiveRoot (root i ^ 385) 512 := (root_primitive i hi).pow (by norm_num) (by norm_num)
  have := brv_facts j hj
  have := brv_facts j' hj'
  have h4 := h3.pow_inj (by omega) (by omega) h2
  have h5 : Fips204.Ntt.brv j = Fips204.Ntt.brv j' := by omega
  rw [← (brv_facts j hj).2, h5, (brv_facts j' hj').2]

theorem order_step (k j : Usize) (hk : k.val < 512) (hj : j.val < 256) (x : Array U8 256#usize) {σ : Type} (f : Array U8 256#usize → σ) :
    (do let i ← kernel.exponent j
        let i1 ← i * k
        let i2 ← kernel.entry i1
        let i3 ← lift (UScalar.cast .U8 i2)
        let a ← Array.update x j i3
        ok (f a)) ⦃ r => ∃ v : U8, v.val = Fips204.Ntt.brv ((2 * Fips204.Ntt.brv j.val + 1) * k.val % 512 / 2) ∧ r = f (x.set j v) ⦄ := by
  step as ⟨a, ha⟩
  rw [Nat.mod_eq_of_lt hj] at ha
  have := brv_facts _ hj
  have : a.val * k.val ≤ 512 * 512 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  step as ⟨d, hd⟩
  step as ⟨y, hy⟩
  have := brv_facts (b.val % 512 / 2) (by omega)
  refine ⟨d, ?_, by rw [hy]⟩
  rw [hd, UScalar.cast_val_eq, Nat.mod_eq_of_lt (by simp; omega), hc, hb, ha]

theorem crt_spec (i : ℕ) (hi : i < 8) (q : U64) (hq : q.val = prime i) :
    opening.product_but q q ⦃ x => i < 6 → x.val = Q / prime i % prime i ⦄ := by
  have hp := prime_range i hi
  let l : List ℕ := [232798721, 234572801, 232207361, 231024641, 236346881, 236938241]
  have hl (k : ℕ) (hk : k < 6) : opening.PRIMES.val[k]!.val = l.getD k 1 := by
    unfold opening.PRIMES; revert k; decide +kernel
  unfold opening.product_but opening.product_but_loop
  refine index_loop _ (fun k x => x.val = ((l.take k).filter (· ≠ prime i)).prod % prime i) _ _ _ _ (by simp)
    (by simpa using (Nat.mod_eq_of_lt (show 1 < prime i by omega)).symm) (fun k it it' x hk e hx => ?_) (fun it it' x e hx => ?_)
  · have hk' : k.val < 6 := by simpa [opening.LIMBS] using hk
    have e1 : l.take (k.val + 1) = l.take k.val ++ [l.getD k.val 1] := by
      have : ∀ k < 6, l.take (k + 1) = l.take k ++ [l.getD k 1] := by decide
      exact this _ hk'
    simp only [opening.product_but_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    have ea : a.val = l.getD k.val 1 := by rw [← hl _ hk', ha]; simp [hk']
    by_cases c : a = q
    · simp only [c, bne_self_eq_false, Bool.false_eq_true, if_false, spec_ok]
      refine ⟨x, rfl, ?_⟩
      rw [e1, ← ea, c, hq, hx]; simp
    · have : (a != q) = true := by simpa using c
      simp only [this, if_true]
      step as ⟨a', ha'⟩
      obtain rfl : a = a' := ha.trans ha'.symm
      step as ⟨b, hb⟩
      step as ⟨y, hy⟩
      refine ⟨y, rfl, ?_⟩
      have : a.val ≠ prime i := fun e => c (by rw [UScalar.eq_equiv, e, hq])
      rw [e1, ← ea, hy, hb, hx, hq]
      simp [this]
  · simp only [opening.product_but_loop.body, e, bind_tc_ok]
    refine ⟨x, rfl, fun h6 => ?_⟩
    have : ∀ i < 6, ((l.take 6).filter (· ≠ prime i)).prod = Q / prime i := by decide +kernel
    rw [hx, ← this i h6]
    simp [opening.LIMBS]

/-- The roots of the small ring's own order, and of a row's. -/
abbrev ownRoot (i : ℕ) : ZMod (prime i) := firstRoot [7, 11] i
abbrev rowRoot (i : ℕ) : ZMod (prime i) := firstRoot [] i

theorem whole_spec (i : ℕ) (hi : i < 8) (q : U64) (hq : q.val = prime i) (odd : Slice Usize) (e : odd.val.map (·.val) = [7, 11]) :
    kernel.portable.Portable.new odd q ⦃ K => IsKernel K (ownRoot i ^ 77) [(7, ownRoot i ^ 5632), (11, ownRoot i ^ 3584)] ⦄ :=
  Portable.new_spec (os := [7, 11]) (by simp [shapes]) i hi q hq odd e
theorem row_spec (i : ℕ) (hi : i < 8) (q : U64) (hq : q.val = prime i) (odd : Slice Usize) (e : odd.val.map (·.val) = []) :
    kernel.portable.Portable.new odd q ⦃ K => IsKernel K (rowRoot i ^ 1) [] ⦄ :=
  Portable.new_spec (os := []) (by simp [shapes]) i hi q hq odd e

theorem Limb.new_own (i : ℕ) (hi : i < 8) (q : U64) (hq : q.val = prime i) : opening.Limb.new q ⦃ L =>
    IsKernel L.whole (ownRoot i ^ 77) [(7, ownRoot i ^ 5632), (11, ownRoot i ^ 3584)] ∧
    RowOrder i (ownRoot i ^ 5632) (ownRoot i ^ 3584) L.rows.val ∧ EntryOrder i (ownRoot i ^ 77) L.order ∧
    IsKernel L.row (rowRoot i ^ 1) [] ∧ (i < 6 → L.crt.val = inverseMod (Q / prime i) (prime i)) ⦄ := by
  have pp := prime_prime i hi
  have hp := prime_range i hi
  have : Fact (prime i).Prime := ⟨pp⟩
  have hw : IsPrimitiveRoot (ownRoot i) 39424 := firstRoot_primitive (os := [7, 11]) (by simp [shapes]) hi
  have hb := root_primitive i hi
  have hψ : IsPrimitiveRoot (ownRoot i ^ 77) 512 := hw.pow (by norm_num) (by norm_num)
  have hz : IsPrimitiveRoot (ownRoot i ^ 5632) 7 := hw.pow (by norm_num) (by norm_num)
  have hu : IsPrimitiveRoot (ownRoot i ^ 3584) 11 := hw.pow (by norm_num) (by norm_num)
  unfold opening.Limb.new
  step as ⟨s, hs⟩
  step with Tables.main_spec i hi q hq s (by simp [hs]) as ⟨big, hbig⟩
  step as ⟨s1, hs1⟩
  step with Tables.first_spec (os := [7, 11]) (by simp [shapes]) i hi q hq s1 (by simp [hs1]) as ⟨small, hsmall⟩
  step with odd_log_spec small.psi big.psi q hq hsmall.psi hbig.psi hψ (hb.pow (by norm_num) (by norm_num)) as ⟨k, k1, k2, k3⟩
  have l1 : small.omega.val.length = 2 := hsmall.omega.1
  have l2 : big.omega.val.length = 3 := hbig.omega.1
  step as ⟨x0, hx0⟩
  step as ⟨y1, hy1⟩
  have e0 : x0.val = (ownRoot i ^ 5632).val := by simpa [hx0, l1] using hsmall.omega.2 0 (by simp)
  have e1 : y1.val = (root i ^ 28160).val := by simpa [hy1, l2] using hbig.omega.2 1 (by simp)
  step with generator_log_spec x0 y1 7#usize q hq e0 e1 (by simp) hz (hb.pow (by norm_num) (by norm_num)) as ⟨a, a1, a2⟩
  step as ⟨x1, hx1⟩
  step as ⟨y2, hy2⟩
  have e2 : x1.val = (ownRoot i ^ 3584).val := by simpa [hx1, l1] using hsmall.omega.2 1 (by simp)
  have e3 : y2.val = (root i ^ 17920).val := by simpa [hy2, l2] using hbig.omega.2 2 (by simp)
  step with generator_log_spec x1 y2 11#usize q hq e2 e3 (by simp) hu (hb.pow (by norm_num) (by norm_num)) as ⟨b, b1, b2⟩
  simp [generator] at a1 a2 b1 b2
  have l0 : opening.Limb.new_loop0 { start := 0#usize, «end» := 60#usize } a b (alloc.vec.Vec.new Usize) ⦃ v =>
      v.val.length = 60 ∧ ∀ r < 60, v.val[r]!.val = (r / 10 + a.val) % 6 * 10 + (r % 10 + b.val) % 10 ⦄ := by
    unfold opening.Limb.new_loop0
    refine spec_mono (push_loop _ (fun r (x : Usize) => x.val = (r / 10 + a.val) % 6 * 10 + (r % 10 + b.val) % 10) _ _ rfl
      (fun r it it' v hr e hv => ?_) (fun it it' v e => by simp [opening.Limb.new_loop0.body, e])) fun r h => by simpa using h
    have hr' : r.val < 60 := by simpa using hr
    simp only [opening.Limb.new_loop0.body, e, bind_tc_ok]
    step*
  step with l0 as ⟨rows, r1, r2⟩
  have l3 : opening.Limb.new_loop1 { start := 0#usize, «end» := kernel.ROW } k (Array.repeat 256#usize 0#u8) ⦃ o =>
      ∀ j < 256, o.val[j]!.val = Fips204.Ntt.brv ((2 * Fips204.Ntt.brv j + 1) * k.val % 512 / 2) ⦄ := by
    unfold opening.Limb.new_loop1
    refine spec_mono (fill_loop _ (fun j (x : U8) => x.val = Fips204.Ntt.brv ((2 * Fips204.Ntt.brv j + 1) * k.val % 512 / 2)) _ _ _
      (by simp) (by simp [kernel.ROW]) (fun j it it' x _ hj e _ _ => ?_)
      (fun it it' v e => by simp [opening.Limb.new_loop1.body, e])) fun r h j hj => h.1 j (by simp) (by simpa [kernel.ROW] using hj)
    simp only [opening.Limb.new_loop1.body, e, bind_tc_ok]
    exact order_step k j k2 (by simpa [kernel.ROW] using hj) x fun a => cont (it', a)
  step with l3 as ⟨order, ho⟩
  step as ⟨s2, hs2⟩
  step with whole_spec i hi q hq s2 (by simp [hs2]) as ⟨K, hK⟩
  step as ⟨s3, hs3⟩
  step with row_spec i hi q hq s3 (by simp [hs3, Std.Array.empty]) as ⟨K', hK'⟩
  step with crt_spec i hi q hq as ⟨c, hc⟩
  step with invm_spec c q (hq ▸ pp) (by omega) as ⟨d, hd⟩
  refine ⟨hK, ⟨r1, fun r hr => ?_, fun r hr r' hr' e => ?_⟩, entryOrder_of hi hψ k1 k3 ho, hK', fun h6 => ?_⟩
  · rw [r2 r hr]
    refine ⟨by omega, ?_, ?_⟩
    · have : ∀ x < 6, ∀ a < 6, 3 ^ ((x + a) % 6) % 7 = 3 ^ a * 3 ^ x % 7 := by decide
      rw [show ((r / 10 + a.val) % 6 * 10 + (r % 10 + b.val) % 10) / 10 = (r / 10 + a.val) % 6 by omega, ← a2,
        pow_eq_pow_mod _ hz.pow_eq_one, this _ (by omega) _ a1, ← pow_eq_pow_mod _ hz.pow_eq_one, pow_mul]
    · have : ∀ x < 10, ∀ a < 10, 2 ^ ((x + a) % 10) % 11 = 2 ^ a * 2 ^ x % 11 := by decide
      rw [show ((r / 10 + a.val) % 6 * 10 + (r % 10 + b.val) % 10) % 10 = (r % 10 + b.val) % 10 by omega, ← b2,
        pow_eq_pow_mod _ hu.pow_eq_one, this _ (by omega) _ b1, ← pow_eq_pow_mod _ hu.pow_eq_one, pow_mul]
  · have := r2 r hr
    have := r2 r' hr'
    have := congrArg UScalar.val e
    omega
  · rw [hd, hc h6, inverseMod, hq, ZMod.natCast_mod]

theorem Limb.new_spec (i : ℕ) (hi : i < 8) (q : U64) (hq : q.val = prime i) : opening.Limb.new q ⦃ L => IsLimb i L ⦄ :=
  spec_mono (Limb.new_own i hi q hq) fun _ h => ⟨_, _, _, _, h⟩

theorem limbs_spec : opening.Ring.new ⦃ r => ∀ i, ∀ h : i < 6, IsLimb i (r.val[i]'(by simpa using h)) ⦄ := by
  have hl (k : ℕ) (hk : k < 6) : opening.PRIMES.val[k]!.val = prime k := by
    unfold opening.PRIMES; revert k; decide +kernel
  unfold opening.Ring.new opening.limbs
  step as ⟨q0, h0⟩
  step with Limb.new_spec 0 (by omega) q0 (by rw [← hl 0 (by omega), h0]; simp) as ⟨l0, g0⟩
  step as ⟨q1, h1⟩
  step with Limb.new_spec 1 (by omega) q1 (by rw [← hl 1 (by omega), h1]; simp) as ⟨l1, g1⟩
  step as ⟨q2, h2⟩
  step with Limb.new_spec 2 (by omega) q2 (by rw [← hl 2 (by omega), h2]; simp) as ⟨l2, g2⟩
  step as ⟨q3, h3⟩
  step with Limb.new_spec 3 (by omega) q3 (by rw [← hl 3 (by omega), h3]; simp) as ⟨l3, g3⟩
  step as ⟨q4, h4⟩
  step with Limb.new_spec 4 (by omega) q4 (by rw [← hl 4 (by omega), h4]; simp) as ⟨l4, g4⟩
  step as ⟨q5, h5⟩
  step with Limb.new_spec 5 (by omega) q5 (by rw [← hl 5 (by omega), h5]; simp) as ⟨l5, g5⟩
  intro i hi
  interval_cases i <;> assumption

theorem IsRing.limb {r : opening.Ring} (hr : IsRing r) : ∀ i, ∀ h : i < 6, IsLimb i (r.val[i]'(by simpa using h)) := by
  have := limbs_spec
  rw [show opening.Ring.new = ok r from hr, spec_ok] at this
  exact this

theorem pick_eq (b : Bool) (odd : Slice Usize) (q : U64) : kernel.Kernel.pick b odd q = kernel.Kernel.new odd q := by
  cases b <;> simp [kernel.Kernel.pick, kernel.Kernel.new]

theorem PublicLimb.new_spec (i : ℕ) (hi : i < 8) (q : U64) (hq : q.val = prime i) (b : Bool) :
    opening.public.PublicLimb.new q b ⦃ L => ∃ ψ z u ψ₀, IsPublicLimb i L ψ z u ψ₀ ⦄ := by
  have : Fact (prime i).Prime := ⟨prime_prime i hi⟩
  have hψ : IsPrimitiveRoot (rowRoot i ^ 1) 512 := (firstRoot_primitive (os := []) (by simp [shapes]) hi).pow (by norm_num) (by norm_num)
  unfold opening.public.PublicLimb.new
  step with Limb.new_own i hi q hq as ⟨L, h1, h2, h3, h4, h5⟩
  step as ⟨s, hs⟩
  step with Tables.first_spec (os := []) (by simp [shapes]) i hi q hq s (by simp [hs, Std.Array.empty]) as ⟨t, ht⟩
  step as ⟨s1, hs1⟩
  step with Tables.main_spec i hi q hq s1 (by simp [hs1]) as ⟨big, hbig⟩
  step with odd_log_spec t.psi big.psi q hq ht.psi hbig.psi hψ ((root_primitive i hi).pow (by norm_num) (by norm_num)) as ⟨k, k1, k2, k3⟩
  have l3 : opening.public.PublicLimb.new_loop { start := 0#usize, «end» := kernel.ROW } (Array.repeat 256#usize 0#u8) k ⦃ o =>
      ∀ j < 256, o.val[j]!.val = Fips204.Ntt.brv ((2 * Fips204.Ntt.brv j + 1) * k.val % 512 / 2) ⦄ := by
    unfold opening.public.PublicLimb.new_loop
    refine spec_mono (fill_loop _ (fun j (x : U8) => x.val = Fips204.Ntt.brv ((2 * Fips204.Ntt.brv j + 1) * k.val % 512 / 2)) _ _ _
      (by simp) (by simp [kernel.ROW]) (fun j it it' x _ hj e _ _ => ?_)
      (fun it it' v e => by simp [opening.public.PublicLimb.new_loop.body, e])) fun r h j hj => h.1 j (by simp) (by simpa [kernel.ROW] using hj)
    simp only [opening.public.PublicLimb.new_loop.body, e, bind_tc_ok]
    exact order_step k j k2 (by simpa [kernel.ROW] using hj) x fun a => cont (it', a)
  step with l3 as ⟨order, ho⟩
  simp only [pick_eq]
  unfold kernel.Kernel.new
  step as ⟨s2, hs2⟩
  step with whole_spec i hi q hq s2 (by simp [hs2]) as ⟨K, hK⟩
  step as ⟨s3, hs3⟩
  step with row_spec i hi q hq s3 (by simp [hs3, Std.Array.empty]) as ⟨K', hK'⟩
  exact ⟨_, _, _, _, hK, h2, h3, hK', entryOrder_of hi hψ k1 k3 ho⟩

/-- The tables of all eight primes on the public side. -/
def IsPublicRing (l : List opening.public.PublicLimb) : Prop :=
  l.length = 8 ∧ ∀ i, ∀ h : i < l.length, ∃ ψ z u ψ₀, IsPublicLimb i l[i] ψ z u ψ₀

theorem primes_spec : opening.public.primes ⦃ v => v.val.length = 8 ∧ ∀ i < 8, v.val[i]!.val = prime i ⦄ := by
  unfold opening.public.primes
  have hl : bgv.PRIMES.val.length = 34 := by simp
  have e6 : opening.LIMBS.val = 6 := by simp [opening.LIMBS]
  have e29 : bgv.LEVELS.val = 29 := by simp [bgv.LEVELS]
  step as ⟨s, hs, ls⟩
  obtain ⟨⟨s'⟩, es, rfl⟩ := spec_imp_exists (alloc.slice.Slice.to_vec_spec core.clone.CloneU64 s fun _ _ => rfl)
  rw [es, bind_tc_ok]
  step as ⟨n, hn⟩
  step as ⟨s1, hs1, ls1⟩
  refine spec_mono (extend_spec' _ (fun _ => rfl) _ _ (by have := @usize_big; simp; scalar_tac)) fun r hr => ?_
  rw [hr, vec_mk_val, hs, hs1, hn, e6, e29]
  unfold bgv.PRIMES
  decide +kernel

@[step] theorem PublicRing.on_spec (b : Bool) : opening.public.PublicRing.on b ⦃ r => IsPublicRing r.val ⦄ := by
  unfold opening.public.PublicRing.on opening.public.PublicRing.on_loop
  step with primes_spec as ⟨v, v1, v2⟩
  have := index_loop (fun x => opening.public.PublicRing.on_loop.body b v x.1 x.2)
    (fun k l => l.val.length = k ∧ ∀ i, ∀ h : i < l.val.length, ∃ ψ z u ψ₀, IsPublicLimb i l.val[i] ψ z u ψ₀)
    (fun l => IsPublicRing l.val) 0#usize (alloc.vec.Vec.len v) (alloc.vec.Vec.new _) (by simp) (by simp)
    (fun k it it' l hk e hl => ?_) (fun it it' l e hl => ?_)
  · step with this as ⟨l, hl⟩
    exact hl
  · have hk' : k.val < 8 := by simpa [v1] using hk
    simp only [opening.public.PublicRing.on_loop.body, e, bind_tc_ok]
    step as ⟨q, hq⟩
    step with PublicLimb.new_spec k.val hk' q (by rw [← v2 _ hk', hq]; simp [v1, hk']) b as ⟨ψ, z, u, ψ₀, L, hL⟩
    have := hl.1
    step as ⟨l', hl'⟩
    refine ⟨l', rfl, by simp [hl', hl.1], fun i h => ?_⟩
    simp only [hl'] at h ⊢
    by_cases c : i < l.val.length
    · rw [List.getElem_append_left c]; exact hl.2 i c
    · obtain rfl : i = k.val := by simp at h; omega
      rw [List.getElem_append_right (by omega)]
      exact ⟨ψ, z, u, ψ₀, by simpa using hL⟩
  · simp only [opening.public.PublicRing.on_loop.body, e, bind_tc_ok]
    exact ⟨l, rfl, by simpa [v1] using hl.1, hl.2⟩
@[step] theorem PublicRing.new_spec : opening.public.PublicRing.new ⦃ r => IsPublicRing r.val ⦄ := PublicRing.on_spec false

end Refine.GraupelFhe
