import Refine.GraupelFhe.Proof.Wide
import Refine.GraupelFhe.Proof.Each
/-! # Values centred modulo a product of primes, moved to other primes -/
noncomputable section
namespace Refine.GraupelFhe
open Aeneas Aeneas.Std Aeneas.Std.WP Finset Graupel graupel_fhe

theorem div_eq_but {f : ℕ → ℕ} {K i : ℕ} (hi : i < K) (h : 0 < f i) : (∏ j ∈ range K, f j) / f i = but f K i := by
  rw [← mul_but f hi, Nat.mul_div_cancel_left _ h]

/-- The sum of y_i q / p_i, less q times the count of thresholds that it passes, is the centred value. -/
theorem centred_crt {f : ℕ → ℕ} {K : ℕ} (hf : Small f K) (cop : ∀ i < K, ∀ j < K, i ≠ j → Nat.Coprime (f i) (f j))
    (odd : (∏ j ∈ range K, f j) % 2 = 1) (y : ℕ → ℕ) (c : ℤ) (hy : ∀ i < K, y i < f i)
    (hc : ∀ i < K, (y i : ZMod (f i)) * (but f K i : ℕ) = c) :
    (∑ i ∈ range K, y i * but f K i : ℕ) - (∑ i ∈ range K, if threshold (∏ j ∈ range K, f j) i ≤
      ∑ i ∈ range K, y i * but f K i then 1 else 0 : ℕ) * ((∏ j ∈ range K, f j : ℕ) : ℤ) =
      (c : ZMod (∏ j ∈ range K, f j)).valMinAbs := by
  have : NeZero (∏ j ∈ range K, f j) := ⟨by omega⟩
  have hd : ((∏ j ∈ range K, f j : ℕ) : ℤ) ∣ (∑ i ∈ range K, y i * but f K i : ℕ) - c := by
    rw [Nat.cast_prod]
    refine prod_dvd_of_coprime (fun i hi j hj e => Nat.isCoprime_iff_coprime.2 (cop i (mem_range.1 hi) j (mem_range.1 hj) e))
      fun i hi => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ?_
    push_cast
    rw [sum_eq_single_of_mem i hi fun j hj e => ?_, hc i (mem_range.1 hi), sub_self]
    rw [(ZMod.natCast_eq_zero_iff (but f K j) _).2 ?_, mul_zero]
    have := dvd_prod_of_mem (fun k => if k = j then 1 else f k) hi
    rwa [if_neg e.symm] at this
  have hb (i : ℕ) (hi : i < K) : y i * but f K i < ∏ j ∈ range K, f j := by
    have e := mul_but f hi
    rw [← e] at odd ⊢
    exact Nat.mul_lt_mul_of_pos_right (hy i hi) (Nat.pos_of_ne_zero fun h => by simp [h] at odd)
  refine ((ZMod.valMinAbs_spec _ _).2 ⟨?_, ?_⟩).symm
  · rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast (∏ j ∈ range K, f j), ZMod.natCast_self, mul_zero, sub_zero, eq_comm,
      ← sub_eq_zero, ← Int.cast_sub]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hd
  · have hS : ∑ i ∈ range K, y i * but f K i ≤ K * ((∏ j ∈ range K, f j) - 1) := by
      have := sum_le_card_nsmul (range K) _ ((∏ j ∈ range K, f j) - 1) fun i hi => Nat.le_sub_one_of_lt (hb i (mem_range.1 hi))
      simpa using this
    have hK := hf.1
    generalize ∑ i ∈ range K, y i * but f K i = S at *
    generalize ∏ j ∈ range K, f j = q at *
    generalize hv : (∑ i ∈ range K, if threshold q i ≤ S then 1 else 0) = v
    have : v ≤ 3 ∧ v * q ≤ S + q / 2 ∧ S ≤ v * q + q / 2 := by
      by_cases h0 : threshold q 0 ≤ S <;> by_cases h1 : threshold q 1 ≤ S <;> by_cases h2 : threshold q 2 ≤ S <;> interval_cases K <;>
        simp only [sum_range_succ, range_zero, sum_empty, h0, h1, h2, if_true, if_false] at hv <;> subst hv <;>
        unfold threshold at h0 h1 h2 <;> omega
    rw [Set.mem_Ioc, ← Nat.cast_mul]
    omega

/-- The roots of the own orders of the eight limbs. -/
structure Roots where (ψ z u ψ₀ : (i : ℕ) → ZMod (prime i))
def HasRoots (l : List opening.public.PublicLimb) (ρ : Roots) : Prop :=
  l.length = 8 ∧ ∀ i, ∀ h : i < l.length, IsPublicLimb i l[i] (ρ.ψ i) (ρ.z i) (ρ.u i) (ρ.ψ₀ i)
theorem IsPublicRing.roots {l} (h : IsPublicRing l) : ∃ ρ, HasRoots l ρ := by
  have : ∀ i, ∃ ψ z u ψ₀ : ZMod (prime i), ∀ hi : i < l.length, IsPublicLimb i l[i] ψ z u ψ₀ := fun i => by
    by_cases hi : i < l.length
    · obtain ⟨ψ, z, u, ψ₀, e⟩ := h.2 i hi
      exact ⟨ψ, z, u, ψ₀, fun _ => e⟩
    · exact ⟨0, 0, 0, 0, fun h => absurd h hi⟩
  choose ψ z u ψ₀ e using this
  exact ⟨⟨ψ, z, u, ψ₀⟩, h.1, e⟩
abbrev Roots.At (ρ : Roots) (i : ℕ) (L : opening.public.PublicLimb) : Prop := IsPublicLimb i L (ρ.ψ i) (ρ.z i) (ρ.u i) (ρ.ψ₀ i)
variable {ρ : Roots}
theorem limb_at {l : Slice opening.public.PublicLimb} (h : HasRoots l.val ρ) (i : Usize) (hi : i.val < 8) :
    Slice.index_usize l i ⦃ L => ρ.At i.val L ⦄ :=
  spec_mono (Slice.index_usize_spec l i (by have := h.1; simpa using (by omega : i.val < l.val.length))) fun _ e => e ▸ h.2 i _
theorem vec_limb_at {l : alloc.vec.Vec opening.public.PublicLimb} (h : HasRoots l.val ρ) (i : Usize) (hi : i.val < 8) :
    alloc.vec.Vec.index_usize l i ⦃ L => ρ.At i.val L ⦄ :=
  spec_mono (alloc.vec.Vec.index_usize_spec l i (by have := h.1; simpa using (by omega : i.val < l.val.length))) fun _ e => e ▸ h.2 i _
theorem Roots.At.modulus {i L} (h : ρ.At i L) : IsModulus (inner L.whole) (prime i) := h.whole.toIsModulus
/-- Slot s, in the own order of limb i, of the element with the integer coefficients c. -/
def Roots.value (ρ : Roots) (i : ℕ) (c : ℕ → ℤ) (s : ℕ) : ZMod (prime i) :=
  wholeValue (ρ.ψ i) (ρ.z i) (ρ.u i) (fun k => (c k : ZMod (prime i))) s
/-- The words v hold that element in slots, times the Montgomery factor. -/
def Own (ρ : Roots) (i : ℕ) (v : List U32) (c : ℕ → ℤ) : Prop := Res v 15360 fun s => 2 ^ 32 * ρ.value i c s
theorem wholeValue_mul {p : ℕ} (ψ z u κ : ZMod p) (c : ℕ → ZMod p) (s : ℕ) :
    wholeValue ψ z u (fun k => κ * c k) s = κ * wholeValue ψ z u c s := by
  simp only [wholeValue, valueAt, mul_sum, mul_assoc]
theorem Roots.value_congr {i} {c c' : ℕ → ℤ} (e : ∀ k < 15360, (c k : ZMod (prime i)) = c' k) (s : ℕ) :
    ρ.value i c s = ρ.value i c' s := by
  unfold Roots.value wholeValue; exact valueAt_congr e
theorem Own.congr {i v} {c c' : ℕ → ℤ} (h : Own ρ i v c) (e : ∀ k < 15360, (c k : ZMod (prime i)) = c' k) : Own ρ i v c' :=
  Res.congr h fun s _ => by rw [ρ.value_congr e s]

/-- The K primes from number first on. -/
def from' (first : ℕ) (i : ℕ) : ℕ := prime (first + i)
theorem prime_small : ∀ i < 8, 11 < prime i ∧ prime i < 2 ^ 30 ∧ prime i % 2 = 1 := by decide +kernel
theorem prime_coprime : ∀ i < 8, ∀ j < 8, i ≠ j → Nat.Coprime (prime i) (prime j) := by decide +kernel
theorem small_from {first K : ℕ} (hK : K ≤ 3) (h : first + K ≤ 8) : Small (from' first) K :=
  ⟨hK, fun i hi => by have := prime_small (first + i) (by omega); simp only [from']; omega⟩
/-- The limbs y_i and the multiple v of the values x. -/
def IsCentred {K : Usize} (c : lock.Centred K) (f : ℕ → ℕ) (x : ℕ → ℤ) : Prop :=
  (∀ i < K.val, c.primes.val[i]!.val = f i) ∧ c.terms.val.length = (K.val + 1) * 15360 ∧ (∀ w ∈ c.terms.val, w.val < 2 ^ 30) ∧
  ∀ j < 15360, (∑ i ∈ range K.val, c.terms.val[15360 * i + j]!.val * but f K.val i : ℕ) -
    (c.terms.val[15360 * K.val + j]!.val : ℤ) * (∏ i ∈ range K.val, f i : ℕ) = x j

theorem get_append_left {T : Type} [Inhabited T] {l l' : List T} {j : ℕ} (h : j < l.length) : (l ++ l')[j]! = l[j]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_append_left h]

theorem Centred.new_spec {K : Usize} (primes : Array U64 K) (terms : alloc.vec.Vec U32) (f : ℕ → ℕ) (c : ℕ → ℤ) (hf : Small f K.val)
    (cop : ∀ i < K.val, ∀ j < K.val, i ≠ j → Nat.Coprime (f i) (f j)) (odd : (∏ j ∈ range K.val, f j) % 2 = 1)
    (hp : ∀ i < K.val, primes.val[i]!.val = f i) (hl : terms.val.length = K.val * 15360)
    (hy : ∀ i < K.val, ∀ j < 15360, terms.val[15360 * i + j]!.val < f i ∧
      (terms.val[15360 * i + j]!.val : ZMod (f i)) * (but f K.val i : ℕ) = c j) :
    lock.Centred.new primes terms ⦃ r => IsCentred r f fun j => (c j : ZMod (∏ j ∈ range K.val, f j)).valMinAbs ⦄ := by
  have hK := hf.1
  unfold lock.Centred.new lock.Centred.new_loop
  step with wide_constants_spec primes f hf hp as ⟨o, t, hc⟩
  simp only [degree_eq, bind_tc_ok]
  let P (j : ℕ) (w : U32) : Prop := w.val = ∑ i ∈ range K.val, if threshold (∏ j ∈ range K.val, f j) i ≤
      ∑ i ∈ range K.val, terms.val[15360 * i + j]!.val * but f K.val i then 1 else 0
  apply spec_bind (Pₘ := fun v : alloc.vec.Vec U32 => ∃ e, v.val = terms.val ++ e ∧ Filled e 15360 P)
  · refine Rust.index_loop _ (fun k v => ∃ e, v.val = terms.val ++ e ∧ Filled e k P) _ _ _ _ (by simp) ⟨[], by simp, .nil _⟩ ?_ ?_
    · rintro j it it' v hj e ⟨ex, hv, hx⟩
      have hj' : j.val < 15360 := by simpa using hj
      have hx1 := hx.1
      have hvl : v.val.length = K.val * 15360 + j.val := by rw [hv, List.length_append, hl, hx1]
      have same (i : ℕ) (hi : i < K.val) : (alloc.vec.Vec.deref v).val[15360 * i + j.val]! = terms.val[15360 * i + j.val]! := by
        rw [deref_val, hv, get_append_left (by rw [hl]; nlinarith)]
      simp only [lock.Centred.new_loop.body, e, bind_tc_ok]
      step with multiple_spec (alloc.vec.Vec.deref v) j o t f hf hj' (by rw [deref_val]; omega)
        (fun i hi => by rw [same i hi]; exact (hy i hi j hj').1) hc as ⟨m, hm⟩
      step as ⟨v', hv'⟩
      refine ⟨v', rfl, ex ++ [m], by rw [hv', hv, List.append_assoc], hx.push ?_ rfl⟩
      show m.val = _
      have es : ∑ i ∈ range K.val, (alloc.vec.Vec.deref v).val[15360 * i + j.val]!.val * ((∏ j ∈ range K.val, f j) / f i) =
          ∑ i ∈ range K.val, terms.val[15360 * i + j.val]!.val * but f K.val i := sum_congr rfl fun i hi => by
        rw [same i (mem_range.1 hi), div_eq_but (mem_range.1 hi) (hf.2 i (mem_range.1 hi)).1]
      rw [hm, es]
    · rintro it it' v e hv
      simp only [lock.Centred.new_loop.body, e, bind_tc_ok]
      exact ⟨v, rfl, hv⟩
  · rintro v ⟨ex, hv, hx1, hx⟩
    rw [spec_ok]
    have last (j : ℕ) : v.val[15360 * K.val + j]! = ex[j]! := by
      rw [hv, List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by omega), hl, Nat.mul_comm, Nat.add_sub_cancel_left,
        List.getElem!_eq_getElem?_getD]
    refine ⟨hp, by simp only [hv, List.length_append, hl, hx1]; ring, fun w hw => ?_, fun j hj => ?_⟩
    · simp only [hv, List.mem_append] at hw
      rcases hw with hw | hw
      · obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hw
        have h1 := (hy (n / 15360) (by omega) (n % 15360) (by omega)).1
        have h2 := (hf.2 (n / 15360) (by omega)).2
        rw [Nat.div_add_mod, getElem!_pos terms.val n hn] at h1
        omega
      · obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hw
        have h1 : ex[n]!.val = _ := hx n (by omega)
        have h2 : ex[n]!.val ≤ K.val := h1 ▸ (sum_le_card_nsmul _ _ 1 fun _ _ => by split_ifs <;> simp).trans (by simp)
        rw [getElem!_pos ex n hn] at h2
        omega
    · simp only
      rw [last, show ex[j]!.val = _ from hx j hj, sum_congr rfl fun i hi => by
        rw [hv, get_append_left (by have := mem_range.1 hi; rw [hl]; nlinarith)]]
      exact centred_crt hf cop odd _ _ (fun i hi => (hy i hi j hj).1) fun i hi => (hy i hi j hj).2

theorem Centred.from_slots_spec (K : Usize) (limbs : Slice opening.public.PublicLimb) (first : Usize) (slots : Slice U32) (c : ℕ → ℤ)
    (hρ : HasRoots limbs.val ρ) (hK : K.val ≤ 3) (h8 : first.val + K.val ≤ 8) (hl : slots.val.length = K.val * 15360)
    (hs : ∀ i < K.val, Own ρ (first.val + i) (chunk 15360 i slots.val) c) :
    lock.Centred.from_slots K limbs first slots ⦃ r => IsCentred r (from' first.val)
      fun j => (c j : ZMod (∏ j ∈ range K.val, from' first.val j)).valMinAbs ⦄ := by
  have hf := small_from hK h8
  unfold lock.Centred.from_slots lock.Centred.from_slots_loop0 lock.Centred.from_slots_loop1
  simp only [degree_eq, bind_tc_ok]
  step as ⟨i, ei⟩
  step as ⟨i2, e2⟩
  step with Rust.extend_spec' core.clone.CloneU32 (fun _ => rfl) (alloc.vec.Vec.with_capacity U32 i2) slots (by simp) as ⟨terms, ht⟩
  replace ht : terms.val = slots.val := by simpa using ht
  apply spec_bind (Pₘ := fun a : Array U64 K => ∀ i < K.val, a.val[i]!.val = from' first.val i)
  · refine Rust.index_loop _ (fun k a => ∀ i < k, a.val[i]!.val = from' first.val i) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro i it it' a hi e ha
      simp only [lock.Centred.from_slots_loop0.body, e, bind_tc_ok]
      step as ⟨i1, e1⟩
      step with limb_at hρ as ⟨L, hL⟩
      step with Kernel.p_spec hL.modulus as ⟨p, hp⟩
      step as ⟨a', ha'⟩
      refine ⟨a', rfl, fun j hj => ?_⟩
      rw [ha', Array.set_val_eq, set_at _ _ _ (by simpa using hi)]
      split_ifs with d
      · rw [hp, e1, d, from']
      · exact ha j (by omega)
    · intro it it' a e ha
      simp only [lock.Centred.from_slots_loop0.body, e, bind_tc_ok]
      exact ⟨a, rfl, ha⟩
  intro primes hp
  let P (i : ℕ) (t : List U32) : Prop := Res (p := prime (first.val + i)) t 15360 fun j =>
    ((but (from' first.val) K.val i : ℕ) : ZMod (prime (first.val + i)))⁻¹ * (c j : ZMod (prime (first.val + i)))
  apply spec_bind (Pₘ := fun v : alloc.vec.Vec U32 => Chunks 15360 K.val P v.val slots.val)
  · refine Rust.index_loop _ (fun k v => Chunks 15360 k P v.val slots.val) _ _ _ _ (by simp) (ht ▸ Chunks.zero) ?_ ?_
    · intro i it it' v hi e hv
      have hvl := hv.1
      have : (i.val + 1) * 15360 ≤ K.val * 15360 := Nat.mul_le_mul_right _ hi
      simp only [lock.Centred.from_slots_loop1.body, e, bind_tc_ok, degree_eq]
      step as ⟨i1, e1⟩
      step with limb_at hρ as ⟨L, hL⟩
      rw [e1] at hL
      step as ⟨s, es⟩
      step with Kernel.r_spec hL.modulus as ⟨r, hr⟩
      step with array_at as ⟨p, ep⟩
      have hpv : p.val = prime (first.val + i.val) := by rw [ep, hp i hi, from']
      have b1 := hL.modulus.large
      have : r.val < p.val := by rw [hr, hpv]; exact Nat.mod_lt _ (by omega)
      step as ⟨i4, e4⟩
      step with array_at as ⟨p', ep'⟩
      obtain rfl : p = p' := ep.trans ep'.symm
      have h5 : p.val.Prime := hpv ▸ hL.modulus.prime
      step as ⟨scale, hsc⟩
      step as ⟨i7, e7⟩
      step as ⟨i8, e8⟩
      step as ⟨i10, e10⟩
      step with vec_chunk_mut (w := 15360) (j := i.val) as ⟨s1, bk, hs1, hbk⟩
      have : Fact (prime (first.val + i.val)).Prime := ⟨hL.modulus.prime⟩
      have p1 : Res s1.val 15360 (wholeValue (ρ.ψ (first.val + i.val)) (ρ.z _) (ρ.u _) fun k => 2 ^ 32 * (c k : ZMod _)) := by
        rw [hs1, hv.2.2 _ le_rfl]
        exact Res.congr (hs i hi) fun s _ => by rw [wholeValue_mul, Roots.value]
      step with Kernel.intt_whole hL.whole s1 scale _ p1 as ⟨s2, h2⟩
      refine ⟨_, rfl, hv.step (hbk s2 h2.1) (h2.congr fun k _ => ?_)⟩
      have eb : but (fun i => s.val[i]!.val) s.val.length i.val = but (from' first.val) K.val i.val := by
        rw [es, Array.val_to_slice, primes.property]
        exact but_congr hp
      rw [hsc, inv_cast hpv, e4, eb, hpv, ZMod.natCast_mod, Nat.cast_mul, val_two32 hr, mul_inv]
      have := two32_ne hL.modulus
      generalize (2 ^ 32 : ZMod (prime (first.val + i.val))) = R at this ⊢
      field_simp
    · intro it it' v e hv
      simp only [lock.Centred.from_slots_loop1.body, e, bind_tc_ok]
      exact ⟨v, rfl, hv⟩
  intro v hv
  have cop : ∀ i < K.val, ∀ j < K.val, i ≠ j → Nat.Coprime (from' first.val i) (from' first.val j) := fun i hi j hj e =>
    prime_coprime _ (by omega) _ (by omega) (by omega)
  refine Centred.new_spec primes v _ c hf cop ?_ hp (hv.1.trans hl) fun i hi j hj => ?_
  · exact Nat.odd_iff.1 (prod_induction _ Odd (fun _ _ => Odd.mul) odd_one fun i hi =>
      Nat.odd_iff.2 (prime_small _ (by have := mem_range.1 hi; omega)).2.2)
  · have : Fact (prime (first.val + i)).Prime := ⟨prime_prime _ (by omega)⟩
    have e := (hv.2.1 i hi).of_chunk j hj
    refine ⟨e ▸ ZMod.val_lt _, ?_⟩
    have nz : ((but (from' first.val) K.val i : ℕ) : ZMod (prime (first.val + i))) ≠ 0 := fun h => by
      have h1 : Nat.Coprime (from' first.val i) (but (from' first.val) K.val i) := Nat.Coprime.prod_right fun k hk => by
        split_ifs with d
        · exact Nat.coprime_one_right _
        · exact cop i hi k (mem_range.1 hk) (Ne.symm d)
      have := h1.eq_one_of_dvd ((ZMod.natCast_eq_zero_iff _ _).1 h)
      have := prime_small (first.val + i) (by omega)
      simp only [from'] at *
      omega
    show ((v.val[15360 * i + j]!.val : ℕ) : ZMod (prime (first.val + i))) *
      ((but (from' first.val) K.val i : ℕ) : ZMod (prime (first.val + i))) = (c j : ZMod (prime (first.val + i)))
    rw [e, ZMod.natCast_zmod_val, mul_right_comm, inv_mul_cancel₀ nz, one_mul]

theorem Centred.on_spec {K : Usize} (self : lock.Centred K) (L : opening.public.PublicLimb) (out : Slice U32) (f : ℕ → ℕ) (x : ℕ → ℤ)
    (i : ℕ) (hK : K.val ≤ 3) (hc : IsCentred self f x) (hL : ρ.At i L) (ho : out.val.length = 15360) :
    lock.Centred.on self L out ⦃ r => Own ρ i r.val x ⦄ := by
  obtain ⟨hp, hl, hb, hx⟩ := hc
  have b1 := hL.modulus.large
  have : NeZero (prime i) := ⟨by omega⟩
  unfold lock.Centred.on lock.Centred.on_loop
  step with Kernel.p_spec hL.modulus as ⟨p, ep⟩
  step with Kernel.r_spec hL.modulus as ⟨r, er⟩
  have hr : r.val < p.val := by rw [er, ep]; exact Nat.mod_lt _ (by omega)
  step as ⟨n, en⟩
  have eb (k : ℕ) : but (fun i => self.primes.to_slice.val[i]!.val) self.primes.to_slice.val.length k = but f K.val k := by
    rw [Array.val_to_slice, self.primes.property]
    exact but_congr hp
  let P (k : ℕ) (w : U64) : Prop := (w.val : ZMod (prime i)) = 2 ^ 32 * (but f K.val k : ℕ)
  apply spec_bind (Pₘ := fun y : lock.Centred K × alloc.vec.Vec U64 => y.1 = self ∧ Filled y.2.val K.val P)
  · refine Rust.index_loop _ (fun k v => Filled v.val k P) _ _ _ _ (by simp) (.nil _) ?_ ?_
    · intro k it it' v hk e hv
      have := hv.1
      simp only [lock.Centred.on_loop.body, e, bind_tc_ok]
      step as ⟨s, es⟩
      step as ⟨w, hw⟩
      step as ⟨v', hv'⟩
      refine ⟨v', rfl, hv.push ?_ hv'⟩
      show (w.val : ZMod (prime i)) = _
      rw [hw, es, eb, ep, ZMod.natCast_mod, Nat.cast_mul, val_two32 er]
    · intro it it' v e hv
      simp only [lock.Centred.on_loop.body, e, bind_tc_ok]
      exact ⟨_, rfl, rfl, hv⟩
  rintro ⟨self', v⟩ ⟨hs, hv⟩
  dsimp only at hs hv ⊢
  subst self'
  have := hv.1
  step as ⟨s, es⟩
  step as ⟨w, hw⟩
  have : w.val < p.val := hw ▸ Nat.mod_lt _ (by omega)
  step as ⟨w', hw'⟩
  step as ⟨v', hv'⟩
  have lv : v'.val.length = K.val + 1 := by rw [hv']; simp [hv.1]
  simp only [degree_eq, bind_tc_ok]
  step with Kernel.lincomb_strided_spec hL.modulus out (alloc.vec.Vec.deref self.terms) 15360#usize (alloc.vec.Vec.deref v')
    (by rw [ho]; norm_num) (fun j hj => by
      rw [deref_val, lv] at hj
      rw [deref_val, hl, ho]
      have : (j + 1) * 15360 ≤ (K.val + 1) * 15360 := Nat.mul_le_mul_right _ hj
      simp only [UScalar.ofNatCore_val_eq]; omega) (by rw [deref_val]; exact hb) as ⟨o, ho'⟩
  rw [ho] at ho'
  refine spec_mono (Kernel.ntt_whole hL.whole o (fun k => 2 ^ 32 * (x k : ZMod _)) (ho'.congr fun k hk => ?_))
    fun _ h => h.congr fun s _ => by rw [wholeValue_mul, Roots.value]
  simp only [deref_val, lv, UScalar.ofNatCore_val_eq]
  rw [sum_range_succ, ← hx k hk, sum_congr rfl fun j hj => by
    rw [hv', get_append_left (by have := mem_range.1 hj; omega), show (v.val[j]!.val : ZMod (prime i)) = _ from hv.2 j (mem_range.1 hj)]]
  have e1 : v'.val[K.val]! = w' := by rw [hv', ← hv.1]; simp
  have e2 : (w'.val : ZMod (prime i)) = -(2 ^ 32 * (∏ i ∈ range K.val, f i : ℕ)) := by
    rw [hw', Nat.cast_sub (by omega), ep, ZMod.natCast_self, hw, es, eb, ep, ZMod.natCast_mod, Nat.cast_mul, val_two32 er, but_all,
      zero_sub]
  rw [e1, e2]
  push_cast
  simp only [Nat.mul_comm 15360, mul_sub, mul_sum]
  rw [sub_eq_add_neg]
  congr 1
  · exact sum_congr rfl fun j _ => by ring
  · ring

end Refine.GraupelFhe
