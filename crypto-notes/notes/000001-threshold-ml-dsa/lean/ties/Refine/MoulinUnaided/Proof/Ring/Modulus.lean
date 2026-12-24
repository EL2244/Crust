import Refine.MoulinUnaided.Proof.Ring.Prime
import Refine.MoulinUnaided.Proof.Ring.Places
/-! # src/ring/prime.rs: products of primes -/
noncomputable section
namespace Refine.MoulinUnaided.Ring
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust moulin_unaided moulin_mpc Finset
open ring.prime
variable (m : Modulus)
theorem first_spec : Modulus.first m ⦃ r => r.val = first m ⦄ := by cases m <;> exact spec.ret rfl
theorem count_spec : Modulus.count m ⦃ r => r.val = count m ⦄ := by cases m <;> exact spec.ret rfl
theorem end_le : first m + count m ≤ 4 := by cases m <;> decide
theorem end_spec : Modulus.end m ⦃ r => r.val = first m + count m ⦄ := by
  have := end_le m; have := usize_big
  unfold Modulus.end
  refine spec_bind (first_spec m) fun a ha => spec_bind (count_spec m) fun b hb => ?_
  exact spec_mono (Usize.add_spec (by omega)) fun r h => by omega
/-- Each prime of m' is one of m. -/
def Within (m' m : Modulus) : Prop := first m ≤ first m' ∧ first m' + count m' ≤ first m + count m
theorem holds_spec (m' : Modulus) : Modulus.holds m m' ⦃ b => b = true ↔ Within m' m ⦄ := by
  unfold Modulus.holds Within
  refine spec_bind (first_spec m) fun a ha => spec_bind (first_spec m') fun b hb => ?_
  split
  · refine spec_bind (end_spec m') fun c hc => spec_bind (end_spec m) fun d hd => spec.ret ?_
    rw [decide_eq_true_eq]; constructor <;> intro <;> scalar_tac
  · exact spec.ret ⟨fun h => absurd h (by simp), fun h => by scalar_tac⟩

/-! ## The four primes -/
theorem prime_range {g : ℕ} : 2 ^ 33 < prime g ∧ prime g < 2 ^ 50 := by unfold prime; split <;> norm_num
theorem prime_coprime {a b : ℕ} (ha : a < 4) (hb : b < 4) (h : a ≠ b) : (prime a).Coprime (prime b) := by
  interval_cases a <;> interval_cases b <;> first | exact absurd rfl h | norm_num [prime]
theorem prime_unit {a b : ℕ} (ha : a < 4) (hb : b < 4) (h : a ≠ b) :
    (prime a : ZMod (prime b)) ^ (prime b - 2) * prime a = 1 := by
  interval_cases a <;> interval_cases b
  · exact absurd rfl h
  · exact (by simp only [Nat.cast_ofNat]; reduce_mod_char :
      ((1125899906842033 : ℕ) : ZMod 17179869041) ^ 17179869039 * (1125899906842033 : ℕ) = 1)
  · exact (by simp only [Nat.cast_ofNat]; reduce_mod_char :
      ((1125899906842033 : ℕ) : ZMod 17179868977) ^ 17179868975 * (1125899906842033 : ℕ) = 1)
  · exact (by simp only [Nat.cast_ofNat]; reduce_mod_char :
      ((1125899906842033 : ℕ) : ZMod 70368744176561) ^ 70368744176559 * (1125899906842033 : ℕ) = 1)
  · exact (by simp only [Nat.cast_ofNat]; reduce_mod_char :
      ((17179869041 : ℕ) : ZMod 1125899906842033) ^ 1125899906842031 * (17179869041 : ℕ) = 1)
  · exact absurd rfl h
  · exact (by simp only [Nat.cast_ofNat]; reduce_mod_char :
      ((17179869041 : ℕ) : ZMod 17179868977) ^ 17179868975 * (17179869041 : ℕ) = 1)
  · exact (by simp only [Nat.cast_ofNat]; reduce_mod_char :
      ((17179869041 : ℕ) : ZMod 70368744176561) ^ 70368744176559 * (17179869041 : ℕ) = 1)
  · exact (by simp only [Nat.cast_ofNat]; reduce_mod_char :
      ((17179868977 : ℕ) : ZMod 1125899906842033) ^ 1125899906842031 * (17179868977 : ℕ) = 1)
  · exact (by simp only [Nat.cast_ofNat]; reduce_mod_char :
      ((17179868977 : ℕ) : ZMod 17179869041) ^ 17179869039 * (17179868977 : ℕ) = 1)
  · exact absurd rfl h
  · exact (by simp only [Nat.cast_ofNat]; reduce_mod_char :
      ((17179868977 : ℕ) : ZMod 70368744176561) ^ 70368744176559 * (17179868977 : ℕ) = 1)
  · exact (by simp only [Nat.cast_ofNat]; reduce_mod_char :
      ((70368744176561 : ℕ) : ZMod 1125899906842033) ^ 1125899906842031 * (70368744176561 : ℕ) = 1)
  · exact (by simp only [Nat.cast_ofNat]; reduce_mod_char :
      ((70368744176561 : ℕ) : ZMod 17179869041) ^ 17179869039 * (70368744176561 : ℕ) = 1)
  · exact (by simp only [Nat.cast_ofNat]; reduce_mod_char :
      ((70368744176561 : ℕ) : ZMod 17179868977) ^ 17179868975 * (70368744176561 : ℕ) = 1)
  · exact absurd rfl h
theorem two_unit {b : ℕ} (hb : b < 4) : IsUnit ((2 : ZMod (prime b)) ^ 64) := by
  refine IsUnit.pow _ ((ZMod.isUnit_iff_coprime 2 _).2 ?_)
  interval_cases b <;> norm_num [prime]
/-- Prime number g, as the code holds it. -/
theorem prime_at {β : Type} {k : Prime → Result β} {post : β → Prop} {g : Usize} (hg : g.val < 4)
    (h : ∀ p, PrimeIs p (prime g.val) → k p ⦃ post ⦄) : (do let a ← PRIMES; let p ← a.index_usize g; k p) ⦃ post ⦄ :=
  spec_bind primes_spec fun a ha => spec_bind (At.arr a hg) fun _ e => h _ (e ▸ ha _ hg)
/-- The product of g primes from number f on. -/
def upTo (f g : ℕ) : ℕ := ∏ j ∈ range g, prime (f + j)
theorem upTo_succ (f g) : upTo f (g + 1) = upTo f g * prime (f + g) := prod_range_succ _ _
theorem upTo_pos (f g) : 0 < upTo f g := prod_pos fun _ _ => by have := @prime_range (f + ‹_›); omega
theorem upTo_le {f g : ℕ} (h : f + g ≤ 4) : upTo f g < 2 ^ 170 := by
  have : f ≤ 4 := by omega
  have : g ≤ 4 := by omega
  interval_cases f <;> interval_cases g <;> first | omega | norm_num [upTo, prod_range_succ, prime]
theorem wrap_nat {n : ℕ} (h : n < 2 ^ 170) : wrap n = n :=
  wrap_eq (by rw [Nat.abs_cast]; exact_mod_cast h.trans (by norm_num))
theorem mul_mod {β : Type} {k : U64 → Result β} {post : β → Prop} {a b p : U64} (hp : 0 < p.val)
    (h : ∀ r : U64, r.val = a.val * b.val % p.val → k r ⦃ post ⦄) :
    (do let i ← UScalar.cast .U128 a * UScalar.cast .U128 b; let j ← i % UScalar.cast .U128 p; k (UScalar.cast .U64 j)) ⦃ post ⦄ := by
  have c : ∀ x : U64, (UScalar.cast .U128 x).val = x.val := fun x => by simp
  have : a.val * b.val ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by scalar_tac) (by scalar_tac)
  refine spec_bind (U128.mul_spec (by rw [c, c]; scalar_tac)) fun i hi => ?_
  refine spec_bind (U128.rem_spec _ (by rw [c]; omega)) fun j hj => h _ ?_
  rw [c, hi, c, c] at hj
  rw [UScalar.cast_val_eq, hj]
  exact Nat.mod_eq_of_lt ((Nat.mod_lt _ hp).trans (by scalar_tac))

/-! ## Garner's table -/
/-- The word r is 2^64 times the product of i primes over that of g primes, modulo prime f + g. -/
def Ratio (f g i : ℕ) (r : U64) : Prop :=
  r.val < prime (f + g) ∧ (r.val : ZMod (prime (f + g))) * upTo f g = 2 ^ 64 * upTo f i
theorem divide_loop {f g : Usize} {p r : U64} (h : f.val + g.val < 4) (hp : p.val = prime (f.val + g.val))
    (hr : r.val = 2 ^ 64 % p.val) : garner_loop0_loop0 f g p r 0#usize ⦃ s => Ratio f.val g.val 0 s ⦄ := by
  have big := usize_big; have rg := @prime_range (f.val + g.val)
  unfold garner_loop0_loop0
  refine loop.spec_decr_nat (fun (y : U64 × Usize) => g.val - y.2.val) (fun y => y.2.val ≤ g.val ∧ y.1.val < p.val ∧
    (y.1.val : ZMod (prime (f.val + g.val))) * upTo f.val y.2.val = 2 ^ 64) _ _ _ ?_
    ⟨by simp, hr ▸ Nat.mod_lt _ (by omega), by simp [upTo, hr, hp]; norm_num⟩
  rintro ⟨s, i⟩ ⟨h1, h2, h3⟩
  dsimp only at h1 h2 h3
  simp only [garner_loop0_loop0.body, Std.lift, bind_tc_ok]
  split
  · have lt : i.val < g.val := by scalar_tac
    refine spec_bind primes_spec fun a ha => spec_bind (Usize.add_spec (by omega)) fun j hj => ?_
    refine spec_bind (At.arr a (by simp; omega)) fun q hq => ?_
    have hq := (hq ▸ ha j.val (by omega)).value
    refine spec_bind (U64.sub_spec (by simp; omega)) fun e he => ?_
    refine spec_bind (power_spec _ e p (by omega)) fun w hw =>
      mul_mod (k := fun c => do let i9 ← i + 1#usize; ok (ControlFlow.cont (c, i9))) (p := p) (by omega) fun t ht => ?_
    refine spec_bind (Usize.add_spec (by simp; omega)) fun i' hi => spec.ret ?_
    have hi : i'.val = i.val + 1 := by simpa using hi
    refine ⟨⟨by dsimp only; omega, ht ▸ Nat.mod_lt _ (by omega), ?_⟩, by dsimp only; omega⟩
    dsimp only
    have he : e.val = prime (f.val + g.val) - 2 := by rw [he.1, hp]; rfl
    rw [hi, upTo_succ, ht, hw, hp, hq, hj, he, ← h3]
    push_cast [ZMod.natCast_mod]
    linear_combination (s.val * upTo f.val i.val : ZMod (prime (f.val + g.val))) * prime_unit (a := f.val + i.val) (b := f.val + g.val) (by omega) h (by omega)
  · have : i.val = g.val := by scalar_tac
    rw [this] at h3
    exact spec.ret ⟨hp ▸ h2, h3.trans (by simp [upTo])⟩
theorem ratios_loop {f g : Usize} {p r : U64} (h : f.val + g.val < 4) (hp : p.val = prime (f.val + g.val))
    (hr : Ratio f.val g.val 0 r) (t : Array (Array U64 4#usize) 4#usize) :
    garner_loop0_loop1 f t g p r 0#usize ⦃ t' => (∀ j ≠ g.val, t'.val[j]! = t.val[j]!) ∧
      ∀ i < max g.val 1, Ratio f.val g.val i (t'.val[g.val]!).val[i]! ⦄ := by
  have big := usize_big; have rg := @prime_range (f.val + g.val)
  unfold garner_loop0_loop1
  refine loop.spec_decr_nat (fun (y : _ × U64 × Usize) => max g.val 1 - y.2.2.val) (fun y => y.2.2.val ≤ max g.val 1 ∧
    Ratio f.val g.val y.2.2.val y.2.1 ∧ (∀ j ≠ g.val, y.1.val[j]! = t.val[j]!) ∧
      ∀ i < y.2.2.val, Ratio f.val g.val i (y.1.val[g.val]!).val[i]!) _ _ _ ?_ ⟨by simp, hr, fun _ _ => rfl, by simp⟩
  rintro ⟨u, s, i⟩ ⟨h1, h2, h3, h4⟩
  dsimp only at h1 h2 h3 h4
  have turn : i.val < max g.val 1 → (do
      let (a, back) ← u.index_mut_usize g
      let a1 ← a.update i s
      let a2 ← PRIMES
      let i2 ← f + i
      let p1 ← a2.index_usize i2
      let i4 ← UScalar.cast .U128 s * UScalar.cast .U128 p1.value
      let i6 ← i4 % UScalar.cast .U128 p
      let i7 ← i + 1#usize
      ok (ControlFlow.cont (β := Array (Array U64 4#usize) 4#usize) (back a1, UScalar.cast .U64 i6, i7))) ⦃ r => ∃ y, r = .cont y ∧
        (y.2.2.val ≤ max g.val 1 ∧ Ratio f.val g.val y.2.2.val y.2.1 ∧ (∀ j ≠ g.val, y.1.val[j]! = t.val[j]!) ∧
          ∀ i < y.2.2.val, Ratio f.val g.val i (y.1.val[g.val]!).val[i]!) ∧ max g.val 1 - y.2.2.val < max g.val 1 - i.val ⦄ := fun lt => by
    refine spec_bind (At.arr_cell u (by simp; omega)) ?_
    rintro ⟨a, back⟩ ⟨e1, e2⟩
    refine spec_bind (At.arr_set a (by simp; omega) s) fun a1 e3 => ?_
    refine spec_bind primes_spec fun ps hps => spec_bind (Usize.add_spec (by omega)) fun j hj => ?_
    refine spec_bind (At.arr ps (by simp; omega)) fun q hq => ?_
    have hq := (hq ▸ hps j.val (by omega)).value
    refine mul_mod (k := fun c => do let i7 ← i + 1#usize; ok (ControlFlow.cont (back a1, c, i7))) (by omega) fun c hc => ?_
    refine spec_bind (Usize.add_spec (by simp; omega)) fun i' hi => spec.ret ⟨_, rfl, ?_⟩
    have hi : i'.val = i.val + 1 := by simpa using hi
    dsimp only at e1 e2 ⊢
    refine ⟨⟨by omega, ⟨hp ▸ hc ▸ Nat.mod_lt _ (by omega), ?_⟩, fun j hj => ?_, fun k hk => ?_⟩, by omega⟩
    · rw [hi, upTo_succ, hc, hp, hq, hj]
      push_cast [ZMod.natCast_mod]
      linear_combination (prime (f.val + i.val) : ZMod (prime (f.val + g.val))) * h2.2
    · rw [e2, At.get_set, if_neg (by omega), h3 j hj]
    · rw [e2, At.get_set, if_pos ⟨rfl, by simp; omega⟩, e3, At.get_set]
      split
      · rename_i c; rw [← c.1]; exact h2
      · rename_i c; rw [e1]; exact h4 k (by have : i.val < a.val.length := (by simp; omega); omega)
  simp only [garner_loop0_loop1.body, Std.lift, bind_tc_ok]
  split
  · exact spec_mono (turn (by scalar_tac)) (by rintro _ ⟨y, rfl, h⟩; exact h)
  split
  · exact spec_mono (turn (by scalar_tac)) (by rintro _ ⟨y, rfl, h⟩; exact h)
  · have : i.val = max g.val 1 := by scalar_tac
    exact spec.ret ⟨h3, this ▸ h4⟩
deriving instance Inhabited for Garner
structure GarnerIs (t : Garner) (f c : ℕ) : Prop where
  before : ∀ g < c, big t.before.val[g]! = upTo f g
  ratios : ∀ g < c, ∀ i < max g 1, Ratio f g i (t.ratios.val[g]!).val[i]!
  value : big t.value = upTo f c
theorem garner_spec : garner m ⦃ t => GarnerIs t (first m) (count m) ⦄ := by
  have big' := usize_big; have le := end_le m
  unfold garner
  refine spec_bind (first_spec m) fun f hf => spec_bind (count_spec m) fun c hc => ?_
  rw [← hf, ← hc] at le ⊢
  refine spec_bind (Pₘ := fun y => GarnerIs ⟨y.1, y.2.1, y.2.2⟩ f.val c.val) ?_ fun ⟨_, _, _⟩ h => spec.ret h
  unfold garner_loop0
  refine loop.spec_decr_nat (fun (y : _ × _ × _ × Usize) => c.val - y.2.2.2.val) (fun y => y.2.2.2.val ≤ c.val ∧
    GarnerIs ⟨y.1, y.2.1, y.2.2.1⟩ f.val y.2.2.2.val) _ _ _ ?_ ⟨by simp, by simp, by simp, by simpa [upTo] using big_one⟩
  rintro ⟨b, t, v, g⟩ ⟨h1, h2, h3, h4⟩
  dsimp only at h1 h2 h3 h4
  simp only [garner_loop0.body]
  split
  · have lt : g.val < c.val := by scalar_tac
    refine spec_bind primes_spec fun a ha => spec_bind (Usize.add_spec (by omega)) fun j hj => ?_
    refine spec_bind (At.arr a (by simp; omega)) fun q hq => ?_
    have hq := (hq ▸ ha j.val (by omega)).value
    rw [hj] at hq
    have rg := @prime_range (f.val + g.val)
    refine spec_bind (At.arr_set b (by simp; omega) v) fun b' hb => ?_
    refine spec_bind (mul_u64_spec v q.value) fun v' hv => ?_
    refine spec_bind (power_spec _ _ q.value (by omega)) fun r hr => ?_
    refine spec_bind (divide_loop (by omega) hq hr) fun r' hr' => ?_
    refine spec_bind (ratios_loop (by omega) hq hr' t) fun t' ht => ?_
    refine spec_bind (Usize.add_spec (by simp; omega)) fun g' hg => spec.ret ?_
    have hg : g'.val = g.val + 1 := by simpa using hg
    refine ⟨⟨by dsimp only; omega, fun k hk => ?_, fun k hk => ?_, ?_⟩, by dsimp only; omega⟩ <;> dsimp only at *
    · rw [hb, At.get_set]
      split
      · rename_i e; rw [← e.1]; exact h4
      · rename_i e; exact h2 k (by have : g.val < b.val.length := (by simp; omega); omega)
    · by_cases e : k = g.val
      · exact e ▸ ht.2
      · rw [ht.1 k e]; exact h3 k (by omega)
    · have := upTo_le (f := f.val) (g := g.val + 1) (by omega)
      rw [hv, h4, hq, hg, ← Nat.cast_mul, ← upTo_succ]
      exact wrap_nat this
  · have : g.val = c.val := by scalar_tac
    exact spec.ret (this ▸ ⟨h2, h3, h4⟩)
theorem garner_at {β : Type} {k : Garner → Result β} {post : β → Prop}
    (h : ∀ t, GarnerIs t (first m) (count m) → k t ⦃ post ⦄) :
    (do let a ← GARNER; let t ← a.index_usize (IScalar.hcast .Usize (read_discriminant m)); k t) ⦃ post ⦄ := by
  unfold GARNER
  simp only [LawfulMonad.bind_assoc, bind_tc_ok]
  refine spec_bind (garner_spec _) fun t0 h0 => spec_bind (garner_spec _) fun t1 h1 => spec_bind (garner_spec _) fun t2 h2 =>
    spec_bind (garner_spec _) fun t3 h3 => ?_
  have d : (IScalar.hcast .Usize (read_discriminant m)).val = match m with | .Q1 => 0 | .Q2 => 1 | .Q3 => 2 | .Rest => 3 := by
    cases m <;> simp [read_discriminant, ring.prime.Modulus.read_discriminant, IScalar.hcast_val_eq] <;>
      rcases System.Platform.numBits_eq with e | e <;> simp [e]
  refine spec_bind (At.arr _ (by rw [d]; cases m <;> simp)) fun t e => h t ?_
  rw [e, d]; cases m <;> assumption
theorem value_spec : Modulus.value m ⦃ r => big r = value m ⦄ := by
  unfold Modulus.value
  simp only [Std.lift, bind_tc_ok]
  exact garner_at m fun t h => spec.ret h.value
/-- Two integers with the same residues agree modulo the product. -/
theorem crt {x y : ℤ} (h : ∀ g < count m, x ≡ y [ZMOD prime (first m + g)]) : x ≡ y [ZMOD value m] := by
  have le := end_le m
  rw [Int.modEq_iff_dvd, value, Nat.cast_prod]
  refine prod_dvd_of_coprime (fun a ha b hb ne => ?_) fun g hg => (h g (mem_range.1 hg)).dvd
  have := mem_range.1 (mem_coe.1 ha); have := mem_range.1 (mem_coe.1 hb)
  exact Nat.isCoprime_iff_coprime.2 (prime_coprime (by omega) (by omega) (by omega))
theorem rest_loop {f : ℕ} {g : Usize} (hg : f + g.val < 4) {t : Array (Array U64 4#usize) 4#usize} {d : Array U64 4#usize}
    (ht : ∀ i < g.val, Ratio f g.val i (t.val[g.val]!).val[i]!) (hd : ∀ i < g.val, (d.val[i]!).val < 2 ^ 50) {r : I128}
    (hr : |r.val| ≤ 2 ^ 50 * prime (f + g.val)) :
    Modulus.value_of_loop0_loop0 ⟨0#usize, g⟩ t d g r ⦃ s => |s.val| ≤ 2 ^ 52 * prime (f + g.val) ∧
      (s.val : ZMod (prime (f + g.val))) * upTo f g.val =
        r.val * upTo f g.val - 2 ^ 64 * ∑ i ∈ range g.val, (upTo f i * (d.val[i]!).val : ℕ) ⦄ := by
  have rg := @prime_range (f + g.val)
  unfold Modulus.value_of_loop0_loop0
  refine index_loop _ (fun k (s : I128) => |s.val| ≤ (k + 1) * (2 ^ 50 * prime (f + g.val)) ∧
    (s.val : ZMod (prime (f + g.val))) * upTo f g.val =
      r.val * upTo f g.val - 2 ^ 64 * ∑ i ∈ range k, (upTo f i * (d.val[i]!).val : ℕ)) _ _ _ _ (by simp) ⟨by simpa using hr, by simp⟩ ?_ ?_
  · rintro i it it' s hi e ⟨h1, h2⟩
    simp only [Modulus.value_of_loop0_loop0.body, e, Std.lift, bind_tc_ok]
    refine spec_bind (At.arr d (by simp; omega)) fun w hw => spec_bind (At.arr t (by simp; omega)) fun row e1 => ?_
    refine spec_bind (At.arr row (by simp; omega)) fun q hq => spec_bind (product_spec _ q) fun y hy => spec.ret ⟨_, rfl, ?_⟩
    obtain ⟨q1, q2⟩ := ht i hi
    rw [← e1, ← hq] at q1 q2
    have w1 := hd i hi; rw [← hw] at w1
    rw [At.signed64 (by omega), signed_small (by omega)] at hy
    have y1 : 0 ≤ y.val ∧ y.val ≤ 2 ^ 50 * prime (f + g.val) := by
      rw [hy]; exact ⟨by positivity, by exact_mod_cast Nat.mul_le_mul w1.le q1.le⟩
    have k4 : (i.val + 1 : ℤ) * (2 ^ 50 * prime (f + g.val)) ≤ 4 * (2 ^ 50 * prime (f + g.val)) :=
      mul_le_mul_of_nonneg_right (by omega) (by positivity)
    rw [abs_le] at h1
    have ex : (core.num.I128.wrapping_sub s y).val = s.val - y.val := by
      rw [core.num.I128.wrapping_sub_val_eq]; exact Int.bmod_eq_of_le (by push_cast; omega) (by push_cast; omega)
    rw [ex]
    refine ⟨by rw [abs_le]; push_cast; constructor <;> linarith [h1.1, h1.2, y1.1, y1.2], ?_⟩
    rw [sum_range_succ, hy, ← hw]; push_cast at h2 ⊢
    linear_combination h2 - (w.val : ZMod (prime (f + g.val))) * q2
  · rintro it it' s e ⟨h1, h2⟩
    simp only [Modulus.value_of_loop0_loop0.body, e, bind_tc_ok]
    refine spec.ret ⟨s, rfl, h1.trans ?_, h2⟩
    have : (g.val + 1 : ℤ) * (2 ^ 50 * prime (f + g.val)) ≤ 4 * (2 ^ 50 * prime (f + g.val)) :=
      mul_le_mul_of_nonneg_right (by omega) (by positivity)
    linarith
theorem value_of_spec (a : Array U64 4#usize) (x : ℤ) (h : ∀ g < count m, ((a.val[g]!).val : ℤ) = x % prime (first m + g)) :
    Modulus.value_of m a ⦃ r => big r = x % value m ⦄ := by
  have big' := usize_big; have le := end_le m
  unfold Modulus.value_of
  simp only [Std.lift, bind_tc_ok]
  refine garner_at m fun t ht => spec_bind (count_spec m) fun c hc => ?_
  unfold Modulus.value_of_loop0
  refine index_loop _ (fun k (y : Array U64 4#usize × ring.int192.I192) => (∀ i < k, (y.1.val[i]!).val < 2 ^ 50) ∧ ∃ V : ℕ,
    big y.2 = V ∧ V = ∑ i ∈ range k, upTo (first m) i * (y.1.val[i]!).val ∧ V < upTo (first m) k ∧
      ∀ j < k, (V : ℤ) ≡ x [ZMOD prime (first m + j)]) _ _ _ _ (by simp)
    ⟨by simp, 0, big_zero, by simp, by simp [upTo], by simp⟩ ?_ ?_
  · rintro g it it' ⟨d, v⟩ hg e ⟨h1, V, h2, h3, h4, h5⟩
    dsimp only at h1 h2 h3
    have hg : g.val < count m := by omega
    have rg := @prime_range (first m + g.val)
    have pos : (0 : ℤ) < prime (first m + g.val) := by exact_mod_cast (by omega)
    simp only [Modulus.value_of_loop0.body, e, Std.lift, bind_tc_ok]
    refine spec_bind (At.arr a (by simp; omega)) fun w hw => spec_bind (At.arr _ (by simp; omega)) fun row e1 => ?_
    refine spec_bind (At.arr row (by simp)) fun q hq => spec_bind (product_spec _ q) fun r hr => ?_
    obtain ⟨q1, q2⟩ := ht.ratios g hg 0 (by omega)
    rw [← e1, show row.val[0]! = q from hq.symm] at q1 q2
    have w0 := h g hg; rw [← hw] at w0
    have w1 : w.val < prime (first m + g.val) := by exact_mod_cast w0 ▸ Int.emod_lt_of_pos x pos
    rw [At.signed64 (by omega), signed_small (by omega)] at hr
    refine spec_bind (rest_loop (f := first m) (by omega) (fun i hi => ht.ratios g hg i (by omega)) h1 ?_) fun s hs => ?_
    · rw [hr, ← Nat.cast_mul, Nat.abs_cast]; exact_mod_cast Nat.mul_le_mul (show w.val ≤ 2 ^ 50 by omega) q1.le
    refine spec_bind primes_spec fun ps hps => spec_bind (first_spec m) fun f hf => ?_
    refine spec_bind (Usize.add_spec (by omega)) fun j hj => spec_bind (At.arr ps (by simp; omega)) fun p hp => ?_
    have hp : PrimeIs p (prime (first m + g.val)) := by rw [hp, ← hf, ← hj]; exact hps _ (by omega)
    have room : |s.val| < 2 ^ 63 * (prime (first m + g.val) : ℤ) := by have := hs.1; omega
    refine spec_bind (shrink_spec hp s room) fun D hD => ?_
    refine spec_bind (At.arr_set d (by simp; omega) D) fun d' hd' => spec_bind (At.arr _ (by simp; omega)) fun b hb => ?_
    refine spec_bind (At.arr d' (by simp; omega)) fun D' e2 => ?_
    have new : d'.val[g.val]! = D := by rw [hd', At.get_set, if_pos ⟨rfl, by simp; omega⟩]
    have old : ∀ i < g.val, d'.val[i]! = d.val[i]! := fun i hi => by rw [hd', At.get_set, if_neg (by omega)]
    rw [new] at e2; subst e2
    have top := upTo_le (f := first m) (g := g.val + 1) (by omega)
    have step : V + upTo (first m) g.val * D'.val < upTo (first m) (g.val + 1) := by
      rw [upTo_succ]
      calc _ < upTo (first m) g.val * (D'.val + 1) := by rw [Nat.mul_succ]; omega
        _ ≤ _ := Nat.mul_le_mul_left _ hD.1
    refine spec_bind (mul_u64_spec b D') fun y hy => spec_bind (big_add v y) fun v' hv => spec.ret ⟨_, rfl, fun i hi => ?_,
      V + upTo (first m) g.val * D'.val, ?_, ?_, step, fun j hj => ?_⟩
    · by_cases c : i = g.val
      · rw [c]; dsimp only; rw [new]; omega
      · dsimp only; rw [old i (by omega)]; exact h1 i (by omega)
    · rw [hb, ht.before g hg, ← Nat.cast_mul, wrap_nat (by omega)] at hy
      dsimp only
      rw [hv, h2, hy, ← Nat.cast_add]
      exact wrap_nat (step.trans top)
    · dsimp only
      rw [sum_range_succ, new, h3]
      exact congrArg (· + _) (sum_congr rfl fun i hi => by rw [old i (mem_range.1 hi)])
    · by_cases c : j = g.val
      · subst c
        rw [← ZMod.intCast_eq_intCast_iff]
        have k1 := (ZMod.intCast_eq_intCast_iff _ _ _).2 hD.2
        have k2 := hs.2
        have k3 : (w.val : ZMod (prime (first m + g.val))) = x := by
          rw [← Int.cast_natCast, w0, ZMod.intCast_mod]
        rw [← h3, hr] at k2
        refine (two_unit (b := first m + g.val) (by omega)).mul_left_cancel ?_
        rw [show upTo (first m) 0 = 1 from rfl] at q2
        push_cast at k1 k2 q2 ⊢
        rw [← k3]
        linear_combination (upTo (first m) g.val : ZMod (prime (first m + g.val))) * k1 + k2 +
          (w.val : ZMod (prime (first m + g.val))) * q2
      · refine Int.ModEq.trans ?_ (h5 j (by omega))
        push_cast
        refine (Int.modEq_iff_dvd.2 ?_).symm
        rw [add_sub_cancel_left]
        exact Dvd.dvd.mul_right (by exact_mod_cast dvd_prod_of_mem _ (mem_range.2 (by omega : j < g.val))) _
  · rintro it it' ⟨d, v⟩ e ⟨-, V, h2, -, h4, h5⟩
    simp only [Modulus.value_of_loop0.body, e, bind_tc_ok]
    refine spec.ret ⟨v, rfl, ?_⟩
    rw [hc] at h4 h5
    rw [← (crt m h5).eq, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast h4)]; exact h2
theorem modulus_centre (x : ring.int192.I192) (h : 0 ≤ big x ∧ big x < value m) :
    Modulus.centre m x ⦃ r => big r = Int.bmod (big x) (value m) ⦄ := by
  have top : (value m : ℤ) < 2 ^ 170 := by exact_mod_cast upTo_le (end_le m)
  have odd : (value m : ℤ) % 2 = 1 := by cases m <;> norm_num [value, count, first, prime, prod_range_succ]
  unfold Modulus.centre
  refine spec_bind (value_spec m) fun v hv => spec_bind (shr_spec v _ (by simp)) fun a ha => ?_
  refine spec_bind (big_sub a x) fun b hb => spec_bind (sign_spec b) fun s hs => spec_bind (select_spec _ _ hs) fun c hc => ?_
  have ha : big a = value m / 2 := by simpa [hv] using ha
  rw [ha, wrap_eq (by rw [abs_lt]; omega)] at hb
  refine spec_mono (big_sub x c) fun r hr => ?_
  rw [hr, Int.bmod_def (big x) (value m), Int.emod_eq_of_lt h.1 h.2]
  by_cases k : big b < 0
  · rw [hc.1 k, hv, if_neg (by omega)]; exact wrap_eq (by rw [abs_lt]; omega)
  · rw [hc.2 k, big_zero, if_pos (by omega), sub_zero]; exact wrap_eq (by rw [abs_lt]; omega)
theorem vectors_spec (n : Usize) : Modulus.vectors m n ⦃ v => v.val.length = count m ∧ ∀ g < count m,
    (v.val[g]!).count = n ∧ (v.val[g]!).bits.val = Nat.size (prime (first m + g)) ∧
      (v.val[g]!).modulus.val = prime (first m + g) ⦄ := by
  have big' := usize_big; have le := end_le m
  unfold Modulus.vectors
  refine spec_bind (first_spec m) fun f hf => spec_bind (end_spec m) fun e he => ?_
  unfold Modulus.vectors_loop
  refine index_loop _ (fun k (v : alloc.vec.Vec moulin_core.pack.Vector) => first m ≤ k ∧ v.val.length = k - first m ∧
    ∀ g < k - first m, (v.val[g]!).count = n ∧ (v.val[g]!).bits.val = Nat.size (prime (first m + g)) ∧
      (v.val[g]!).modulus.val = prime (first m + g)) _ _ _ _ (by omega) ⟨hf.ge, by simp [hf], by simp [hf]⟩ ?_ ?_
  · rintro g it it' v hg e ⟨h0, h1, h2⟩
    simp only [Modulus.vectors_loop.body, e, bind_tc_ok]
    refine prime_at (by omega) fun p hp => prime_at (by omega) fun p' hp' => ?_
    refine spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun v' hv => spec.ret ⟨v', rfl, by omega, by simp [hv]; omega,
      fun j hj => ?_⟩
    rw [hv, getElem!_pos (v.val ++ _) j (by simp; omega)]
    by_cases c : j < v.val.length
    · rw [List.getElem_append_left c, ← getElem!_pos v.val j c]; exact h2 j (by omega)
    · rw [List.getElem_append_right (by omega), List.getElem_singleton, show first m + j = g.val by omega]
      exact ⟨rfl, hp.bits, hp'.value⟩
  · rintro it it' v e ⟨-, h⟩
    simp only [Modulus.vectors_loop.body, e, bind_tc_ok]
    exact spec.ret ⟨v, rfl, by rwa [he, Nat.add_sub_cancel_left] at h⟩
end Refine.MoulinUnaided.Ring
