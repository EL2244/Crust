import Refine.GraupelFhe.Proof.WeightsMath
import Refine.GraupelFhe.Proof.Roots
/-! # The powers of the root of order 385 -/
noncomputable section
namespace Refine.GraupelFhe
open Aeneas Aeneas.Std Aeneas.Std.WP Finset Graupel graupel_fhe Rust Result ControlFlow

@[step] theorem P4_spec : plaintext.P4 ⦃ r => r.val = 349707832321 ⦄ := by
  unfold plaintext.P4 plaintext.P
  step*

def pairOf (a : Array U64 2#usize) : ℕ × ℕ := (a.val[0]!.val, a.val[1]!.val)
/-- The two words are the residues of z. -/
def IsPair (a : Array U64 2#usize) (z : PairRing) : Prop := a.val[0]!.val = z.re.val ∧ a.val[1]!.val = z.im.val
theorem IsPair.eq {a : Array U64 2#usize} {z : PairRing} (h : IsPair a z) : toPair (pairOf a) = z := by
  ext <;> simp only [toPair, pairOf, h.1, h.2, ZMod.natCast_zmod_val]
theorem val_cast (a : ℕ) : (a : ZMod P4).val = a % 349707832321 := by rw [ZMod.val_natCast, P4_eq]

@[step] theorem times_spec (x y : Array U64 2#usize) (a b : PairRing) (hx : IsPair x a) (hy : IsPair y b) :
    weights.times x y ⦃ r => IsPair r (a * b) ⦄ := by
  unfold weights.times
  step*
  all_goals try omega
  rw [← hx.eq, ← hy.eq, ← toPair_mul]
  simp only [IsPair, toPair, pairMul, pairOf, val_cast, Nat.mod_mod]
  simp_all [Nat.add_mod]

theorem isPair_one : IsPair (Array.make 2#usize [1#u64, 0#u64]) 1 := ⟨by decide +kernel, by decide +kernel⟩

@[step] theorem power_spec (x : Array U64 2#usize) (e : U128) (a : PairRing) (hx : IsPair x a) :
    weights.power x e ⦃ r => IsPair r (a ^ e.val) ⦄ := by
  unfold weights.power weights.power_loop
  have he : e.val < 2 ^ 128 := by scalar_tac
  refine span_loop steps32 _ (fun i y => IsPair y (a ^ (e.val / 2 ^ (128 - i)))) _ _ _ _ ?_
    (fun i it it' y _ hi en hy => ?_) (fun it it' y en hy => ?_)
  · show IsPair _ (a ^ (e.val / 2 ^ 128))
    rw [Nat.div_eq_of_lt he, pow_zero]
    exact isPair_one
  · have hi' : i.val < 128 := by simpa using hi
    simp only [weights.power_loop.body, en, bind_tc_ok]
    step as ⟨y1, h1⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    have hd : e.val / 2 ^ (128 - i.val) = e.val / 2 ^ (127 - i.val) / 2 := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ]; congr 2; omega
    have h3 : i3.val = e.val / 2 ^ (127 - i.val) % 2 := by
      rw [e3, UScalar.val_and, e2, e1, Nat.shiftRight_eq_div_pow]; exact Nat.and_one_is_mod _
    rw [← pow_add, hd] at h1
    split
    · have : i3.val = 1 := by simp_all
      step as ⟨y2, h2⟩
      refine .inl ⟨y2, rfl, ?_⟩
      rw [← pow_succ] at h2
      rwa [show 128 - (i.val + 1) = 127 - i.val by omega, show e.val / 2 ^ (127 - i.val) =
        e.val / 2 ^ (127 - i.val) / 2 + e.val / 2 ^ (127 - i.val) / 2 + 1 by omega]
    · have : i3.val ≠ 1 := by scalar_tac
      refine (spec_ok _).2 (.inl ⟨y1, rfl, ?_⟩)
      rwa [show 128 - (i.val + 1) = 127 - i.val by omega, show e.val / 2 ^ (127 - i.val) =
        e.val / 2 ^ (127 - i.val) / 2 + e.val / 2 ^ (127 - i.val) / 2 by omega]
  · simp only [weights.power_loop.body, en, bind_tc_ok]
    exact ⟨y, rfl, by simpa using hy⟩

/-- The 385 powers of the root. -/
def IsRoots (l : List (Array U64 2#usize)) : Prop := Filled l 385 fun e a => IsPair a (pairRoot e)

@[step] theorem roots_spec : weights.roots ⦃ r => IsRoots r.val ⦄ := by
  unfold weights.roots plaintext.P
  step as ⟨i, hi⟩
  step as ⟨i1, h1⟩
  step as ⟨p3, h3⟩
  have e3 : p3.val = 769 ^ 3 := by rw [h3, UScalar.cast_val_eq, h1, hi]; norm_num
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  have h7 : IsPair (Array.make 2#usize [7#u64, 1#u64]) ⟨7, 1⟩ := ⟨by decide +kernel, by decide +kernel⟩
  step with power_spec _ i4 _ h7 as ⟨root, hr⟩
  rw [show i4.val = 3 * 769 ^ 6 * 512 by rw [h4, h3, h2, e3]; norm_num] at hr
  unfold weights.roots_loop
  refine index_loop _ (fun k s => Filled s.1.val k (fun e a => IsPair a (pairRoot e)) ∧ IsPair s.2 (pairRoot k)) _ _ _ _ (by simp)
    ⟨.nil _, by simpa [pairRoot] using isPair_one⟩ (fun k it it' ⟨out, x⟩ hk en ⟨ho, hx⟩ => ?_) (fun it it' ⟨out, x⟩ en ⟨ho, _⟩ => ?_)
  · have : out.val.length = k.val := ho.1
    have : k.val < 385 := by simpa using hk
    simp only [weights.roots_loop.body, en, bind_tc_ok]
    step as ⟨out1, h1⟩
    step as ⟨x1, hx1⟩
    exact ⟨(out1, x1), rfl, ho.push hx h1, by rw [pairRoot, pow_succ]; exact hx1⟩
  · simp only [weights.roots_loop.body, en, bind_tc_ok]
    exact ⟨out, rfl, ho⟩

/-- The exponent of the root for basis element r at the place q of coset 0. -/
def basisExponent (q r : ℕ) : ℕ :=
  (77 * (2 ^ (1 + 2 * (q / 10) + r / 60) % 5) + 55 * (3 ^ (r / 10 % 6) % 7) + 35 * (2 ^ (q % 10 + r % 10) % 11)) % 385

@[step] theorem basis_value_spec (roots : Slice (Array U64 2#usize)) (q r : Usize) (hr : IsRoots roots.val) (hq : q.val < 20)
    (hr' : r.val < 240) : weights.basis_value roots 0#usize q r ⦃ a => IsPair a (pairRoot (basisExponent q.val r.val)) ⦄ := by
  unfold weights.basis_value
  have hl := hr.1
  step as ⟨i, e⟩
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  have b5 : i5.val < 5 := e5 ▸ Nat.mod_lt _ (by simp)
  step as ⟨z5, f5⟩
  step as ⟨i6, e6⟩
  step as ⟨i7, e7⟩
  step as ⟨i8, e8⟩
  step as ⟨i9, e9⟩
  step as ⟨i10, e10⟩
  have b7 : i10.val < 7 := e10 ▸ Nat.mod_lt _ (by simp)
  step as ⟨z7, f7⟩
  step as ⟨i11, e11⟩
  step as ⟨i12, e12⟩
  step as ⟨i13, e13⟩
  step as ⟨i14, e14⟩
  have b11 : i14.val < 11 := e14 ▸ Nat.mod_lt _ (by simp)
  step as ⟨z11, f11⟩
  step as ⟨i15, e15⟩
  step as ⟨i16, e16⟩
  step as ⟨i17, e17⟩
  step as ⟨a, ha⟩
  have ex : i17.val = basisExponent q.val r.val := by
    simp only [basisExponent, e17, e16, e15, f5, f7, f11, e5, e10, e14, e13, e12, e11, e9, e8, e7, e6, e4, e3, e2, e1, e, generator]
    simp
  have := hr.2 i17.val (by omega)
  rw [← ex, ha]
  simpa [show i17.val < roots.val.length by omega] using this

@[step] theorem basis_sum_spec (roots : Slice (Array U64 2#usize)) (places : Slice Usize) (q c r : Usize) (hr : IsRoots roots.val)
    (hp : places.val = [q]) (hq : q.val < 20) (hc : c.val < 2) (hr' : r.val < 240) :
    weights.basis_sum roots 0#usize places c r ⦃ x => x.val =
      (if c.val = 0 then (pairRoot (basisExponent q.val r.val)).re else (pairRoot (basisExponent q.val r.val)).im).val ⦄ := by
  unfold weights.basis_sum weights.basis_sum_loop
  set v := (if c.val = 0 then (pairRoot (basisExponent q.val r.val)).re else (pairRoot (basisExponent q.val r.val)).im).val with hv
  have hb : v < 349707832321 := P4_eq ▸ ZMod.val_lt _
  refine index_loop _ (fun k s => s.val = if k = 0 then 0 else v) _ _ _ _ (by simp) (by simp)
    (fun k it it' s hk en hs => ?_) (fun it it' s en hs => ?_)
  · have k0 : k.val = 0 := by simpa [hp] using hk
    simp only [weights.basis_sum_loop.body, en, bind_tc_ok]
    step as ⟨i1, e1⟩
    obtain rfl : i1 = q := by simp [e1, hp, k0]
    step as ⟨a, ha⟩
    step as ⟨i2, e2⟩
    have : i2.val = v := by
      rw [hv, e2]
      split_ifs with h
      · simpa [h] using ha.1
      · simpa [show c.val = 1 by omega] using ha.2
    simp only [k0, if_true] at hs
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨s1, e5⟩
    exact ⟨s1, rfl, by rw [if_neg (by omega), e5, e4, e3, hs, this, Nat.zero_add, Nat.mod_eq_of_lt hb]⟩
  · simp only [weights.basis_sum_loop.body, en, bind_tc_ok]
    exact ⟨s, rfl, by simpa [hp] using hs⟩

end Refine.GraupelFhe
