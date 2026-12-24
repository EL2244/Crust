import NistP.Cores.P384Adx.Recode
import NistP.Cores.P384Adx.Follow
/-!
# One half of an element: add `p` if it is odd, then shift
-/
set_option exponentiation.threshold 800
namespace NistP.Cores.P384Adx
open Isa NistP.Word Isa.Word NistP.Arith NistP.Shell

def halfFn : Fn := ⟨6, [
   .cat [⟨.n 0, 0, 1⟩], .op .sub (.c 0) (.n 6) (.c 0),
   .cat [⟨.n 7, 0, 32⟩], .op .xor (.n 8) (.c (-1)) (.c 0),
   .op .and (.n 7) (.n 9) (.c 0), .op .add (.n 7) (.n 7) (.c 0),
   .op .adc (.n 0) (.n 8) (.c 0), .op (.carry 64) (.n 0) (.n 8) (.c 0),
   .op .adc (.n 1) (.n 10) (.n 13), .op (.carry 64) (.n 1) (.n 10) (.n 13),
   .op .adc (.n 2) (.n 11) (.n 15), .op (.carry 64) (.n 2) (.n 11) (.n 15),
   .op .adc (.n 3) (.n 7) (.n 17), .op (.carry 64) (.n 3) (.n 7) (.n 17),
   .op .adc (.n 4) (.n 7) (.n 19), .op (.carry 64) (.n 4) (.n 7) (.n 19),
   .op .adc (.n 5) (.n 7) (.n 21), .op (.carry 64) (.n 5) (.n 7) (.n 21),
   .op .sbb (.c 0) (.c 0) (.n 23), .cat [⟨.n 12, 1, 63⟩, ⟨.n 14, 0, 1⟩],
   .cat [⟨.n 14, 1, 63⟩, ⟨.n 16, 0, 1⟩], .cat [⟨.n 16, 1, 63⟩, ⟨.n 18, 0, 1⟩],
   .cat [⟨.n 18, 1, 63⟩, ⟨.n 20, 0, 1⟩], .cat [⟨.n 20, 1, 63⟩, ⟨.n 22, 0, 1⟩],
   .cat [⟨.n 22, 1, 63⟩, ⟨.n 24, 0, 1⟩]],
  [.n 25, .n 26, .n 27, .n 28, .n 29, .n 30]⟩

theorem masked_p {a b m m0 x m1 m2 : W} (lo : b.toNat = a.toNat % 2) (hm : m = Op.eval .sub 0 b 0)
    (h0 : m0.toNat = m.toNat % 4294967296) (hx : x = Op.eval .xor m0 (-1) 0) (h1 : m1 = Op.eval .and m x 0)
    (h2 : m2 = Op.eval .add m m 0) : wv [m0, m1, m2, m, m, m] = pp * (a.toNat % 2) := by
  rcases Nat.mod_two_eq_zero_or_one a.toNat with h | h <;> rw [h] at lo ⊢
  · obtain rfl : b = 0 := BitVec.eq_of_toNat_eq lo
    subst hm
    obtain rfl : m0 = 0 := BitVec.eq_of_toNat_eq h0
    subst hx h1 h2; decide +kernel
  · obtain rfl : b = 1 := BitVec.eq_of_toNat_eq lo
    subst hm
    obtain rfl : m0 = 4294967295 := BitVec.eq_of_toNat_eq h0
    subst hx h1 h2; decide +kernel

theorem low_half {σ : Nat → W} {r : W} {i : Nat} (h : r = catEval σ [⟨.n i, 0, 32⟩]) : r.toNat = (σ i).toNat % 4294967296 := by
  have := n_cat h
  simp only [catNat, Atom.eval, Nat.shiftRight_zero, Nat.reducePow, Nat.mul_zero, Nat.add_zero] at this; omega

theorem sum_shift {a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 s0 s1 s2 s3 s4 s5 k0 k1 k2 k3 k4 k5 : W} {c0 c1 c2 c3 c4 c5 t : Nat}
    (e0 : s0.toNat + 18446744073709551616 * c0 = a0.toNat + b0.toNat + 0)
    (e1 : s1.toNat + 18446744073709551616 * c1 = a1.toNat + b1.toNat + c0)
    (e2 : s2.toNat + 18446744073709551616 * c2 = a2.toNat + b2.toNat + c1)
    (e3 : s3.toNat + 18446744073709551616 * c3 = a3.toNat + b3.toNat + c2)
    (e4 : s4.toNat + 18446744073709551616 * c4 = a4.toNat + b4.toNat + c3)
    (e5 : s5.toNat + 18446744073709551616 * c5 = a5.toNat + b5.toNat + c4)
    (ht : t % 2 = c5)
    (h0 : k0.toNat = s0.toNat / 2 + 9223372036854775808 * (s1.toNat % 2))
    (h1 : k1.toNat = s1.toNat / 2 + 9223372036854775808 * (s2.toNat % 2))
    (h2 : k2.toNat = s2.toNat / 2 + 9223372036854775808 * (s3.toNat % 2))
    (h3 : k3.toNat = s3.toNat / 2 + 9223372036854775808 * (s4.toNat % 2))
    (h4 : k4.toNat = s4.toNat / 2 + 9223372036854775808 * (s5.toNat % 2))
    (h5 : k5.toNat = s5.toNat / 2 + 9223372036854775808 * (t % 2)) :
    wv [k0, k1, k2, k3, k4, k5] = (wv [a0, a1, a2, a3, a4, a5] + wv [b0, b1, b2, b3, b4, b5]) / 2 := by
  have e : wv [a0, a1, a2, a3, a4, a5] + wv [b0, b1, b2, b3, b4, b5] = wv [s0, s1, s2, s3, s4, s5] + 2 ^ 384 * c5 := by
    simp only [val, Nat.reducePow, Nat.mul_zero, Nat.add_zero]
    clear h0 h1 h2 h3 h4 h5 ht
    omega
  rw [e]
  simp only [val, h0, h1, h2, h3, h4, h5, ht, Nat.reducePow, Nat.mul_zero, Nat.add_zero]
  clear * -
  omega

theorem half_value (F : Calls) (x : List W) :
    wv (sub (halfFn.eval F x) 0 6) = (wv (sub x 0 6) + pp * (wv (sub x 0 6) % 2)) / 2 := by
  have hin := fun i h => halfFn.nodes_in F x i h
  have hs := halfFn.nodes_sat F x (by decide +kernel)
  unfold Fn.eval
  generalize halfFn.nodes F.fn x = σ at hin hs
  have e0 : sub x 0 6 = seg σ 0 6 := seg_congr fun k hk => (hin _ (show 0 + k < 6 by omega)).symm
  rw [e0]
  change Sat F σ 6 halfFn.body at hs
  unfold halfFn at hs
  have lo := sat_cat hs; replace hs := sat_next hs; have hm := sat_op hs; replace hs := sat_next hs; have m0 := sat_cat hs; replace hs := sat_next hs; have x0 := sat_op hs; replace hs := sat_next hs
  have m1 := sat_op hs; replace hs := sat_next hs; have m2 := sat_op hs; replace hs := sat_next hs; have a0 := sat_op hs; replace hs := sat_next hs; have c0 := sat_op hs; replace hs := sat_next hs
  have a1 := sat_op hs; replace hs := sat_next hs; have c1 := sat_op hs; replace hs := sat_next hs; have a2 := sat_op hs; replace hs := sat_next hs; have c2 := sat_op hs; replace hs := sat_next hs
  have a3 := sat_op hs; replace hs := sat_next hs; have c3 := sat_op hs; replace hs := sat_next hs; have a4 := sat_op hs; replace hs := sat_next hs; have c4 := sat_op hs; replace hs := sat_next hs
  have a5 := sat_op hs; replace hs := sat_next hs; have c5 := sat_op hs; replace hs := sat_next hs; have tp := sat_op hs; replace hs := sat_next hs; have k0 := sat_cat hs; replace hs := sat_next hs
  have k1 := sat_cat hs; replace hs := sat_next hs; have k2 := sat_cat hs; replace hs := sat_next hs; have k3 := sat_cat hs; replace hs := sat_next hs; have k4 := sat_cat hs; replace hs := sat_next hs
  have k5 := sat_cat hs; replace hs := sat_next hs
  clear hs hin e0
  simp only [atom_c, atom_n, Nat.reduceAdd] at *
  have b0 := n_adc_carry a0 c0 (by decide)
  have b1 := n_adc_carry a1 c1 b0.2
  have b2 := n_adc_carry a2 c2 b1.2
  have b3 := n_adc_carry a3 c3 b2.2
  have b4 := n_adc_carry a4 c4 b3.2
  have b5 := n_adc_carry a5 c5 b4.2
  have par : wv (seg σ 0 6) % 2 = (σ 0).toNat % 2 := by
    simp only [seg, val, Nat.reducePow]; clear * -; omega
  rewrite [par, ← masked_p (low_bit lo) hm (low_half m0) x0 m1 m2]
  exact sum_shift b0.1 b1.1 b2.1 b3.1 b4.1 b5.1 (by have := (sbb_pair tp rfl b5.2).1; have := b5.2; simp only [BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat] at *; omega) (half_nodes k0) (half_nodes k1) (half_nodes k2)
    (half_nodes k3) (half_nodes k4) (half_nodes k5)

def oneHalf : Int := (params384.p + 1) / 2

theorem two_half : 2 * (oneHalf : Fp) = 1 := by decide +kernel

def anyElement : Side := { words := [], sums := [], elems := [limbs 64 0 6] }

theorem half_ok {F : Calls} {id : Nat} {f : Fn} (e : Exact F id f) (s : sameFn .nil 0 f halfFn = true) :
    Routine.Ok F ⟨anyElement, anyElement, id, ⟨1, [], [.mul (.const oneHalf) (.var 0)]⟩⟩ := by
  intro x _
  refine ⟨⟨fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ h => (nomatch h)⟩, ?_⟩
  have v (y : List W) : anyElement.res params384.p y = [((wv (sub y 0 6) : Nat) : Fp)] := by
    change [(((limbs 64 0 6).val [] y : Int) : Fp)] = _
    rw [limbs_val y (by decide) fun _ _ => rfl, Int.cast_natCast]
  change anyElement.res _ (F.fn id x) = _
  rw [(e x).1, sameFn_sound (Inlines.nil F) s, v, v, half_value]
  generalize wv (sub x 0 6) = a
  change [_] = [(oneHalf : Fp) * (a : Fp)]
  have h : 2 * ((a + pp * (a % 2)) / 2) = a + pp * (a % 2) := by unfold pp; omega
  have h' := congrArg (Nat.cast : Nat → Fp) h
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, show ((pp : Nat) : Fp) = 0 from ZMod.natCast_self _, zero_mul, add_zero] at h'
  rw [← h', ← mul_assoc, mul_comm (oneHalf : Fp), show ((2 : Nat) : Fp) = 2 from rfl, two_half, one_mul]

end NistP.Cores.P384Adx
