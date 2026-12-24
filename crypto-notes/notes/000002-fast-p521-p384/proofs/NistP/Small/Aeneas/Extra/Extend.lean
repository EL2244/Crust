import NistP.Small.Aeneas.Extra.Api
import NistP.Small.Aeneas.Extra.Writes
import NistP.Small.Aeneas.Params.Hex
import NistP.Small.Aeneas.Numbers
/-! # Curve::extend -/
namespace NistP.Small.Aeneas
variable [Routines]
open _root_.Aeneas _root_.Aeneas.Std Result WP fastp
variable {C : Curve} {K : Kit C} {L : Usize}

omit [Routines] in
theorem minus_val (x y n : Nine) (hx : num x.val < num n.val) (hy : num y.val < num n.val) :
    curve.public.minus x y n ⦃ r => num r.val < num n.val ∧ (num r.val + num y.val = num x.val ∨ num r.val + num y.val = num x.val + num n.val) ⦄ := by
  have := num_nine n
  unfold curve.public.minus
  step as ⟨z, b, h1, h2⟩
  have := num_nine z
  split <;> rename_i c
  · step as ⟨r, hr⟩
    have : b.val = 1 := by split at h1; exacts [h1, absurd c (by simp [UScalar.eq_equiv, h1])]
    split at h1 <;> omega
  · have : b.val = 0 := by simpa [UScalar.eq_equiv] using c
    rw [spec_ok]
    split at h1 <;> omega

omit [Routines] in
open Param in
@[local step] theorem power_val (k : Usize) (h : k.val < 576) : curve.power k ⦃ r => num r.val = 2 ^ k.val ⦄ := by
  unfold curve.power
  step as ⟨i8, e8⟩; step as ⟨i7, e7⟩; step as ⟨i9, e9⟩; step as ⟨pw, ep⟩
  have all : ∀ e < 576, value ((List.replicate 9 0).set (e / 64) (1 <<< (e % 64) % 2 ^ 64)) = 2 ^ e := by decide +kernel
  rw [num_eq, ← all _ h, ep]
  simp [nl, List.map_set, e9, e8, e7, U64.size, U64.numBits]

omit [Routines] in
theorem EXTRA_val : curve.public.EXTRA ⦃ r => r.val = 34 ⦄ := by
  unfold curve.public.EXTRA curve.public.SHARES curve.public.LIFT curve.public.TABLES; simp only [bind_assoc]; step*

theorem extend_spec (ok : K.D.Ok C K.R) (bits : K.f.bits.val = K.D.form.bits) (off : (K.D.comb 2).offset < 17) (x : WritesExtra K) (hC : C = P384 ∨ C = P521) {c : curve.Curve L} (m : Made K c) : Extends K c := fun words w => by
  have k := ok.of false
  have hb : c.c.field.bits.val = C.bits := by rw [m.params.field, bits]; exact k.bits
  have hn : num ((c.c.constants.val.drop 40).take 9) = C.n := by
    rw [← k.n, Param.num_eq]; simp only [Dump.consts, Dump.constant, slot, ← m.params.constants, nl, List.map_take, List.map_drop]; rfl
  have hL := m.size
  have facts : 2 ^ 300 < C.n ∧ C.n < 2 ^ 575 ∧ C.n % 2 = 1 ∧ (C.bits = 384 ∧ C.bytes = 48 ∨ C.bits = 521 ∧ C.bytes = 66) := by rcases hC with rfl | rfl <;> decide +kernel
  obtain ⟨n0, n1, odd, sz⟩ := facts
  unfold curve.public.Curve.extend curve.public.EXTRA_WORDS curve.check
  by_cases few : 8200 ≤ words.length; swap
  · simp [few, core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]; simpa using few
  simp only []
  rw [if_pos (by simpa using few)]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, comb.Program.open]
  refine spec_bind (x _ c.c.shapes words m.params.field rfl rfl rfl m.params.shapes few) ?_
  rintro ⟨start, p1, s1⟩ ⟨l1, room, pr⟩
  simp only at l1 room pr
  have lc := c.c.constants.property
  unfold machine.SLOT machine.N curve.public.WEIGHT_BANDS
  step as ⟨s, hs⟩; step as ⟨i1, h1⟩; step as ⟨n, en⟩
  have en : num n.val = C.n := by rw [en, hs, ← hn, show i1.val = 40 by omega]; simp
  refine spec_bind (Pₘ := fun b => 2 * b.val = if C.bits = 521 then 176 else 192) (by
    unfold curve.public.band; rw [← hb]; split <;> rename_i q <;> simp [UScalar.eq_equiv] at q <;> simp [q]) fun b eb => ?_
  have b2 : 2 * b.val ≤ 192 := by rw [eb]; split <;> omega
  step as ⟨i3, h3⟩; step as ⟨a, ea⟩; step as ⟨a1, c1, e1, e1'⟩; step as ⟨a2, e2⟩; step as ⟨a3, e3⟩
  step as ⟨i4, h4⟩
  have : 6 ≤ i4.val ∧ i4.val ≤ 9 ∧ L.val ≤ 66 := by simp at h4; omega
  have : 1 < num n.val ∧ num n.val < 2 ^ 575 := by omega
  step as ⟨i5, h5⟩; step as ⟨i6, h6⟩; step as ⟨a4, e4⟩; step as ⟨a5, e5⟩; step as ⟨a6, e6⟩; step as ⟨i7, h7⟩; step as ⟨a7, e7⟩
  have pw : 2 ^ i3.val ≤ 2 ^ 192 := Nat.pow_le_pow_right two_pos (by omega)
  have v6 : 2 * num a6.val = C.n + 1 := by simp only [e6, e5, en, e2, show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl]; omega
  refine spec_bind (minus_val a6 a7 n (by omega) (by rw [e7]; exact Nat.mod_lt _ (by omega))) fun z ⟨z1, z2⟩ => ?_
  obtain ⟨sa, sb, sc, sd, es, -, -, so, -⟩ := m.params.shapes
  step as ⟨t, ht⟩
  refine spec_bind (Pₘ := fun i => i.val = 2) (by unfold comb.ONCE; step*) fun j2 e2' => ?_
  step as ⟨once, eo⟩
  obtain rfl : once = sc := by simp [eo, es, e2']
  have o2 := so.offset
  step as ⟨i11, h11⟩; step as ⟨a10, e10⟩
  have e10 : num a10.val = K.D.consts.offset 2 := by
    rw [e10, ht, Param.num_eq]; simp only [Dump.consts, Dump.constant, slot, ← m.params.constants, nl, List.map_take, List.map_drop, h11, o2, Array.val_to_slice]; rfl
  refine spec_bind EXTRA_val fun i8 h8 => ?_
  step as ⟨i9, h9⟩
  have e9 : start.val[34]! = i9 := by simp [h9, h8]
  rw [e9] at room pr
  step as ⟨q, hq, _⟩
  refine ⟨few, m, m.params.field, m.params.b, fun j hj => by simpa [hq] using pr j hj, ?_, ⟨en ▸ z1, ?_⟩, e10⟩
  · have : c1.val = 0 := by rw [e1, if_neg (by omega)]
    simp only [Array.make_val, List.map_cons, List.map_nil, e3, e4, e2, en, ← eb, ← hL, show (0#usize).val = 0 from rfl, h6, h5, h4]
    rw [show 2 * b.val = i3.val by omega, Nat.mod_eq_of_lt (by omega)]
    congr 1; omega
  · have c7 : (num a7.val : C.S) = 2 ^ (8 * C.bytes) := by rw [e7, en, ZMod.natCast_mod, h7, hL]; simp
    have c6 : 2 * (num a6.val : C.S) = 1 := by have := congrArg (Nat.cast : ℕ → C.S) v6; simpa using this
    have cz : (num z.val : C.S) + num a7.val = num a6.val := by
      rcases z2 with e | e <;> have := congrArg (Nat.cast : ℕ → C.S) e <;> simpa [en] using this
    linear_combination 2 * cz + c6 - 2 * c7

end NistP.Small.Aeneas
