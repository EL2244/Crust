import Refine.RimeOpen.Proof.RuleKern
/-! # rule.rs: the rule of the open form -/
noncomputable section
namespace Rime.Tie.OpenTie
variable [Form]
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime Rime.Encoding Rime.Open
open Common hiding fixed
namespace Rule
theorem sgn {ty : UScalarTy} (x : UScalar ty) (h : x.val < 2 ^ 127) : lift (UScalar.hcast .I128 x) ⦃ y => y.val = x.val ⦄ :=
  UScalar.hcast_inBounds_spec .I128 x (by simp only [IScalar.max_IScalarTy_I128_eq, I128.max_eq]; omega)
theorem wide (x : I64) : lift (IScalar.cast .I128 x) ⦃ y => y.val = x.val ⦄ := IScalar.cast_inBounds_spec .I128 x (by scalar_tac)
theorem isub (x y : I128) (h : |x.val - y.val| < 2 ^ 127) : x - y ⦃ z => z.val = x.val - y.val ⦄ := by
  have := abs_lt.1 h; exact I128.sub_spec (by scalar_tac) (by scalar_tac)
theorem iadd (x y : I128) (h : |x.val + y.val| < 2 ^ 127) : x + y ⦃ z => z.val = x.val + y.val ⦄ := by
  have := abs_lt.1 h; exact I128.add_spec (by scalar_tac) (by scalar_tac)
theorem imul (x y : I128) (h : |x.val * y.val| < 2 ^ 127) : x * y ⦃ z => z.val = x.val * y.val ⦄ := by
  have := abs_lt.1 h; exact I128.mul_spec (by scalar_tac) (by scalar_tac)
theorem ione : (1#i128 <<< 32#i32 : Result I128) ⦃ y => y.val = 2 ^ 32 ⦄ := by
  step as ⟨y, hy, _⟩
  rw [hy, I128.size, I128.numBits]; decide +kernel
theorem ishr (x : I128) : x >>> 28#i32 ⦃ z => z.val = x.val / 2 ^ 28 ⦄ := by
  refine spec_mono (IScalar.ShiftRight_IScalar_spec x 28#i32 (by decide) (by decide)) fun z h => ?_
  rw [h.1, Int.shiftRight_eq_div_pow]; rfl
theorem gap_eq {a b f least rise d gap : ℕ} (ba : a ≤ 2 ^ 96) (bb : b ≤ 2 ^ 96)
    (h1 : least = if (if b < f then 1 else 0) = 1 then b else f) (h2 : rise = ((b : ℤ) - f).toNat)
    (h3 : d = if least ≤ a then a - least else a + 2 ^ 128 - least) (h4 : gap = if (if a < f then 1 else 0) = 1 then rise else d) :
    (gap : ℤ) = (if (f : ℤ) ≤ a then (a : ℤ) - min (f : ℤ) b else max ((b : ℤ) - f) 0) ∧ gap ≤ 2 ^ 96 := by
  by_cases c1 : b < f <;> by_cases c2 : a < f <;> simp only [c1, c2, if_true, if_false, zero_ne_one] at h1 h4 <;>
    split_ifs at h3 ⊢ <;> omega
theorem last (c1 c2 c3 : Prop) [Decidable c1] [Decidable c2] [Decidable c3] :
    (if (if c1 then 1 else 0) = 1 then 3 ^^^ (if c2 then 1 else 0) <<< 1 % U64.size else 2 ^^^ (if c3 then 1 else 0) * 3) % 2 ^ 8 =
      verdictCode (if c1 then if c2 then .accept else .mark else if c3 then .accept else .excuse) := by
  rw [show U64.size = 2 ^ 64 by simp [U64.size, U64.numBits]]
  by_cases c1 <;> by_cases c2 <;> by_cases c3 <;> simp only [*, if_true, if_false, zero_ne_one] <;> decide
end Rule
open Rule in
theorem rule_spec {p : params.Place} {P : Place} (hp : IsPlace p P) (hP : Sane P) (z : U64) (hz : z.val = P.Z)
    (t : Array U128 80#usize) (ht : ExpsAre t P.Z) (e q g : I64) (u v : U64) (he : e.val.natAbs < 2 ^ 57)
    (hq : 0 ≤ q.val ∧ q.val ≤ 2 ^ 43) (hg : |g.val| ≤ 2 ^ 34) :
    rule.rule p z t e q g u v ⦃ r => r.val = verdictCode (floorOn P e.val q.val g.val u.val v.val) ⦄ := by
  obtain ⟨-, hV, -, hQ, p0, p1⟩ := hP
  have hZ : P.Z < 2 ^ 34 := by unfold Place.Z; omega
  have c1 := hp.ceiling
  have c2 := hp.forcing
  have lv := lt64 v
  unfold rule.rule rule.decide
  refine spec_bind (array_index _ _ (by decide)) fun e' e1 => spec_bind (array_index _ _ (by decide)) fun q' e2 =>
    spec_bind (array_index _ _ (by decide)) fun g' e3 => ?_
  obtain rfl : e = e' := e1.symm
  obtain rfl : q = q' := e2.symm
  obtain rfl : g = g' := e3.symm
  refine spec_bind (sgn _ (by omega)) fun i hi => spec_bind (wide q) fun i1 h1 => spec_bind (at_least_zero_spec i1) fun i2 h2 =>
    spec_bind (sgn i2 (by omega)) fun i3 h3 => spec_bind (isub i i3 (abs_lt.2 (by omega))) fun room hr => spec_bind (up _) fun level hl =>
    spec_bind (pow2 _ 32 rfl (by omega)) fun i4 h4 => spec_bind (mul level i4 (by rw [h4]; omega)) fun fl hf =>
    spec_bind (at_least_zero_spec room) fun i5 h5 => ?_
  replace hr : room.val = P.Qb - q.val := by omega
  replace hl : level.val = P.Phi := by omega
  replace hf : fl.val = 2 ^ 32 * P.Phi := by rw [hf, h4]; omega
  step as ⟨i6, h6⟩
  step as ⟨i7, h7⟩
  step as ⟨i8, h8, _⟩
  replace h8 : i8.val = 2 ^ 65 := by rw [h8, show i7.val = 65 by omega, u128_size]; rfl
  refine spec_bind (mul i5 i8 (by rw [h8]; omega)) fun i9 h9 => spec_bind (up z) fun i10 h10 => ?_
  rw [h8] at h9
  have b11 : i9.val * i10.val ≤ 2 ^ 92 * 2 ^ 34 := Nat.mul_le_mul (by omega) (by omega)
  refine spec_bind (mul i9 i10 (by omega)) fun i11 h11 => spec_bind (root_spec i11) fun i12 h12 => ?_
  step as ⟨r, hrr, _⟩
  have e11 : i11.val = (2 ^ 65 * ((P.Qb : ℤ) - q.val) * P.Z).toNat := by
    rw [h11, h9, h10, hz, h5, hr]
    obtain c | c := le_total 0 ((P.Qb : ℤ) - q.val)
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le c
      rw [hn, show (2 : ℤ) ^ 65 * n * P.Z = ((n * 2 ^ 65 * P.Z : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast, Int.toNat_natCast]
    · rw [Int.toNat_of_nonpos c, Int.toNat_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) c)
        (Int.natCast_nonneg _))]; simp
  replace hrr : r.val = i11.val.sqrt := by
    rw [hrr, u128_size, Nat.shiftLeft_zero, Nat.mod_eq_of_lt (lt128 _), h12]
  have br : r.val ≤ 2 ^ 63 := by
    rw [hrr]; exact Nat.le_of_lt_succ (Nat.sqrt_lt.2 (by omega))
  have rg : |(r.val : ℤ) * g.val| ≤ 2 ^ 63 * 2 ^ 34 := by
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]; exact mul_le_mul (by omega) hg (abs_nonneg _) (by norm_num)
  have rg' := abs_le.1 rg
  refine spec_bind (wide e) fun i13 h13 => spec_bind ione fun i14 h14 => spec_bind (imul i13 i14 (by rw [h14]; exact abs_lt.2 (by omega))) fun i15 h15 =>
    spec_bind (exp_spec t ht i15) fun a ⟨ha, ba⟩ => spec_bind (wide e) fun i16 h16 => spec_bind (iadd i16 room (abs_lt.2 (by omega))) fun i17 h17 =>
    spec_bind ione fun i18 h18 => spec_bind (imul i17 i18 (by rw [h18]; exact abs_lt.2 (by omega))) fun i19 h19 =>
    spec_bind (sgn r (by omega)) fun i20 h20 => spec_bind (wide g) fun i21 h21 =>
    spec_bind (imul i20 i21 (by rw [h20, h21]; exact rg.trans_lt (by norm_num))) fun i22 h22 => spec_bind (ishr i22) fun i23 h23 => ?_
  rw [h20, h21] at h22
  rw [h18] at h19
  refine spec_bind (iadd i19 i23 (abs_lt.2 (by omega))) fun i24 h24 => spec_bind (iadd i24 1#i128 (abs_lt.2 (by
    rw [show (1#i128).val = 1 from rfl]; omega))) fun i25 h25 => spec_bind (exp_spec t ht i25) fun b ⟨hb, bb⟩ => ?_
  rw [show i15.val = 2 ^ 32 * e.val by rw [h15, h13, h14, mul_comm]] at ha
  rw [show i25.val = 2 ^ 32 * (e.val + P.Qb - q.val) + (r.val : ℤ) * g.val / 2 ^ 28 + 1 by
    rw [h25, h24, h23, h22, h19, h17, h16, hr, show (1#i128).val = 1 from rfl]; ring, hrr, e11] at hb
  refine spec_bind (lt_spec b fl) fun i26 h26 => spec_bind (select_spec i26 (by rw [h26]; split_ifs <;> omega) b fl) fun least hs =>
    spec_bind (sgn b (by omega)) fun i27 h27 => spec_bind (sgn fl (by omega)) fun i28 h28 =>
    spec_bind (isub i27 i28 (abs_lt.2 (by omega))) fun i29 h29 => spec_bind (at_least_zero_spec i29) fun rise hri =>
    spec_bind (lt_spec a fl) fun i30 h30 => spec_bind (wsub a least) fun i31 h31 =>
    spec_bind (select_spec i30 (by rw [h30]; split_ifs <;> omega) rise i31) fun gap hgap => spec_bind (up v) fun i32 h32 =>
    spec_bind (add i32 1#u128 (by rw [show (1#u128).val = 1 from rfl]; omega)) fun v1 hv => ?_
  replace hv : v1.val = v.val + 1 := by rw [hv, h32]; rfl
  replace hgap := gap_eq ba bb (h26 ▸ hs) (by rw [hri, h29, h27, h28]) h31 (h30 ▸ hgap)
  clear hs hri h29 h27 h28 h31 h30 h26 h25 h24 h23 h22 h21 h20 h19 h18 h17 h16 h15 h14 h13 rg rg' br hrr e11 h12 h11 b11 h10 h9 h8 h7 h6 h5
  have m1 : level.val * v1.val ≤ (2 ^ 64 - 1) * 2 ^ 64 := Nat.mul_le_mul (by omega) (by omega)
  refine spec_bind (mul level v1 (by omega)) fun i33 h33 => spec_bind (le_shl32_spec i33 b bb) fun forced hfo =>
    spec_bind (pow2 _ 64 rfl (by omega)) fun i34 h34 => ?_
  step as ⟨i35, h35⟩
  have m2 : i35.val * v1.val ≤ (2 ^ 64 - 1) * 2 ^ 64 := Nat.mul_le_mul (by omega) (by omega)
  refine spec_bind (mul i35 v1 (by omega)) fun i36 h36 => spec_bind (le_shl32_spec i36 gap hgap.2) fun free hfr => spec_bind (up u) fun i37 h37 =>
    spec_bind (lt_spec i37 level) fun i38 h38 => ?_
  step as ⟨i39, h39, _⟩
  rw [lift, bind_tc_ok]
  refine spec_bind (up _) fun i41 h41 => ?_
  have f1 : free.val ≤ 1 := by rw [hfr]; split_ifs <;> omega
  step as ⟨i42, h42⟩
  rw [lift, bind_tc_ok]
  refine spec_bind (up _) fun i44 h44 => spec_bind (select_spec i38 (by rw [h38]; split_ifs <;> omega) i41 i44) fun o ho => (spec_ok _).2 ?_
  have k1 : ((P.Phi : ℤ) * (v.val + 1) ≤ 2 ^ 32 * b.val) ↔ i33.val ≤ 2 ^ 32 * b.val := by
    rw [h33, hl, hv]; exact_mod_cast Iff.rfl
  have k2 : ((2 ^ 64 - P.Phi : ℤ) * (v.val + 1) ≤ 2 ^ 32 * gap.val) ↔ i36.val ≤ 2 ^ 32 * gap.val := by
    rw [h36, hv, show (2 ^ 64 - P.Phi : ℤ) = i35.val by omega]; exact_mod_cast Iff.rfl
  have ef : (2 ^ 32 * P.Phi : ℤ) = fl.val := by omega
  simp only [floorOn, ← ha, ← hb, ef, ← hgap.1, k1, k2]
  rw [UScalar.cast_val_eq, ho, h38, h37, hl, h41, h44, UScalar.val_xor, UScalar.val_xor, h39, h42, hfo, hfr]
  exact last ..
end Rime.Tie.OpenTie
