import NistP.Small.Aeneas.Extra.Shorten
/-! # Products modulo n, and scalars of half the size -/
namespace NistP.Small.Aeneas
open _root_.Aeneas _root_.Aeneas.Std Result WP fastp
set_option exponentiation.threshold 700
variable {L : Usize} {c : curve.Curve L} {n : ℕ}

/-- The constants have n, minus its inverse modulo 2^64 and R² for R = 2^(64·words). -/
structure Modular (c : curve.Curve L) (n : ℕ) : Prop where
  order : num ((c.c.constants.val.drop 40).take 9) = n
  inverse : ((c.c.constants.val[49]!).val * n + 1) % 2 ^ 64 = 0
  square : num ((c.c.constants.val.drop 90).take 9) = 2 ^ (128 * ((L.val + 7) / 8)) % n
  size : 0 < L.val ∧ L.val ≤ 72 ∧ n < 2 ^ (64 * ((L.val + 7) / 8)) ∧ n < 2 ^ 574 ∧ 1 < n

theorem words_ne (x y : Nine) : core.array.equality.PartialEqArray.ne core.cmp.PartialEqU64 x y = ok (!decide (x = y)) := by
  have all : ∀ l r : List U64, l.length = r.length → List.allM (fun (x, y) => do let b ← core.cmp.PartialEqU64.ne x y; ok (¬ b)) (l.zip r) = ok (decide (l = r)) := by
    intro l
    induction l with
    | nil => rintro (_ | _) e <;> first | rfl | cases e
    | cons a l ih =>
      rintro (_ | ⟨b, r⟩) e; · cases e
      have := ih r (by simpa using e)
      by_cases c : a = b <;> simp_all [List.allM, core.cmp.PartialEqU64, pure]
  rw [core.array.equality.PartialEqArray.ne, core.array.equality.PartialEqArray.eq, if_pos (by simp), all _ _ (by simp)]
  simp [Std.Array.eq_iff]

theorem Modular.number (m : Modular c n) (i : Usize) (h : i.val = 40) : modulus.number (Array.to_slice c.c.constants) i ⦃ r => num r.val = n ⦄ :=
  spec_mono (number_spec _ _ (by simp [h])) fun r e => by rw [e, h]; simpa using m.order
theorem Modular.coprime (m : Modular c n) (k) : (2 ^ k).Coprime n := Nat.Coprime.pow_left _ ((Nat.coprime_two_left).2 (by
  have := m.inverse
  by_contra z
  obtain ⟨j, rfl⟩ := Nat.not_odd_iff_even.1 z
  rw [← two_mul, mul_left_comm] at this; omega))

theorem times_spec (m : Modular c n) (x y : Nine) (hx : num x.val < n) (hy : num y.val < n) :
    curve.public.Curve.times c x y ⦃ r => num r.val < n ∧ num r.val * 2 ^ (64 * ((L.val + 7) / 8)) ≡ num x.val * num y.val [MOD n] ⦄ := by
  unfold curve.public.Curve.times modulus.product machine.SLOT machine.N
  obtain ⟨l0, l1, l2, l3, -⟩ := m.size
  step as ⟨i, hi⟩; step as ⟨s, hs⟩; step as ⟨w, hw⟩
  have hi : i.val = 40 := by scalar_tac
  have hw : w.val = (L.val + 7) / 8 := by scalar_tac
  have hs : s.val = c.c.constants.val.drop 40 := by simp [hs, hi]
  refine spec_mono (mul_spec x y s w (by simp [Slice.length, hs]) (by omega) (by omega)) fun r h => hw ▸ h n (hs ▸ m.order) (hw ▸ l2) (by omega) ?_ hx hy
  rw [← m.inverse, hs]; simp

/-- Reads a number below n and multiplies it by by/R. -/
theorem halved_spec (m : Modular c n) (b : Std.Array U8 L) (y : Nine) (hy : num y.val < n) : curve.public.Curve.halved c b y ⦃ r => match r with
    | .Ok x => beNat (bl b.val) < n ∧ num x.val < n ∧ num x.val * 2 ^ (64 * ((L.val + 7) / 8)) ≡ beNat (bl b.val) * num y.val [MOD n]
    | .Err _ => n ≤ beNat (bl b.val) ⦄ := by
  unfold curve.public.Curve.halved machine.SLOT machine.N curve.check
  simp only [lift, bind_tc_ok]
  refine spec_bind (from_bytes_spec _ (by simpa using m.size.2.1)) fun k hk => ?_
  step as ⟨i, hi⟩
  refine spec_bind (m.number i (by scalar_tac)) fun a ha => ?_
  step as ⟨o, ho⟩
  have hk : num k.val = beNat (bl b.val) := by simpa using hk
  rw [ha] at ho
  by_cases q : num k.val < n <;> simp only [ho, q, decide_true, decide_false, if_true, Bool.false_eq_true, if_false, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  · exact spec_bind (times_spec m k y q hy) fun x h => (spec_ok _).2 (hk ▸ ⟨q, h⟩)
  · simpa [← hk] using q

theorem times_v_spec (m : Modular c n) (x v s : Nine) (hx : num x.val < n) (hs : num s.val = Half.size (num v.val) * 2 ^ (64 * ((L.val + 7) / 8)) % n) :
    curve.public.Curve.times_v c x v s ⦃ r => num r.val = Half.turned n (num v.val) (num x.val * Half.size (num v.val) % n) ⦄ := by
  unfold curve.public.Curve.times_v machine.SLOT machine.N Half.turned
  refine spec_bind (times_spec m x s hx (hs ▸ Nat.mod_lt _ (by have := m.size; omega))) fun p ⟨l, e⟩ => ?_
  have e : num p.val = num x.val * Half.size (num v.val) % n := by
    rw [← Nat.mod_eq_of_lt l]
    exact Nat.ModEq.cancel_right_of_coprime (m.coprime _).symm (e.trans (by rw [hs, mul_assoc]; exact (Nat.mod_modEq _ _).mul_left _))
  step as ⟨b, hb⟩
  by_cases q : 2 ^ 575 ≤ num v.val <;> simp only [hb, q, decide_true, decide_false, if_true, Bool.false_eq_true, if_false, lift, bind_tc_ok]
  · step as ⟨i, hi⟩
    refine spec_bind (m.number i (by scalar_tac)) fun a ha => spec_mono (minus_spec _ p a) fun r h => ?_
    rw [if_neg (by omega), h, ha, e]; rfl
  · rw [if_pos (by omega)]; exact (spec_ok _).2 e

theorem short_pair_spec (m : Modular c n) (u v k : Nine) (h : Usize) (hk : num k.val < n) (hh : 2 ^ h.val ≤ n) : curve.public.Curve.short_pair c u v k h ⦃ r => ∀ s ∈ r,
    Half.Short n h.val (num u.val) (num v.val) (num k.val) ∧ num s.val = Half.size (num v.val) * 2 ^ (64 * ((L.val + 7) / 8)) % n ⦄ := by
  unfold curve.public.Curve.short_pair machine.SLOT machine.RR
  step as ⟨z, hz⟩; step as ⟨i, hi⟩
  split; · exact (spec_ok _).2 nofun
  step as ⟨j, hj⟩
  split; · exact (spec_ok _).2 nofun
  have lu : num u.val < 2 ^ h.val := Nat.size_le.1 (by scalar_tac)
  have lz : num z.val < 2 ^ h.val := Nat.size_le.1 (by scalar_tac)
  step as ⟨a, ha⟩; step as ⟨b, hb⟩
  simp only [lift, bind_tc_ok]
  split; · exact (spec_ok _).2 nofun
  rename_i odd
  have odd : num u.val % 2 = 1 ∨ num v.val % 2 = 1 := by
    rw [← low_bit, ← low_bit, ← ha, ← hb]
    by_contra q
    refine odd (UScalar.eq_of_val_eq ?_)
    rw [UScalar.val_and, UScalar.val_or, show (1#u64).val = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.or_mod_two_pow, show a.val % 2 ^ 1 = 0 by omega, show b.val % 2 ^ 1 = 0 by omega]; rfl
  step as ⟨r0, _⟩; step as ⟨r1, h1⟩
  have h1 : r1.val = 90 := by scalar_tac
  refine spec_bind (number_spec _ _ (by simp [h1])) fun w hw => ?_
  have hw : num w.val = 2 ^ (128 * ((L.val + 7) / 8)) % n := by rw [hw, h1]; simpa using m.square
  refine spec_bind (times_spec m z w (by omega) (hw ▸ Nat.mod_lt _ (by omega))) fun s ⟨l, e⟩ => ?_
  have e : num s.val = Half.size (num v.val) * 2 ^ (64 * ((L.val + 7) / 8)) % n := by
    rw [← Nat.mod_eq_of_lt l]
    exact Nat.ModEq.cancel_right_of_coprime (m.coprime _).symm (e.trans (by
      rw [hw, hz, mul_assoc, ← pow_add, ← two_mul, ← mul_assoc 2]; exact (Nat.mod_modEq _ _).mul_left _))
  refine spec_bind (times_v_spec m k v s hk e) fun t ht => ?_
  simp only [words_ne, bind_tc_ok]
  split <;> rename_i q
  · exact (spec_ok _).2 nofun
  · refine (spec_ok _).2 fun _ y => ?_
    cases y
    have : t = u := by simpa using q
    exact ⟨⟨lu, hz ▸ lz, odd, by rw [← ht, this]⟩, e⟩

/-- STATUS: short_scalars finds nothing, or the numbers of a pair that Half.half_size takes. -/
theorem short_scalars_spec {e : curve.public.Extra L} (m : Modular e.of n) {k} (hb : (e.of.c.field.bits.val + 5) / 6 = k) (h1 : 21 ≤ k) (h2 : 6 * k ≤ 575) (h3 : 2 ^ (3 * k) ≤ n)
    (k₁ k₂ : Nine) (l₁ : num k₁.val < n) (l₂ : num k₂.val < n) : curve.public.Extra.short_scalars e k₁ k₂ ⦃ r => ∀ x ∈ r, ∃ u v, v < 2 ^ 576 ∧
      Half.Short n (3 * k) u v ((num k₂.val + num k₂.val) % n) ∧ num x.1.val = Half.ofG n (num k₁.val) u v ∧ num x.2.1.val = Half.both k u v ∧ x.2.2.val = Half.grown u v ⦄ := by
  unfold curve.public.Extra.short_scalars curve.public.columns_once machine.SLOT machine.N
  obtain ⟨-, -, -, n4, n1⟩ := m.size
  have plus (x y w : Nine) (hw : num w.val = n) (hx : num x.val < n) (hy : num y.val < n) : modulus.plus x y w ⦃ r => num r.val = (num x.val + num y.val) % n ⦄ := by
    unfold modulus.plus
    refine spec_bind (add_spec _ _) fun a h1 => spec_mono (reduce_spec _ _) fun r h2 => ?_
    rw [h2, h1, hw, Nat.mod_eq_of_lt (show _ < 2 ^ 576 by omega)]
    split
    · exact (Nat.mod_eq_of_lt ‹_›).symm
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  step as ⟨cols, hc⟩
  have hc : cols.val = k := by scalar_tac
  simp only [lift, bind_tc_ok]
  step as ⟨i, hi⟩
  refine spec_bind (m.number i (by scalar_tac)) fun w hw => ?_
  step as ⟨h, hh⟩
  have hh : h.val = 3 * k := by scalar_tac
  refine spec_bind (plus k₂ k₂ w hw l₂ l₂) fun t ht => ?_
  have tl : num t.val < n := ht ▸ Nat.mod_lt _ (by omega)
  refine spec_bind (shorten_spec w t h (by omega) (by omega) (by omega)) fun ⟨u, v⟩ _ => spec_bind (short_pair_spec m u v t h tl (hh ▸ h3)) fun o ho => ?_
  cases o with
  | none => simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch, core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual]
  | some s =>
  obtain ⟨sh, hs⟩ := ho s rfl
  simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok]
  have bit (x : U64) : (UScalar.cast .Usize (x &&& 1#u64)).val = x.val % 2 := by
    rw [UScalar.cast_val_eq, UScalar.val_and, show (1#u64).val = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by scalar_tac)]
  step as ⟨a, ha⟩; step as ⟨b, hb'⟩
  have ba := bit a; have bb := bit b
  rw [ha, low_bit, ← ha] at ba; rw [hb', low_bit, ← hb'] at bb
  have mu := Nat.mod_lt (num u.val) two_pos; have mv := Nat.mod_lt (num v.val) two_pos
  have : (1#usize).val + (UScalar.cast .Usize (b &&& 1#u64)).val ≤ Usize.max := by rw [bb]; scalar_tac
  step as ⟨i7, h7⟩
  have : (UScalar.cast .Usize (a &&& 1#u64)).val * i7.val ≤ Usize.max := by
    rw [ba]; have : num u.val % 2 * i7.val ≤ 1 * 2 := Nat.mul_le_mul (by omega) (by omega)
    scalar_tac
  step as ⟨gr, hg⟩
  have hg : gr.val = Half.grown (num u.val) (num v.val) := by
    rw [hg, ba, h7, bb, Half.grown]
    rcases Nat.mod_two_eq_zero_or_one (num u.val) with x | x <;> rcases Nat.mod_two_eq_zero_or_one (num v.val) with y | y <;> simp [x, y]
  have vl := num_nine v
  have se := Half.size_eq vl
  refine spec_bind (times_v_spec m k₁ v s l₁ hs) fun g0 e0 => spec_bind (power_num _ (by decide)) fun one e1 => spec_bind (add_spec w one) fun a4 e4 =>
    spec_bind (shift_right_spec a4 _ (by decide) (by decide)) fun a5 e5 => ?_
  have e5 : num a5.val = (n + 1) / 2 := by rw [e5, e4, hw, e1, Nat.mod_eq_of_lt (by simp; omega)]; rfl
  have g2 : gr.val ≤ 2 := by rw [hg, Half.grown]; split_ifs <;> omega
  step as ⟨i8, h8⟩; step as ⟨a6, h6⟩
  have e6 : num a6.val = if Half.grown (num u.val) (num v.val) = 2 then (n + 1) / 2 else 0 := by
    rw [← hg]
    split
    · simp only [show i8.val = 1 by omega, Array.make] at h6; rw [h6]; exact e5
    · simp only [show i8.val = 0 by omega, Array.make] at h6; rw [h6]; rfl
  haveI : NeZero n := ⟨by omega⟩
  have gl : num g0.val < n := e0 ▸ (Half.turned_cast (by omega) (Nat.mod_lt _ (by omega)) vl (num k₁.val) (by simp)).1
  refine spec_bind (plus g0 a6 w hw gl (by rw [e6]; split <;> omega)) fun g eg => ?_
  have : cols.val + (1#usize).val ≤ Usize.max := by scalar_tac
  step as ⟨i9, h9⟩
  refine spec_bind (power_num _ (by omega)) fun a7 e7 => spec_bind (sub_half u a7) fun ⟨a8, _⟩ ⟨e8, _⟩ => ?_
  refine spec_bind (signs_spec a8 h (by omega)) fun f ef => spec_bind (negate_spec v) fun a9 e9 =>
    spec_bind (signs_spec a9 h (by omega)) fun a10 e10 => ?_
  simp only [e7, show i9.val = k + 1 by omega] at e8
  have p1 : 2 ^ (k + 1) < 2 ^ h.val := Nat.pow_lt_pow_right one_lt_two (by omega)
  have p2 : 2 ^ h.val ≤ 2 ^ 576 := Nat.pow_le_pow_right two_pos (by omega)
  have lf := (Half.signs_spec (h := h.val) (by omega) (Half.sub_mod (a := num u.val) (p1.le.trans p2)) (by
    have := sh.1; zify at this p1; rw [abs_lt]; push_cast; constructor <;> linarith [show (0 : ℤ) ≤ num u.val by positivity, show (0 : ℤ) < 2 ^ (k + 1) by positivity])).1
  have lg := (Half.signs_spec (h := h.val) (a := Half.sub 0 (num v.val)) (A := -Half.signed (num v.val)) (by omega) (by unfold Half.sub Half.signed; split <;> omega) (by
    rw [abs_neg, ← se]; exact_mod_cast sh.2.1)).1
  refine spec_bind (behind_spec f a10 h (by omega) (by rwa [ef, e8]) (by rwa [e10, e9])) fun z ez => (spec_ok _).2 fun _ y => ?_
  cases y
  exact ⟨_, _, vl, hh ▸ ht ▸ sh, by rw [eg, e0, e6]; rfl, by rw [ez, ef, e8, e10, e9, hh]; rfl, hg⟩

end NistP.Small.Aeneas
