import Refine.SeedEngine.Proof.Keys.Members
/-! # The calls on terms -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine
open Refine.Mldsa (Gives read)

theorem degree_of {t : keys.Terms} (h : Valid t) : Degree (degreeOf t) ∧ t.n.val + t.slots.val - 1 < 2 ^ degreeOf t := by
  obtain ⟨h1, h2, h3, -, h5, h6, -⟩ := h
  unfold degreeOf degree Degree
  split_ifs <;> omega
@[step] theorem slot_spec (t : keys.Terms) (s : Usize) (h : Valid t) (hs : s.val < t.slots.val) :
    keys.Terms.slot t s ⦃ r => IsE (degreeOf t) r (slotE t s.val) ⦄ := by
  have hd := (degree_of h).2
  obtain ⟨h1, h2, h3, -, h5, h6, -⟩ := h
  unfold keys.Terms.slot slotE IsE
  split
  · subst s
    simp [inE, digits]
  · have : s.val ≠ 0 := by scalar_tac
    step as ⟨i, hi⟩
    have e : (UScalar.cast .U8 i).val = t.n.val + s.val := by
      rw [UScalar.cast_val_eq, hi]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 8; omega)
    rw [e, if_neg this]
    exact ⟨by omega, rfl⟩
theorem version_eq : keys.version = ok 1#u8 := by unfold keys.version keys.VERSION; rfl
open Classical in
theorem termBytes_eq (t : keys.Terms) : termBytes t =
    le 1 t.n.val ++ le 1 t.f.val ++ le 1 ((if t.long = .Keccak then 1 else 0) + 2 * (t.slots.val - 1)) ++ bytes t.holders.val := rfl
/-- The version adds nothing to the byte of f. -/
theorem versioned {α} (x : U8) (k : U8 → Result α) :
    (do let a ← keys.version; let b ← a - 1#u8; let c ← b <<< 4#i32; let d ← lift (x ||| c); k d) = k x := by
  obtain ⟨b, eb, hb⟩ := spec_imp_exists (U8.sub_spec (x := 1#u8) (y := 1#u8) (by simp))
  obtain ⟨c, ec, hc⟩ : ∃ c : U8, b <<< 4#i32 = ok c ∧ c.val = 0 := by
    refine spec_imp_exists ?_
    step as ⟨c, hc⟩
    rw [hc, hb.1]; simp
  rw [version_eq, bind_tc_ok, eb, bind_tc_ok, ec, bind_tc_ok, lift, bind_tc_ok,
    show x ||| c = x from UScalar.eq_of_val_eq (by rw [UScalar.val_or, hc, Nat.or_zero])]
@[step] theorem encodeTerms_spec (t : keys.Terms) (h : Valid t) : keys.Terms.encode t ⦃ r => bytes r.val = termBytes t ⦄ := by
  obtain ⟨h1, h2, h3, -, h5, h6, -⟩ := h
  have cast : ∀ x : Usize, x.val < 256 → (UScalar.cast .U8 x).val = x.val := fun x hx => by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt hx
  have := @usize_big
  unfold keys.Terms.encode
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  rw [versioned]
  obtain ⟨b, eb, hb⟩ : ∃ b, keys.Long.Insts.CoreCmpPartialEqLong.eq t.long .Keccak = ok b ∧ (b = true ↔ t.long = .Keccak) := by
    cases t.long
    · exact ⟨false, by simp [keys.Long.Insts.CoreCmpPartialEqLong.eq, read_discriminant, keys.Long.read_discriminant], by simp⟩
    · exact ⟨true, by simp [keys.Long.Insts.CoreCmpPartialEqLong.eq], by simp⟩
  rw [eb, bind_tc_ok]
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  step as ⟨y, hy⟩
  step as ⟨s, hs⟩
  have ey : (alloc.slice.Slice.into_vec y).val = [i, i1, i6] := by rw [hy]; simp [alloc.slice.Slice.into_vec]
  have es : s.val = t.holders.val := by rw [hs]; simp
  refine spec_mono (extend_spec _ _ (by rw [ey, es]; simp; omega)) fun r hr => ?_
  have e4 : i4.val = t.slots.val - 1 := by
    rw [hi4, core.num.U8.wrapping_sub_val_eq, hi3, cast _ (by omega), Rust.Scalar.size_eq]
    show (_ + (2 ^ 8 - 1)) % 2 ^ 8 = _
    omega
  have e5 : i5.val = (t.slots.val - 1) * 2 ^ 1 := by
    rw [hi5, e4, Nat.shiftLeft_eq]
    refine Nat.mod_eq_of_lt ?_
    simp only [U8.size, U8.numBits, UScalarTy.numBits]
    omega
  have e6 := Rust.Scalar.or_high (k := 1) (x := i2) (by rw [hi2]; cases b <;> simp) e5
  rw [hr, ey, es, termBytes_eq, ← cast t.n (by omega), ← cast t.f (by omega), ← hi, ← hi1, le_one, le_one]
  have : ∀ v, v = i6.val → bytes ([i, i1, i6] ++ t.holders.val) = [byte i] ++ [byte i1] ++ le 1 v ++ bytes t.holders.val := by
    rintro _ rfl
    simp [le_one]
  refine this _ ?_
  rw [hi6, e6, hi2]
  cases b
  · rw [if_neg (fun h => by simpa using hb.2 h)]; simp; omega
  · rw [if_pos (hb.1 rfl)]; simp; omega
theorem termBytes_length (t : keys.Terms) : (termBytes t).length = 67 := by simp [termBytes]
@[step] theorem seeds_spec (W : Words64) (t : keys.Terms) (hf : t.f.val < t.n.val) (hn : t.n.val ≤ 31) :
    keys.Terms.seeds t ⦃ r => r.val = (t.n.val - 1).choose t.f.val ⦄ := by
  have big : ∀ i, (t.n.val - 1).choose i ≤ 2 ^ 30 := fun i =>
    (Nat.choose_le_two_pow ..).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  unfold keys.Terms.seeds keys.Terms.seeds_loop
  step as ⟨b, hb⟩
  have eb : b.val = t.f.val := by rw [hb, usize_cast_u64]
  refine spec_bind (span_loop core.iter.range.IteratorRange.next_U64_spec _ (fun k (x : U64) => x.val = (t.n.val - 1).choose k)
    (fun x : U64 => x.val = (t.n.val - 1).choose t.f.val) _ _ _ (by simp) ?_ ?_) fun x hx => ?_
  · intro i it it' x _ hi e hx
    simp only [keys.Terms.seeds_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    have ea : a.val = t.n.val := by rw [ha, usize_cast_u64]
    step as ⟨c, hc⟩
    step as ⟨d, hd⟩
    have : x.val * d.val ≤ 2 ^ 30 * 31 := Nat.mul_le_mul (hx ▸ big _) (by omega)
    step as ⟨p, hp⟩
    step as ⟨j, hj⟩
    step as ⟨y, hy⟩
    refine .inl ⟨_, rfl, ?_⟩
    rw [hy, hp, hj, hd, hc, ea, hx, ← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (by omega)]
  · intro it it' x e hx
    simp only [keys.Terms.seeds_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, by simpa [eb] using hx⟩
  · have := big t.f.val
    rw [spec_ok, UScalar.cast_val_eq, hx]
    refine Nat.mod_eq_of_lt ?_
    simp only [UScalarTy.numBits, show System.Platform.numBits = 64 from W]
    omega
@[step] theorem valid_spec (W : Words64) (t : keys.Terms) : keys.Terms.valid t ⦃ r => (r = true ↔ Valid t) ⦄ := by
  have most : keys.MOST.val = 31 := by simp [keys.MOST]
  have w : System.Platform.numBits = 64 := W
  unfold keys.Terms.valid Valid
  refine spec_bind (Pₘ := fun b : Bool => b = true ↔ 1 ≤ t.f.val ∧ 2 * t.f.val + 1 ≤ t.n.val ∧ t.n.val ≤ 31 ∧
    (t.n.val - 1).choose t.f.val ≤ 2 ^ 22) ?_ fun b hb => ?_
  · split
    · split
      · step as ⟨i, hi⟩
        split
        · split
          · step as ⟨j, hj⟩
            unfold keys.MOST_SEEDS
            step as ⟨m, hm⟩
            have em : m.val = 2 ^ 22 := by
              rw [hm, Nat.shiftLeft_eq, Nat.one_mul]
              refine Nat.mod_eq_of_lt ?_
              simp only [Usize.size, Usize.numBits, UScalarTy.numBits, w]
              omega
            rw [decide_eq_true_iff, UScalar.le_equiv, hj, em]
            scalar_tac
          · simp only [spec_ok]; scalar_tac
        · simp only [spec_ok]; scalar_tac
      · simp only [spec_ok]; scalar_tac
    · simp only [spec_ok]; scalar_tac
  · split
    · have := hb.1 ‹_›
      split
      · step as ⟨i, hi⟩
        split
        · step as ⟨j, hj⟩
          step as ⟨l, hl⟩
          rw [decide_eq_true_iff]
          scalar_tac
        · simp only [spec_ok]; scalar_tac
      · simp only [spec_ok]; scalar_tac
    · simp only [spec_ok]
      have := mt hb.2 ‹_›
      tauto

end Refine.SeedEngine.Proof
