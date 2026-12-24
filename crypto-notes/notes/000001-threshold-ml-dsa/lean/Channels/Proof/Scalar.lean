import Channels.Statement.Scalar
import Standards.Basic.Lemmas
/-! The two loops of the map to scalars. -/
set_option exponentiation.threshold 600
namespace Channels.Curve
open Standards Fips186

theorem be_cons (b : Byte) (X : Standards.Bytes) : natOfBytesBE (b :: X) = b.toNat * 256 ^ X.length + natOfBytesBE X := by
  have (Y : Standards.Bytes) : natOfBytesLE (Y ++ [b]) = b.toNat * 256 ^ Y.length + natOfBytesLE Y := by
    induction Y with
    | nil => simp [natOfBytesLE]
    | cons y Y ih => simp only [natOfBytesLE, List.cons_append, List.foldr_cons, List.length_cons] at *; rw [ih]; ring
  simp [natOfBytesBE, this]
theorem be_lt (X : Standards.Bytes) : natOfBytesBE X < 256 ^ X.length := by
  induction X with
  | nil => simp [natOfBytesBE, natOfBytesLE]
  | cons b X ih =>
    rw [be_cons, List.length_cons, pow_succ]
    have : b.toNat ≤ 255 := by have := b.isLt; omega
    nlinarith [Nat.mul_le_mul_right (256 ^ X.length) this]
theorem be_append (X Y : Standards.Bytes) : natOfBytesBE (X ++ Y) = natOfBytesBE X * 256 ^ Y.length + natOfBytesBE Y := by
  induction X with
  | nil => simp [natOfBytesBE, natOfBytesLE]
  | cons b X ih => rw [List.cons_append, be_cons, be_cons, ih, List.length_append]; ring
theorem be_bytes {k : ℕ} (X : Vector Byte k) : bytesBE (.ofNat (8 * k) (natOfBytesBE X)) = X := by
  refine Vector.toList_inj.1 (bitsOfBytesMsb_inj ?_)
  have := bitsMsb_ofNat_natOfBitsMsb (first (8 * k) (bitsOfBytesMsb X) (by simp))
  rw [toList_first, List.take_of_length_le (by simp), natOfBitsMsb_bitsOfBytesMsb] at this
  rw [bitsOfBytesMsb_bytesBE, this, toList_first, List.take_of_length_le (by simp)]

/-- The number in the bytes from place k on. -/
def tail (x : Vector Byte 66) (k : ℕ) : ℤ := natOfBytesBE (x.toList.drop k)
theorem tail_step (x : Vector Byte 66) (i : Fin 66) : tail x i = x[i].toNat * 256 ^ (65 - i.1) + tail x (i + 1) := by
  rw [tail, tail, List.drop_eq_getElem_cons (by simp), be_cons]
  simp
theorem tail_end (x : Vector Byte 66) : tail x 66 = 0 := by
  rw [tail, List.drop_of_length_le (by simp)]; rfl
theorem tail_set (x : Vector Byte 66) (i : Fin 66) (b : Byte) : tail (x.set i b) (i + 1) = tail x (i + 1) := by
  rw [tail, tail, Vector.toList_set, List.drop_set_of_lt (by omega)]
theorem tail_lt (x : Vector Byte 66) (k : ℕ) : 0 ≤ tail x k ∧ tail x k < 256 ^ (66 - k) := by
  have := be_lt (x.toList.drop k)
  simp only [List.length_drop, Vector.length_toList] at this
  exact ⟨Int.natCast_nonneg _, by unfold tail; exact_mod_cast this⟩

theorem down {σ : Type} {k : ℕ} (P : ℕ → σ → Prop) (f : σ → Fin k → σ) (s : σ) (start : P k s)
    (step : ∀ (i : Fin k) s, P (i + 1) s → P i (f s i)) : P 0 ((List.finRange k).reverse.foldl f s) := by
  have (j : ℕ) (h : j ≤ k) : P j (((List.finRange k).drop j).reverse.foldl f s) := by
    induction h using Nat.decreasingInduction with
    | self => rw [List.drop_of_length_le (by simp)]; exact start
    | of_succ j h ih =>
      rw [List.drop_eq_getElem_cons (by simpa), List.reverse_cons, List.foldl_append]
      simpa using step ⟨j, h⟩ _ ih
  exact this 0 (Nat.zero_le k)

theorem digit (c : BitVec 16) (a b : Byte) (h : -1 ≤ c.toInt ∧ c.toInt ≤ 1) :
    (asU8 (c + into a - into b)).toNat + 256 * ((c + into a - into b).sshiftRight 8).toInt = c.toInt + a.toNat - b.toNat := by
  have := a.isLt; have := b.isLt; have := c.isLt
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
  simp only [BitVec.toInt_eq_toNat_cond, asU8, into, BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_add] at *
  split at h <;> split <;> omega

theorem pow_step (i : Fin 66) : (256 : ℤ) ^ (66 - i.1) = 256 * 256 ^ (65 - i.1) := by
  rw [← pow_succ']; congr 1; omega

theorem borrows (a b : Vector Byte 66) :
    (List.finRange 66).reverse.foldl (fun c i => (c + into a[i] - into b[i]).sshiftRight 8) 0 =
      if tail a 0 < tail b 0 then -1 else 0 := by
  have := down (fun k (c : BitVec 16) => (c.toInt = -1 ∨ c.toInt = 0) ∧
      ∃ r, 0 ≤ r ∧ r < 256 ^ (66 - k) ∧ tail a k - tail b k = r + c.toInt * 256 ^ (66 - k))
    (fun c (i : Fin 66) => (c + into a[i] - into b[i]).sshiftRight 8) 0 (by simp [tail_end]) fun i c ⟨h, r, r0, r1, e⟩ => by
      have d := digit c a[i] b[i] (by omega)
      have := a[i].isLt; have := b[i].isLt; have := (asU8 (c + into a[i] - into b[i])).isLt
      rw [show 66 - (i.1 + 1) = 65 - i.1 by omega] at r1 e
      refine ⟨by omega, r + (asU8 (c + into a[i] - into b[i])).toNat * 256 ^ (65 - i.1), by positivity, ?_, ?_⟩
      · have : ((asU8 (c + into a[i] - into b[i])).toNat : ℤ) ≤ 255 := by omega
        rw [pow_step]; nlinarith
      · rw [tail_step a, tail_step b, pow_step]; linear_combination e - 256 ^ (65 - i.1) * d
  obtain ⟨h, r, r0, r1, e⟩ := this
  refine BitVec.eq_of_toInt_eq ?_
  generalize (256 : ℤ) ^ (66 - 0) = B at *
  rcases h with h | h <;> rw [h] at e ⊢ <;> split <;> first | rfl | omega

theorem carries (a b : Vector Byte 66) (h : 0 ≤ 1 + tail a 0 - tail b 0 ∧ 1 + tail a 0 - tail b 0 < 256 ^ (66 - 0))
    {σ : Type} (c : σ → BitVec 16) (o : σ → Vector Byte 66) (f : σ → Fin 66 → σ) (s : σ) (c0 : c s = 1) (o0 : o s = a)
    (fc : ∀ s i, c (f s i) = (c s + into (o s)[i] - into b[i]).sshiftRight 8)
    (fo : ∀ s i, o (f s i) = (o s).set i (asU8 (c s + into (o s)[i] - into b[i]))) :
    tail (o ((List.finRange 66).reverse.foldl f s)) 0 = 1 + tail a 0 - tail b 0 := by
  have := down (fun k s => (-1 ≤ (c s).toInt ∧ (c s).toInt ≤ 1) ∧ (∀ j : Fin 66, j < k → (o s)[j] = a[j]) ∧
      1 + tail a k - tail b k = tail (o s) k + (c s).toInt * 256 ^ (66 - k))
    f s (by simp [tail_end, c0, o0]) fun i s ⟨h, same, e⟩ => by
      rw [fc, fo, same i (by omega)]
      have d := digit (c s) a[i] b[i] h
      have := a[i].isLt; have := b[i].isLt; have := (asU8 (c s + into a[i] - into b[i])).isLt
      rw [show 66 - (i.1 + 1) = 65 - i.1 by omega] at e
      refine ⟨by omega, fun j hj => ?_, ?_⟩
      · rw [← same j (by omega)]; exact Vector.getElem_set_ne _ _ (by omega)
      · rw [tail_step a, tail_step b, tail_step (Vector.set ..), tail_set, pow_step]
        simp only [Fin.getElem_fin, Vector.getElem_set_self] at *
        linear_combination e - 256 ^ (65 - i.1) * d
  obtain ⟨hc, -, e⟩ := this
  have := tail_lt (o ((List.finRange 66).reverse.foldl f s)) 0
  generalize (256 : ℤ) ^ (66 - 0) = B at *
  generalize (c _).toInt = z at *
  obtain rfl | rfl | rfl : z = -1 ∨ z = 0 ∨ z = 1 := by omega
  all_goals omega

theorem masked (draw : Vector Byte 98) : let a : Vector Byte 66 := first 66 draw
    tail (a.set 0 (a[0] &&& 1)) 0 = (natOfBytesBE (draw.toList.take 66) % 2 ^ 521 : ℕ) := by
  intro a
  have h1 := tail_step a 0
  have h2 := tail_step (a.set 0 (a[0] &&& 1)) 0
  have h3 := tail_set a 0 (a[0] &&& 1)
  have h4 := tail_lt a 1
  have h5 : (a[0] &&& 1).toNat = a[0].toNat % 2 := by simp [Nat.and_one_is_mod]
  have h6 : tail a 0 = natOfBytesBE (draw.toList.take 66) := rfl
  simp only [Fin.getElem_fin, Fin.val_zero, Vector.getElem_set_self, Nat.zero_add, h5] at h1 h2 h3
  rw [show (256 : ℤ) ^ (65 - 0) = 2 ^ 520 by decide +kernel] at h1 h2
  rw [show (256 : ℤ) ^ (66 - 1) = 2 ^ 520 by decide +kernel] at h4
  rw [h2, h3, Int.natCast_mod (natOfBytesBE _), ← h6, h1, show ((2 ^ 521 : ℕ) : ℤ) = 2 * 2 ^ 520 by decide +kernel]
  generalize (2 : ℤ) ^ 520 = B at *
  have := Nat.div_add_mod a[0].toNat 2
  have h7 : a[0].toNat % 2 < 2 := Nat.mod_lt _ (by decide)
  generalize a[0].toNat % 2 = r at *
  generalize a[0].toNat / 2 = q at this
  rw [show (a[0].toNat : ℤ) * B + tail a 1 = r * B + tail a 1 + 2 * B * q by rw [← this]; push_cast; ring,
    Int.add_mul_emod_self_left, Int.emod_eq_of_lt] <;> interval_cases r <;> simp <;> omega

theorem sizes : 0 < n - 1 ∧ n - 1 ≤ 2 ^ 521 ∧ 2 ^ 521 < 2 * (n - 1) ∧ n - 1 < 256 ^ 66 := by decide +kernel

theorem reduces : Reduces := fun draw => by
  have key : natOfBytesBE (scalar draw) = natOfBytesBE (draw.toList.take 66) % 2 ^ 521 % (n - 1) + 1 := by
    have hm := masked draw
    have hv : natOfBytesBE (draw.toList.take 66) % 2 ^ 521 < 2 ^ 521 := Nat.mod_lt _ (Nat.two_pow_pos _)
    have ho : tail orderLessOne 0 = (n - 1 : ℕ) := by decide +kernel
    have h0 : tail (orderLessOne.map (· &&& ~~~(asU8 (-1)))) 0 = 0 := by decide +kernel
    have h1 : tail (orderLessOne.map (· &&& ~~~(asU8 0))) 0 = (n - 1 : ℕ) := by decide +kernel
    have hB : ((n - 1 : ℕ) : ℤ) < 256 ^ (66 - 0) := by decide +kernel
    obtain ⟨s1, s2, s3, -⟩ := sizes
    refine Int.natCast_inj.1 (?_ : tail (scalar draw) 0 = _)
    simp only [scalar, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, Id.run_pure, borrows]
    dsimp only at hm
    generalize natOfBytesBE (draw.toList.take 66) % 2 ^ 521 = v at *
    generalize (first 66 draw.toList _).set 0 _ _ = a at *
    generalize n - 1 = m at *
    generalize 2 ^ 521 = N at *
    rw [hm, ho]
    split
    · rw [carries a (orderLessOne.map (· &&& ~~~(asU8 (-1)))) (by omega) Prod.snd Prod.fst _ _ rfl rfl
        (fun _ _ => by simp) (fun _ _ => by simp), Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [carries a (orderLessOne.map (· &&& ~~~(asU8 0))) (by omega) Prod.snd Prod.fst _ _ rfl rfl
        (fun _ _ => by simp) (fun _ _ => by simp), Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  have := Nat.mod_lt (natOfBytesBE (draw.toList.take 66) % 2 ^ 521) sizes.1
  exact ⟨key, by omega, by omega⟩

theorem lsb_lt (X : Bits) : natOfBitsLsb X < 2 ^ X.length := by
  induction X with
  | nil => simp [natOfBitsLsb]
  | cons b X ih =>
    simp only [natOfBitsLsb, List.foldr_cons, List.length_cons, pow_succ] at *
    have := b.toNat_le; omega
theorem bits_value (draw : Vector Byte 98) :
    bitStringToInteger (bits draw) = natOfBytesBE (draw.toList.take 66) % 2 ^ 521 := by
  rw [← natOfBitsMsb_bitsOfBytesMsb, bitsOfBytesMsb_take, bits, toList_first, List.take_drop, bitStringToInteger]
  have hl : ((bitsOfBytesMsb draw.toList).take (8 * 66)).length = 528 := by simp
  generalize (bitsOfBytesMsb draw.toList).take _ = X at *
  have := lsb_lt (X.drop 7).reverse
  conv_rhs => rw [← List.take_append_drop 7 X, natOfBitsMsb, List.reverse_append, natOfBitsLsb_append]
  rw [List.length_reverse, List.length_drop, hl] at *
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt this, natOfBitsMsb]

theorem bias (t : ℕ) (h : t ≥ 64) (h' : t ≤ 261) : let ρ : ℚ := (2 ^ 521 % (n - 1) : ℕ) / (n - 1)
    ¬(2 * ρ * (1 - ρ) * (n - 1) > 1 / 2 ^ t * (2 ^ 521 : ℕ) ∨ (1 / 2 ^ t : ℚ) > 1 / 2 ^ 64) := by
  intro ρ
  have : 2 * ρ * (1 - ρ) * (n - 1) ≤ 1 / 2 ^ 261 * (2 ^ 521 : ℕ) := by decide +kernel
  have h1 : (1 / 2 ^ 261 : ℚ) ≤ 1 / 2 ^ t := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two h')
  have h2 : (1 / 2 ^ t : ℚ) ≤ 1 / 2 ^ 64 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two h)
  exact not_or.2 ⟨not_lt.2 (this.trans (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _))), not_lt.2 h2⟩

theorem pair {K : Fq} (D : Domain K) {l t : ℕ} (X : Vector Bool l) (h : t ≥ 64) (d : Fips186.Interval D.n) (a : ¬ len D.n < 224)
    (b : ¬ 2 ^ l < D.n) (e : d.1 = bitStringToInteger X % (D.n - 1) + 1)
    (c : let ρ : ℚ := (2 ^ l % (D.n - 1) : ℕ) / (D.n - 1)
      ¬(2 * ρ * (1 - ρ) * (D.n - 1) > 1 / 2 ^ t * (2 ^ l : ℕ) ∨ (1 / 2 ^ t : ℚ) > 1 / 2 ^ 64)) :
    keyPairExtraBits D t (some X) h = some (d, D.mul d D.G) := by
  have c (hh) : modularReduction X D.n (1 / 2 ^ t) hh = some d := by
    unfold modularReduction
    simp only [Vector.length_toList]
    rw [if_neg b, if_neg c]
    refine congrArg some (Subtype.ext ?_)
    simp only [val_mod, e, ← Int.natCast_mod, Int.toNat_natCast]
  unfold keyPairExtraBits
  simp only [dif_neg a, Option.bind_eq_bind, Option.bind_some, c]
  rfl
theorem octets {k : ℕ} (X : Vector Byte k) (h) : X = integerToOctetString (natOfBytesBE X) k h := by
  rw [integerToOctetString, BitVec.ofNatLT_eq_ofNat, be_bytes]

theorem converts : Converts := fun draw t h h' => by
  obtain ⟨e, lo, hi⟩ := reduces draw
  rw [← bits_value] at e
  generalize scalar draw = x at *
  exact ⟨⟨natOfBytesBE x, lo, hi⟩, _, hi.trans_lt sizes.2.2.2,
    pair Sp800186.P521 (bits draw) h _ (by decide +kernel) (by decide +kernel) e (bias t h h'), octets x _⟩

end Channels.Curve
