import Refine.LargeEngine.Proof.Laws.Words
import Refine.LargeEngine.Proof.Numbers.Ring
import Refine.SeedEngine.Proof.Wire
import Refine.Mldsa.Proof.Keccak
import Refine.Mldsa.Proof.Wipe
/-! # Byte forms and scalars in the rings of words -/
noncomputable section
namespace Refine.LargeEngine.Proof.OnWords
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Refine.SeedEngine Refine.SeedEngine.Proof
open large_engine.base (Ring)
open Refine.Mldsa (read)

theorem size_spec (W : Words64) (count bits : Usize) (h : count.val < 2 ^ 52) (hb : bits.val ≤ 64) :
    seed_engine.wire.bytes count bits ⦃ r => r.val = (count.val * bits.val + 7) / 8 ⦄ := by
  unfold seed_engine.wire.bytes
  have := Take.usize_max W
  have : count.val * bits.val ≤ 2 ^ 52 * 64 := Nat.mul_le_mul h.le hb
  step*
theorem wipe (v : alloc.vec.Vec U8) : alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
    (large_engine.zeroize.Zeroize.Blanket large_engine.U8.Insts.ZeroizeDefaultIsZeroes) v ⦃ _ => True ⦄ := by
  obtain ⟨m, hm⟩ := Refine.Mldsa.each_returns (large_engine.zeroize.Zeroize.Blanket large_engine.U8.Insts.ZeroizeDefaultIsZeroes).zeroize
    (fun _ => ⟨_, rfl⟩) v.val
  unfold alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
  rw [hm]; simp
theorem mod_mod (n : ℕ) {a b : ℕ} (h : a ≤ b) : n % 2 ^ b % 2 ^ a = n % 2 ^ a := Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 h)
theorem raise {v k : ℕ} (hv : v < 2 ^ 64) (hk : k ≤ 64) : v <<< k % U128.size = v * 2 ^ k := by
  have p : 2 ^ k ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) hk
  rw [Nat.shiftLeft_eq]
  exact Nat.mod_eq_of_lt (by simp only [U128.size, U128.numBits]; show _ < 2 ^ 128; nlinarith [Nat.two_pow_pos k])

/-! ## Reading -/
theorem gather_spec (W : Words64) (b : Slice U8) (bits : Usize) (held : U128) (hv a : Usize) (k : ℕ) (hb : bits.val ≤ 64) (hh : hv.val < 8)
    (e : 8 * a.val = k + hv.val) (hk : k + bits.val ≤ 8 * b.val.length) (h : held.val = number (bytes b.val) / 2 ^ k % 2 ^ hv.val) :
    base.Small.Insts.Large_engineBaseBaseU32.decode_loop0_loop0 b bits held hv a ⦃ held' hv' a' => bits.val ≤ hv'.val ∧
      hv'.val < bits.val + 8 ∧ 8 * a'.val = k + hv'.val ∧ held'.val = number (bytes b.val) / 2 ^ k % 2 ^ hv'.val ⦄ := by
  unfold base.Small.Insts.Large_engineBaseBaseU32.decode_loop0_loop0
  apply loop.spec_decr_nat (fun s => bits.val - s.2.1.val) (fun s => s.2.1.val < bits.val + 8 ∧ 8 * s.2.2.val = k + s.2.1.val ∧
    s.1.val = number (bytes b.val) / 2 ^ k % 2 ^ s.2.1.val)
  · rintro ⟨x, u, c⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    unfold base.Small.Insts.Large_engineBaseBaseU32.decode_loop0_loop0.body
    have := Take.usize_max W
    have := b.property
    split
    · have hu : u.val < bits.val := by scalar_tac
      step as ⟨y, hy⟩
      step as ⟨y1, hy1⟩
      step as ⟨y2, hy2⟩
      step as ⟨x1, hx1⟩
      step as ⟨u1, hu1⟩
      step as ⟨c1, hc1⟩
      refine ⟨by omega, by omega, ?_, by omega⟩
      have hy8 : y.val < 2 ^ 8 := y.hBounds
      have e1 : y1.val = y.val := by rw [hy1]; simp
      rw [e1, raise (by omega) (by omega)] at hy2
      rw [hx1, Scalar.or_high (k := u.val) (by rw [h3]; exact Nat.mod_lt _ (by positivity)) hy2, hu1, pow_add, Nat.mod_mul, h3, hy,
        Take.byte_digit, h2, pow_add, ← Nat.div_div_eq_div_mul, mul_comm]
    · step*
  · exact ⟨by dsimp only; omega, e, h⟩
theorem taken {n bits u : ℕ} {x : U128} {m : U64} (hb : bits ≤ 64) (hu : bits ≤ u) (hx : x.val = n % 2 ^ u) (hm : m.val = 2 ^ bits - 1) :
    (UScalar.cast .U64 x &&& m).val = n % 2 ^ bits := by
  rw [Scalar.and_low hm, UScalar.cast_val_eq, mod_mod _ (by simpa using hb), hx, mod_mod _ hu]
theorem kept (n i : ℕ) {bits u : ℕ} (hu : bits ≤ u) : (n / 2 ^ (bits * i) % 2 ^ u) >>> bits = n / 2 ^ (bits * (i + 1)) % 2 ^ (u - bits) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hu
  rw [Nat.shiftRight_eq_div_pow, pow_add, Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, ← pow_add, mul_add, mul_one, Nat.add_sub_cancel_left]
theorem spent (b : List U8) {k u : ℕ} (h : 8 * b.length = k + u) :
    number (bytes b) / 2 ^ k % 2 ^ u = 0 ↔ number (bytes b) < 2 ^ k := by
  have := Take.number_lt' b
  rw [h, pow_add] at this
  rw [Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul this), Nat.div_eq_zero_iff]; simp

/-! ## Writing -/
/-- The first k values as one number. -/
def packed (w : ℕ) (f : ℕ → ℕ) (k : ℕ) : ℕ := Nat.ofDigits (2 ^ w) ((List.range k).map fun i => f i % 2 ^ w)
theorem packed_succ (w f k) : packed w f (k + 1) = packed w f k + 2 ^ (w * k) * (f k % 2 ^ w) := by
  simp [packed, List.range_succ, Nat.ofDigits_append, pow_mul]
theorem packed_lt (w f k) : packed w f k < 2 ^ (w * k) := by
  simpa [packed] using Put.ofDigits_lt (w := w) (l := (List.range k).map fun i => f i % 2 ^ w) fun x hx => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx; exact Nat.mod_lt _ (by positivity)
theorem pack_eq (w f k) : pack w ((List.range k).map fun i => f i % 2 ^ w) = le ((w * k + 7) / 8) (packed w f k) := by
  simp [pack, packed, mul_comm]
/-- The bytes after base are the m low bytes of n, the word holds the rest, and m bytes with the bits left make T bits. -/
def Pending (base : Common.Bytes) (n T : ℕ) (s : alloc.vec.Vec U8 × U128 × Usize) : Prop :=
  ∃ m, bytes s.1.val = base ++ le m n ∧ s.2.1.val = n / 256 ^ m ∧ 8 * m + s.2.2.val = T
theorem low_byte (x : U128) : (UScalar.cast .U8 x).val = x.val % 256 := by rw [UScalar.cast_val_eq]; rfl
theorem Pending.add {base n T o v w} {x y : U128} {k k' : Usize} (h : Pending base n T (o, x, k)) (hk : k.val < 8) (hn : n < 2 ^ T)
    (hv : v < 2 ^ 64) (hy : y.val = v <<< k.val % U128.size) (hk' : k'.val = k.val + w) :
    Pending base (n + 2 ^ T * v) (T + w) (o, x ||| y, k') := by
  obtain ⟨m, h1, h2, rfl⟩ := h
  dsimp only at h1 h2 hn ⊢
  rw [raise hv (by omega)] at hy
  rw [pow_add, pow_mul] at hn ⊢
  rw [mul_assoc]
  refine ⟨m, by rw [h1]; exact congrArg _ (Put.le_high ..).symm, ?_, by dsimp only; omega⟩
  show (x ||| y).val = (n + 256 ^ m * _) / _
  rw [Nat.add_mul_div_left _ _ (by positivity), Scalar.or_high (by rw [h2]; exact Nat.div_lt_of_lt_mul hn) hy, h2, mul_comm]
theorem flush_spec (W : Words64) {b n T} (out : alloc.vec.Vec U8) (held : U128) (left : Usize) (hb : b.length + T / 8 < 2 ^ 63)
    (h : Pending b n T (out, held, left)) :
    base.Small.Insts.Large_engineBaseBaseU32.encode_loop0_loop0 out held left ⦃ r => Pending b n T r ∧ r.2.2.val < 8 ⦄ := by
  have M := Take.usize_max W
  unfold base.Small.Insts.Large_engineBaseBaseU32.encode_loop0_loop0
  refine loop.spec_decr_nat (fun s => s.2.2.val) (Pending b n T) _ _ _ ?_ h
  rintro ⟨o, x, k⟩ ⟨m, h1, h2, h3⟩
  dsimp only at h1 h2 h3
  have hl : o.val.length = b.length + m := by simpa using congrArg List.length h1
  simp only [base.Small.Insts.Large_engineBaseBaseU32.encode_loop0_loop0.body]
  split
  · rename_i c
    have c : 8 ≤ k.val := by scalar_tac
    step as ⟨i, hi⟩
    step as ⟨o1, ho⟩
    step as ⟨x1, hx⟩
    step as ⟨k1, hk⟩
    refine ⟨⟨m + 1, ?_, ?_, by dsimp only; omega⟩, by omega⟩
    · dsimp only
      rw [ho, bytes_append, h1, Put.le_push m n i (by rw [hi, low_byte, h2]), List.append_assoc]; rfl
    · dsimp only
      rw [hx, h2, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, pow_succ 256]
  · rename_i c
    have c : k.val < 8 := by scalar_tac
    simp only [WP.spec_ok]
    exact ⟨⟨m, h1, h2, h3⟩, c⟩
theorem Pending.last (W : Words64) {b n T o} {x : U128} {k : Usize} (h : Pending b n T (o, x, k)) (hk : k.val < 8) (hb : b.length + T / 8 < 2 ^ 63) :
    (if k > 0#usize then (do let i ← lift (UScalar.cast .U8 x); alloc.vec.Vec.push o i) else ok o) ⦃ r =>
      bytes r.val = b ++ le ((T + 7) / 8) n ⦄ := by
  have M := Take.usize_max W
  obtain ⟨m, h1, h2, rfl⟩ := h
  dsimp only at h1 h2 hb ⊢
  have hl : o.val.length = b.length + m := by simpa using congrArg List.length h1
  split
  · have c : 0 < k.val := by scalar_tac
    step as ⟨i, hi⟩
    step as ⟨o1, ho⟩
    rw [ho, bytes_append, h1, show (8 * m + k.val + 7) / 8 = m + 1 by omega, Put.le_push m _ i (by rw [hi, low_byte, h2]), List.append_assoc]
    rfl
  · have c : k.val = 0 := by scalar_tac
    rw [WP.spec_ok, h1, show (8 * m + k.val + 7) / 8 = m by omega]

/-! ## Drawing -/
theorem read_part (f : Tape) (p : ℕ) {n a m : ℕ} (h : a + m ≤ n) : ((read f p n).drop a).take m = read f (p + a) m :=
  List.ext_getElem (by simp [Mldsa.read]; omega) fun i _ _ => by simp [Mldsa.read, add_assoc]
/-- Eight bytes from place a on, cut to w bits that lie in the first m of them. -/
theorem drawn {f : Tape} {p n a z m w : ℕ} {l s : List U8} (hs : bytes s = read f p n) (hl : n ≤ l.length) (ha : a + m ≤ n) (hz : z = a + 8)
    (hm : m ≤ 8) (hw : w ≤ 8 * m) : number (bytes (List.slice a z (l.setSlice! 0 s))) % 2 ^ w = number (read f (p + a) m) % 2 ^ w := by
  have hn : s.length = n := by simpa [Mldsa.read] using congrArg List.length hs
  rw [← mod_mod _ hw, pow_mul, show 2 ^ 8 = 256 by norm_num, ← Take.number_take, List.slice, bytes_take, List.take_take, min_eq_left (by omega),
    bytes_drop, ← read_part f p ha, ← hs, List.setSlice!]
  simp only [List.take_zero, List.nil_append, Nat.sub_zero, min_eq_left (hn ▸ hl), List.take_length, bytes_append]
  rw [List.drop_append_of_le_length (by simp; omega), List.take_append_of_le_length (by simp; omega)]

/-! ## Scalars modulo 2^64 -/
structure Plain (ρ : Ring) : Prop where
  pub : pub ρ = 2 ^ UScalarTy.U64.numBits
  iff : ∀ a x, IsScalar ρ a x ↔ (a.val : ZMod (LargeEngine.pub ρ)) = x
theorem plainSmall : Plain .Small := ⟨rfl, fun a x => by simp [IsScalar, Good, scalar]⟩
theorem plainWide : Plain .Wide := ⟨rfl, fun a x => by simp [IsScalar, Good, scalar]⟩
namespace Plain
variable {ρ : Ring} (P : Plain ρ) {a b : U64} {x y : ℤ}
include P
theorem add (ha : IsScalar ρ a x) (hb : IsScalar ρ b y) : IsScalar ρ (UScalar.wrapping_add a b) (x + y) := by
  rw [P.iff] at *; rw [mod_add P.pub, ha, hb, Int.cast_add]
theorem mul (ha : IsScalar ρ a x) (hb : IsScalar ρ b y) : IsScalar ρ (UScalar.wrapping_mul a b) (x * y) := by
  rw [P.iff] at *; rw [mod_mul P.pub, ha, hb, Int.cast_mul]
theorem neg (ha : IsScalar ρ a x) : core.num.U64.wrapping_neg a ⦃ r => IsScalar ρ r (-x) ⦄ := by
  step as ⟨r, hr⟩
  have e : 2 ^ 64 = LargeEngine.pub ρ := P.pub.symm
  rw [P.iff] at *
  rw [hr, e, ZMod.natCast_mod, Nat.cast_sub (e ▸ a.hBounds.le), ZMod.natCast_self, ha, Int.cast_neg, zero_sub]
theorem odd (ha : IsScalar ρ a x) : IsUnit (x : ZMod (LargeEngine.pub ρ)) ↔ Odd a.val := by
  rw [P.iff] at ha
  rw [← ha, ZMod.isUnit_iff_coprime, P.pub, Nat.coprime_pow_right_iff (by decide), Nat.coprime_two_right]
theorem unit (ha : IsScalar ρ a x) : (do let i ← lift (a &&& 1#u64); ok (decide (i = 1#u64))) ⦃ r =>
    (r = true ↔ IsUnit (x : ZMod (LargeEngine.pub ρ))) ⦄ := by
  rw [lift, bind_tc_ok, spec_ok, P.odd ha, decide_eq_true_iff, UScalar.eq_equiv, Scalar.and_low (k := 1) rfl, Nat.odd_iff]; rfl
theorem inverse (hq : ρ ≠ .Q) (ha : IsScalar ρ a x) : base.odd_inverse a ⦃ r => ∃ y, IsScalar ρ r y ∧
    (ρ = .Q ∨ IsUnit (x : ZMod (LargeEngine.pub ρ)) → (y : ZMod (LargeEngine.pub ρ)) = Ring.inverse (x : ZMod (LargeEngine.pub ρ))) ⦄ := by
  refine spec_mono (Numbers.odd_inverse_spec a) fun r hr => ⟨r.val, (P.iff ..).2 (by simp), fun h => ?_⟩
  have u := h.resolve_left hq
  have e : 2 ^ 64 = LargeEngine.pub ρ := P.pub.symm
  have := congrArg (Nat.cast : ℕ → ZMod (LargeEngine.pub ρ)) (hr ((P.odd ha).1 u))
  rw [e, ZMod.natCast_mod, Nat.cast_mul, (P.iff ..).1 ha, Nat.cast_one] at this
  rw [Int.cast_natCast, ← one_mul (r.val : ZMod (LargeEngine.pub ρ)), ← Ring.inverse_mul_cancel _ u, mul_assoc, this, mul_one]
theorem one : IsScalar ρ 1#u64 1 := (P.iff ..).2 (by simp)
end Plain

end Refine.LargeEngine.Proof.OnWords
