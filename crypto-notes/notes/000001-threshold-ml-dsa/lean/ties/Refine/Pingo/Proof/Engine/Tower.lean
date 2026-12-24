import Refine.Pingo.Proof.Engine.Defs
import Refine.Pingo.Proof.Wire.Bits
/-! # The two fields -/
noncomputable section
namespace Refine.Pingo.Eng
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Engine (Bit Triple up)
open Finset (range)
open pingo.engine
variable (τ : Tower)

theorem two_eq : (2 : τ.E) = 0 := CharTwo.two_eq_zero
theorem bitE_xor (x y i : ℕ) : bitE τ (x ^^^ y) i = bitE τ x i + bitE τ y i := by
  unfold bitE; rw [Nat.testBit_xor]
  cases x.testBit i <;> cases y.testBit i <;> simp [CharTwo.add_self_eq_zero]
theorem bitE_and (x y i : ℕ) : bitE τ (x &&& y) i = bitE τ x i * bitE τ y i := by
  unfold bitE; rw [Nat.testBit_and]
  cases x.testBit i <;> cases y.testBit i <;> simp
theorem bitE_up (x i : ℕ) : up τ.E ((x.testBit i).toNat : Bit) = bitE τ x i := by
  unfold bitE; cases x.testBit i <;> simp
theorem bitE_zero (i : ℕ) : bitE τ 0 i = 0 := by simp [bitE]
theorem plane_xor (x y : ℕ) : plane τ (x ^^^ y) = plane τ x + plane τ y := by
  simp only [plane, bitE_xor, add_mul, Finset.sum_add_distrib]
theorem byte_xor (x y : ℕ) : τ.byte (x ^^^ y) = τ.byte x + τ.byte y := by
  show ∑ c ∈ range 8, bitE τ (x ^^^ y) c * _ = ∑ c ∈ range 8, bitE τ x c * _ + ∑ c ∈ range 8, bitE τ y c * _
  simp only [bitE_xor, add_mul, Finset.sum_add_distrib]
theorem sum_range_mul {M : Type} [AddCommMonoid M] (f : ℕ → M) (m n : ℕ) :
    ∑ i ∈ range (n * m), f i = ∑ c ∈ range m, ∑ a ∈ range n, f (n * c + a) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]
theorem valueOf_planes (n : ℕ) : valueOf τ.z τ.Z n = planes τ fun c => n / 2 ^ (32 * c) % 2 ^ 32 := by
  rw [valueOf, show 256 = 32 * 8 from rfl, sum_range_mul, planes]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [plane, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha : a < 32 := Finset.mem_range.1 ha
  rw [show (32 * c + a) / 32 = c by omega, show (32 * c + a) % 32 = a by omega, bitE, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
    decide_eq_true ha, Bool.true_and, Nat.add_comm a]
  ring
theorem planes_congr {p q : ℕ → ℕ} (h : ∀ c < 8, p c = q c) : planes τ p = planes τ q :=
  Finset.sum_congr rfl fun c hc => by rw [h c (Finset.mem_range.1 hc)]
/-- Eight planes as one number. -/
def pack (p : ℕ → ℕ) : ℕ := p 0 + 2 ^ 32 * (p 1 + 2 ^ 32 * (p 2 + 2 ^ 32 * (p 3 + 2 ^ 32 * (p 4 + 2 ^ 32 * (p 5 + 2 ^ 32 * (p 6 + 2 ^ 32 * p 7))))))
theorem pack_lt {p : ℕ → ℕ} (hp : ∀ c < 8, p c < 2 ^ 32) : pack p < 2 ^ 256 := by
  have := hp 0; have := hp 1; have := hp 2; have := hp 3; have := hp 4; have := hp 5; have := hp 6; have := hp 7
  unfold pack; omega
theorem pack_get {p : ℕ → ℕ} (hp : ∀ c < 8, p c < 2 ^ 32) (c : ℕ) (hc : c < 8) : pack p / 2 ^ (32 * c) % 2 ^ 32 = p c := by
  have := hp 0; have := hp 1; have := hp 2; have := hp 3; have := hp 4; have := hp 5; have := hp 6; have := hp 7
  unfold pack; interval_cases c <;> omega
theorem value_pack {p : ℕ → ℕ} (hp : ∀ c < 8, p c < 2 ^ 32) : valueOf τ.z τ.Z (pack p) = planes τ p := by
  rw [valueOf_planes]; exact planes_congr τ (pack_get hp)
theorem planes_inj {p q : ℕ → ℕ} (hp : ∀ c < 8, p c < 2 ^ 32) (hq : ∀ c < 8, q c < 2 ^ 32) (h : planes τ p = planes τ q) : ∀ c < 8, p c = q c := by
  intro c hc
  rw [← value_pack τ hp, ← value_pack τ hq] at h
  rw [← pack_get hp c hc, τ.basis.injOn (pack_lt hp) (pack_lt hq) h, pack_get hq c hc]
theorem plane_bool (b : Bool) : plane τ b.toNat = b.toNat := by
  cases b
  · simp [plane, bitE]
  · rw [plane, Finset.sum_range_succ', Finset.sum_eq_zero fun a _ => by simp [bitE, Nat.testBit_succ]]; simp [bitE]
theorem byte_planes (x : ℕ) : τ.byte x = planes τ fun c => (x.testBit c).toNat :=
  Finset.sum_congr rfl fun c _ => by rw [plane_bool, mul_comm]
theorem toNat_lt (b : Bool) : b.toNat < 2 ^ 32 := by cases b <;> simp
theorem byte_inj {x y : ℕ} (hx : x < 256) (hy : y < 256) (h : τ.byte x = τ.byte y) : x = y := by
  rw [byte_planes, byte_planes] at h
  refine Nat.eq_of_testBit_eq fun c => ?_
  by_cases hc : c < 8
  · have := planes_inj τ (fun _ _ => toNat_lt _) (fun _ _ => toNat_lt _) h c hc
    revert this; cases x.testBit c <;> cases y.testBit c <;> simp
  · have : 2 ^ 8 ≤ 2 ^ c := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]
theorem byte_zero : τ.byte 0 = 0 := by simp [Tower.byte]
theorem byte_two_pow (c : ℕ) (h : c < 8) : τ.byte (2 ^ c) = τ.z ^ c := by
  rw [Tower.byte, Finset.sum_eq_single c (fun d _ hd => by simp [Ne.symm hd]) (fun m => absurd (Finset.mem_range.2 h) m)]
  simp
theorem byte_one : τ.byte 1 = 1 := by simpa using byte_two_pow τ 0 (by norm_num)
theorem byte_mod (x : ℕ) : τ.byte (x % 256) = τ.byte x :=
  Finset.sum_congr rfl fun c hc => by
    rw [show 256 = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, decide_eq_true (Finset.mem_range.1 hc), Bool.true_and]
theorem bit_byte (x : ℕ) : τ.bit (τ.byte x) = x := by
  rw [byte_planes, ← value_pack τ fun _ _ => toNat_lt _, τ.low, ZMod.natCast_eq_natCast_iff', pack, Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp only [h] <;> simp <;> omega
theorem put_length (x : τ.E) : (τ.put x).length = 32 := by simp [Tower.put]
theorem inv_mem (x : τ.E) : Function.invFunOn (valueOf τ.z τ.Z) (Set.Iio (2 ^ 256)) x < 2 ^ 256 ∧
    valueOf τ.z τ.Z (Function.invFunOn (valueOf τ.z τ.Z) (Set.Iio (2 ^ 256)) x) = x := by
  obtain ⟨n, h1, h2⟩ := τ.basis.surjOn (Set.mem_univ x)
  exact Function.invFunOn_pos ⟨n, h1, h2⟩
theorem get_put (x : τ.E) : τ.get (τ.put x) = x := by
  rw [Tower.get, Tower.put, number_le, Nat.mod_eq_of_lt (by simpa using (inv_mem τ x).1), (inv_mem τ x).2]
theorem put_get (b : Bytes) (h : b.length = 32) : τ.put (τ.get b) = b := by
  have l : number b < 2 ^ 256 := by have := number_lt b; rw [h] at this; simpa using this
  rw [Tower.put, Tower.get, τ.basis.injOn (inv_mem τ _).1 l (inv_mem τ _).2, ← h, le_number]
theorem number_xor (a b : Bytes) (h : a.length = b.length) : number (List.zipWith (· ^^^ ·) a b) = number a ^^^ number b := by
  induction a generalizing b with
  | nil => cases b with
    | nil => exact (Nat.xor_self _).symm
    | cons => simp at h
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b =>
      rw [List.zipWith_cons_cons, number_cons, number_cons, number_cons, ih b (by simpa using h), Fin.xor_val_of_two_pow (w := 8)]
      refine Nat.eq_of_testBit_eq fun i => ?_
      have e (u v : ℕ) (hu : u < 2 ^ 8) : (u + 256 * v).testBit i = if i < 8 then u.testBit i else v.testBit (i - 8) := by
        rw [Nat.add_comm, show 256 = 2 ^ 8 from rfl, Nat.testBit_two_pow_mul_add _ hu]
      rw [Nat.testBit_xor, e _ _ (Nat.xor_lt_two_pow x.2 y.2), e _ _ x.2, e _ _ y.2]
      split_ifs <;> simp
theorem valueOf_xor (m n : ℕ) : valueOf τ.z τ.Z (m ^^^ n) = valueOf τ.z τ.Z m + valueOf τ.z τ.Z n := by
  show ∑ i ∈ range 256, bitE τ (m ^^^ n) i * _ * _ = ∑ i ∈ range 256, bitE τ m i * _ * _ + ∑ i ∈ range 256, bitE τ n i * _ * _
  simp only [bitE_xor, add_mul, Finset.sum_add_distrib]
theorem get_xor (a b : Bytes) (h : a.length = b.length) : τ.get (List.zipWith (· ^^^ ·) a b) = τ.get a + τ.get b := by
  rw [Tower.get, number_xor a b h, valueOf_xor]; rfl

end Refine.Pingo.Eng
