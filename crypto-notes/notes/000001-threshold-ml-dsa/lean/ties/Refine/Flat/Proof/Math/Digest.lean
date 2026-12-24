import Refine.Flat.Proof.Held
import Refine.Flat.Proof.Math.Ext
import Refine.Aggregate.Proof.FramesBytes
import Aggregate.Flat.Statement.Digest
import Aggregate.Registered.Statement
/-! # The sums on the digest, for one ciphertext or two -/
noncomputable section
namespace Refine.Flat
open Finset Aggregate.Iop Tape
open Aggregate.Flat (Ext eqR Digested coefficient p)
open Aggregate.Registered (cutOf shownOf)
variable {G : Type} [CommRing G] [Algebra (ZMod p) G] (B : Ext G)

/-- The shown digest of a class of 2^n slots, at the point ρ. -/
def shownSum (n : ℕ) (rounded : Bool) (ct : List Word) (ρ : G) : G :=
  ∑ ci ∈ range (2 ^ (cutOf n).lc), B.x ^ (2 * ci) * ∑ v ∈ range 4096,
    ρ ^ v * (algebraMap _ G (shownOf n rounded ct ci 0 v) + B.x * algebraMap _ G (shownOf n rounded ct ci 1 v))
/-- The weight that spreads a sum over the ciphertexts. -/
def cipherSum (n : ℕ) (yg : ℕ → G) : G :=
  ∑ ci ∈ range (2 ^ (cutOf n).lc), eqR (cutOf n).lc (fun k => yg (4 + k)) ci * B.x ^ (2 * ci)
/-- The part of the error digits, where w weighs the slots after those of the signers. -/
def errorSum (n : ℕ) (rounded : Bool) (w yu yg : ℕ → G) (ρ : G) : G :=
  (∑ u ∈ range 256, eqR 8 yu u * ρ ^ (16 * u)) * ∑ f ∈ range (cutOf n).errors, if rounded then
    w (f / (cutOf n).fr) * eqR (4 + (cutOf n).lc) yg (f % (cutOf n).fr) * ((cutOf n).dropped f).2 *
      B.x ^ (((cutOf n).dropped f).1.val + 2 * (cutOf n).cipher f) * ρ ^ (f % 16) else 0

theorem cut_small {n : ℕ} (h : n ≤ 10) : (cutOf n).lc = 0 ∧ (cutOf n).es = 10 := by simp [cutOf, h]
theorem shownOf_one {n : ℕ} (hn : n ≤ 10) (r : Bool) (ct : List Word) (h : Fin 2) (v : ℕ) :
    shownOf n r ct 0 h v = coefficient r ct h v := by
  cases r <;> fin_cases h <;> simp [shownOf, coefficient, Aggregate.Registered.dropped, hn]
theorem shownSum_one {S : Digested} {ct : List Word} (hn : S.n ≤ 10) (h : S.shown = coefficient S.rounded ct) (ρ : G) :
    shownSum B S.n S.rounded ct ρ = shownAt B S ρ := by
  simp only [shownSum, shownAt, (cut_small hn).1, pow_zero, range_one, sum_singleton, mul_zero, one_mul, shownOf_one hn, h]
theorem cipherSum_one {n : ℕ} (hn : n ≤ 10) (yg : ℕ → G) : cipherSum B n yg = 1 := by
  simp only [cipherSum, (cut_small hn).1, pow_zero, range_one, sum_singleton, mul_zero, mul_one, eqR_zero]
/-- The slots after those of the signers give the error digits, with a minus sign. -/
theorem errorSum_one {F : Type} {S : Digested} (hn : S.n ≤ 10) (hs : S.slots ≤ 2 ^ S.n) (x : Points F G) :
    ∑ j ∈ range (2 ^ S.n - S.s), ∑ u ∈ range 256, ∑ g ∈ range 16,
      eqR S.n x.ys (S.s + j) * eqR 8 x.yu u * eqR 4 x.yg g * S.factor B x.rho' (S.s + j) u g =
    -errorSum B S.n S.rounded (fun i => eqR S.n x.ys (S.s + i)) x.yu x.yg x.rho' := by
  have hf : ∀ j u g, S.factor B x.rho' (S.s + j) u g = if S.rounded ∧ g < 14 ∧ 14 * j + g < 128 then
      -(((Aggregate.Flat.dropped (14 * j + g)).2 : G) * B.x ^ (Aggregate.Flat.dropped (14 * j + g)).1.val *
        x.rho' ^ (16 * u + (14 * j + g) % 16)) else 0 := fun j u g => by
    rw [Digested.factor, if_neg (by omega), Nat.add_sub_cancel_left]
  simp only [hf, errorSum]
  cases hr : S.rounded
  · simp
  have hJ : 10 ≤ 2 ^ S.n - S.s := by
    rw [Digested.slots, hr, if_pos rfl] at hs; omega
  have hc : cutOf S.n = ⟨0, 7, 14, 10,
      [(0, 1), (0, 2 ^ 7), (0, 4000), (1, 1), (1, 2 ^ 7), (1, 2 ^ 14), (1, 2 ^ 21), (1, 65523616)]⟩ := if_pos hn
  have he : (cutOf S.n).errors = 128 := by rw [hc]; rfl
  have hd : ∀ f < 128, (cutOf S.n).dropped f = Aggregate.Flat.dropped f ∧ (cutOf S.n).cipher f = 0 := by
    rw [hc]; decide
  rw [he, sum_comm, sum_mul, ← sum_neg_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_sum, ← sum_neg_distrib, ← sum_product']
  simp only [true_and, if_true, mul_ite, mul_zero]
  rw [← sum_filter]
  refine sum_nbij' (fun q => 14 * q.1 + q.2) (fun f => (f / 14, f % 14)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨j, g⟩ h; simp only [mem_filter, mem_range] at h ⊢; omega
  · intro f h; simp only [mem_filter, mem_product, mem_range] at h ⊢; omega
  · rintro ⟨j, g⟩ h; simp only [mem_filter] at h; ext <;> dsimp only <;> omega
  · intro f _; dsimp only; omega
  · rintro ⟨j, g⟩ h
    simp only [mem_filter] at h
    have e1 : (14 * j + g) / 14 = j := by omega
    have e2 : (14 * j + g) % 14 = g := by omega
    dsimp only
    rw [(hd _ h.2.2).1, (hd _ h.2.2).2, hc]
    dsimp only
    rw [e1, e2, pow_add]
    simp only [mul_zero, add_zero]
    ring
theorem power_prod (n : ℕ) (y : ℕ → G) (b : G) :
    ∏ k ∈ range n, (1 - y k + y k * b ^ 2 ^ k) = ∑ u ∈ range (2 ^ n), eqR n y u * b ^ u := by
  induction n with
  | zero => simp [eqR_zero]
  | succ n ih =>
    rw [prod_range_succ, ih, pow_succ 2 n, mul_two, sum_range_add, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun u hu => ?_
    rw [eqR_low _ (mem_range.1 hu), eqR_high _ (mem_range.1 hu), pow_add]
    ring

/-! ## Fields of bits -/

open Aggregate.Reader (wordsOf) in
/-- Words of eight bytes give the number that the bytes give. -/
theorem ofDigits_words : ∀ (k : ℕ) (l : List (Fin 256)), l.length ≤ k →
    Nat.ofDigits (2 ^ 64) ((wordsOf l).map Fin.val) = Nat.ofDigits 256 (l.map Fin.val) := by
  intro k
  induction k with
  | zero => intro l h; obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 h); simp [wordsOf, MessageClaim.chunks8]
  | succ k ih =>
    rintro (_ | ⟨b, l⟩) h
    · simp [wordsOf, MessageClaim.chunks8]
    have := ih ((b :: l).drop 8) (by simp only [List.length_drop, List.length_cons] at h ⊢; omega)
    have hl := Refine.Aggregate.ofLe_lt ((b :: l).take 8)
    have h8 : 256 ^ ((b :: l).take 8).length ≤ 256 ^ 8 := Nat.pow_le_pow_right (by norm_num) (by simp)
    rw [wordsOf] at this ⊢
    rw [MessageClaim.chunks8, List.map_cons, List.map_cons, Nat.ofDigits_cons, this, MessageClaim.leWord,
      Refine.Aggregate.sum_ofLe]
    conv_rhs => rw [← List.take_append_drop 8 (b :: l), List.map_append, Nat.ofDigits_append]
    rw [BitVec.val_toFin, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Refine.Aggregate.ofLe, List.length_map]
    congr 1
    by_cases c : 8 ≤ (b :: l).length
    · rw [List.length_take, min_eq_left c]; norm_num
    · rw [List.drop_eq_nil_of_le (by omega)]; simp
theorem mod_succ_byte (N a i : ℕ) :
    N / 256 ^ a % 256 ^ (i + 1) = N / 256 ^ a % 256 ^ i + N / 256 ^ (a + i) % 256 * 2 ^ (8 * i) := by
  rw [Nat.mod_pow_succ, Nat.div_div_eq_div_mul, ← pow_add, pow_mul, mul_comm]; norm_num
theorem field_bits (N a b : ℕ) (hb : b ≤ 41) : N / 256 ^ (a / 8) % 256 ^ 6 / 2 ^ (a % 8) % 2 ^ b = N / 2 ^ a % 2 ^ b := by
  have h8 : a % 8 < 8 := Nat.mod_lt _ (by norm_num)
  have e : N / 2 ^ a = N / 256 ^ (a / 8) / 2 ^ (a % 8) := by
    rw [Nat.div_div_eq_div_mul, show (256 : ℕ) = 2 ^ 8 from rfl, ← pow_mul, ← pow_add, Nat.div_add_mod]
  rw [e, show (256 : ℕ) ^ 6 = 2 ^ (a % 8) * 2 ^ (48 - a % 8) by rw [← pow_add, Nat.add_sub_cancel' (by omega)]; norm_num,
    Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega))]
/-- Horner's rule from the top: the last j terms of a sum of n. -/
def horner (n : ℕ) (c : ℕ → G) (ρ : G) (j : ℕ) : G := ∑ t ∈ range j, ρ ^ t * c (n - j + t)
omit [Algebra (ZMod p) G] in
theorem horner_succ {n j : ℕ} (h : j < n) (c : ℕ → G) (ρ : G) :
    horner n c ρ (j + 1) = horner n c ρ j * ρ + c (n - 1 - j) := by
  rw [horner, horner, sum_range_succ', sum_mul, pow_zero, one_mul, add_zero, show n - (j + 1) = n - 1 - j by omega]
  congr 1
  refine sum_congr rfl fun t _ => ?_
  rw [show n - 1 - j + (t + 1) = n - j + t by omega]; ring

end Refine.Flat
