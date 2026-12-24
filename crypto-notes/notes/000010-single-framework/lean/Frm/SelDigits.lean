import Frm.SelCheck
import Frm.SelVec
import Standards.Rfc8391
/-! The digits with checksum are those of RFC 8554 and RFC 8391. -/
namespace Frm.Vec
open Frm.Pre Standards
open Sha (nat_part nat_append)

/-- Digit i of w bits, counted from the first bit. -/
def digit (X : Standards.Bytes) (i w : Nat) : Nat := natOfBytesBE X / 2 ^ (8 * X.length - w * (i + 1)) % 2 ^ w
theorem byte_eq (X : Standards.Bytes) {k : Nat} (h : k < X.length) : X[k].toNat = natOfBytesBE X / 2 ^ (8 * (X.length - 1 - k)) % 2 ^ 8 := by
  have := nat_part (bitsOfBytesMsb X) (a := 8 * k) (r := 8 * 1) (by simp; omega)
  rw [← bitsOfBytesMsb_drop, ← bitsOfBytesMsb_take, natOfBitsMsb_bitsOfBytesMsb, natOfBitsMsb_bitsOfBytesMsb, length_bitsOfBytesMsb,
    List.drop_eq_getElem_cons h, List.take_succ_cons, List.take_zero, show 8 * X.length - 8 * k - 8 * 1 = 8 * (X.length - 1 - k) by omega] at this
  exact this
theorem digit_eq (X : Standards.Bytes) {i w k s : Nat} (h : k < X.length) (e : w * (i + 1) + s = 8 * (k + 1)) (hs : s + w ≤ 8) :
    X[k].toNat >>> s &&& (2 ^ w - 1) = digit X i w := by
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, byte_eq X h, digit,
    show 8 * X.length - w * (i + 1) = 8 * (X.length - 1 - k) + s by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul,
    show 2 ^ 8 = 2 ^ s * 2 ^ (8 - s) by rw [← Nat.pow_add]; congr 1; omega, Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (by omega))]
theorem nat_app (X Y : Standards.Bytes) : natOfBytesBE (X ++ Y) = natOfBytesBE X * 2 ^ (8 * Y.length) + natOfBytesBE Y := by
  simp only [← natOfBitsMsb_bitsOfBytesMsb, bitsOfBytesMsb_append, nat_append, length_bitsOfBytesMsb]
theorem digit_left (X Y : Standards.Bytes) {i w : Nat} (h : w * (i + 1) ≤ 8 * X.length) : digit (X ++ Y) i w = digit X i w := by
  have := bytes_lt Y
  rw [digit, digit, nat_app, List.length_append, show 8 * (X.length + Y.length) - w * (i + 1) = 8 * Y.length + (8 * X.length - w * (i + 1)) by omega,
    Nat.pow_add, ← Nat.div_div_eq_div_mul, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt (a := natOfBytesBE Y) (by rwa [Nat.pow_mul]), Nat.zero_add]
theorem digit_right (X Y : Standards.Bytes) {i u w : Nat} (e : w * u = 8 * X.length) (h : w * (i + 1) ≤ 8 * Y.length) :
    digit (X ++ Y) (u + i) w = digit Y i w := by
  have : w * (i + 1) = w * i + w := rfl
  rw [digit, digit, nat_app, List.length_append,
    show 8 * (X.length + Y.length) - w * (u + i + 1) = 8 * Y.length - w * (i + 1) by rw [Nat.add_assoc, Nat.mul_add w]; omega]
  obtain ⟨t, ht⟩ : ∃ t, 8 * Y.length - w * (i + 1) = t := ⟨_, rfl⟩
  rw [ht, show 8 * Y.length = w * i + w + t by omega, Nat.pow_add, Nat.pow_add, ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.add_comm,
    Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.add_mul_mod_self_right]
/-- The digits of a number c that is shifted to the top of Y. -/
theorem digit_top {Y : Standards.Bytes} {c i v w s : Nat} (e : natOfBytesBE Y = c * 2 ^ s) (l : 8 * Y.length = v * w + s) (hi : i < v) :
    digit Y i w = c / (2 ^ w) ^ (v - 1 - i) % 2 ^ w := by
  obtain ⟨t, rfl⟩ : ∃ t, v = i + 1 + t := ⟨v - 1 - i, by omega⟩
  rw [digit, e, l, show (i + 1 + t) * w + s - w * (i + 1) = w * t + s by rw [Nat.add_mul, Nat.mul_comm (i + 1), Nat.mul_comm t]; omega,
    Nat.pow_add, Nat.mul_div_mul_right _ _ (Nat.two_pow_pos _), show i + 1 + t - 1 - i = t by omega, Nat.pow_mul]
theorem winternitz_val {u v w b : Nat} (e : w + 1 = b) (a : Fin u → Fin (w + 1)) (i : Fin (u + v)) :
    (winternitz v a i).val = if h : i < u then (a ⟨i, h⟩).val else cksm a / b ^ (v - 1 - (i - u)) % b := by
  subst e; unfold winternitz; split
  · rfl
  · rw [Fin.val_ofNat]; congr 3; omega

section
open Rfc8554 LMOTS
theorem coef_eq (X : Standards.Bytes) (i w : Nat) (h) : (coef X i w h).val = digit X i w := by
  have : w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8 := by simpa using h.1
  simp only [coef, byte, BitVec.toNat_ushiftRight, Nat.and_comm (2 ^ w - 1)]
  exact digit_eq X _ (by rcases this with rfl | rfl | rfl | rfl <;> omega) (by rcases this with rfl | rfl | rfl | rfl <;> omega)

attribute [local instance] ParameterSet.positive
variable [P : ParameterSet]
/-- The digits of the digest. -/
def lmsDigits (S : Vector Byte n) (i : Fin (n * 8 / w)) : Fin (2 ^ w - 1 + 1) :=
  (coef S.toList i w digit_defined).cast (by have := bounds; omega)
theorem lms_sizes : w * (n * 8 / w) = 8 * n ∧ p = n * 8 / w + B.v n w ∧ 16 = B.v n w * w + ls ∧
    n * 8 / w * (2 ^ w - 1) < (2 ^ w - 1 + 1) ^ B.v n w := by
  have ⟨_, _, hw, hp, hl, _⟩ := P.valid
  have : w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8 := by simpa using hw
  have u : B.u n w = n * 8 / w ∧ w * (n * 8 / w) = 8 * n := by simp only [B.u, ceilDiv]; grind
  refine ⟨u.2, by rw [hp, B.p, u.1], by rw [B.ls] at hl; omega, ?_⟩
  rw [Nat.sub_add_cancel (Nat.two_pow_pos _), ← Nat.pow_mul, Nat.mul_comm, ← u.1, Nat.mul_comm w]
  exact Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by omega) (le_ceilDiv_mul _ _))
theorem cksm_eq (S : Vector Byte n) : (Cksm S).toNat = cksm (lmsDigits S) * 2 ^ ls := by
  have ⟨_, _, l, b⟩ := lms_sizes
  have c := Nat.lt_of_le_of_lt (cksm_le (lmsDigits S)) b
  rw [Nat.sub_add_cancel (Nat.two_pow_pos _), ← Nat.pow_mul, Nat.mul_comm w] at c
  have f (L : List (Fin (n * 8 / w))) (z : Nat) : L.foldl (fun (s : BitVec 16) i => s + (2 ^ w - 1) - .ofNat 16 (lmsDigits S i).val) (.ofNat 16 z) =
      .ofNat 16 (z + (L.map fun i => 2 ^ w - 1 - (lmsDigits S i).val).sum) := by
    induction L generalizing z with
    | nil => rfl
    | cons i L ih =>
      rw [List.foldl_cons, List.map_cons, List.sum_cons, ← Nat.add_assoc, ← ih]; congr 1
      have hw := P.valid.2.2.1
      have : w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8 := by simpa using hw
      have g (w d : Nat) (a : w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8) (b : d < 2 ^ w - 1 + 1) :
          BitVec.ofNat 16 z + (2 ^ w - 1) - .ofNat 16 d = .ofNat 16 (z + (2 ^ w - 1 - d)) := by
        rw [show (2 ^ w - 1 : BitVec 16) = .ofNat 16 (2 ^ w - 1) by rcases a with rfl | rfl | rfl | rfl <;> rfl]
        generalize 2 ^ w - 1 = m at *; bv_omega
      exact g _ _ this (Fin.isLt _)
  have : Cksm S = BitVec.ofNat 16 (cksm (lmsDigits S)) <<< ls := by
    rw [cksm, ← Nat.zero_add (List.sum _), ← f]
    simp only [Cksm, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure]; rfl
  have d : cksm (lmsDigits S) * 2 ^ ls < 2 ^ 16 := by rw [l, Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_right c (Nat.two_pow_pos _)
  rw [this, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_mul_mod, Nat.mod_eq_of_lt d]
/-- **The digits are those of RFC 8554.** For each parameter set and digest, v digits hold the checksum, and the digit that
Algorithms 3 and 4b read for chain i is that of winternitz. -/
theorem rfc8554_digits (S : Vector Byte n) : ∃ e : p = n * 8 / w + B.v n w, n * 8 / w * (2 ^ w - 1) < (2 ^ w - 1 + 1) ^ B.v n w ∧
    ∀ i : Fin p, (coef (S ++ u16str (Cksm S).toFin).toList i w digit_defined).val =
      winternitz (B.v n w) (lmsDigits S) (i.cast e) := by
  have ⟨u, e, l, b⟩ := lms_sizes
  refine ⟨e, b, fun i => ?_⟩
  rw [coef_eq, winternitz_val (Nat.sub_add_cancel (Nat.two_pow_pos _)), Vector.toList_append, Fin.val_cast]
  split
  · next h => rw [digit_left _ _ (by rw [Vector.length_toList, ← u]; exact Nat.mul_le_mul_left _ h)]; exact (coef_eq _ _ _ (digit_defined (.inl ⟨by simp, h⟩))).symm
  · next h =>
    have hi : i.val - n * 8 / w < B.v n w := by omega
    have := Nat.mul_le_mul_left w (show i.val - n * 8 / w + 1 ≤ _ from hi)
    conv => lhs; rw [show i.val = n * 8 / w + (i.val - n * 8 / w) by omega]
    rw [digit_right _ _ (by simpa using u) (by rw [Vector.length_toList, Nat.mul_comm w (B.v n w)] at *; omega)]
    refine digit_top ?_ (by simpa using l) hi
    rw [← cksm_eq, u16str, BitVec.ofNatLT_eq_ofNat]; exact (nat_vec 2 _).trans (Nat.mod_eq_of_lt (Cksm S).isLt)
end

open Rfc8554 LMOTS in
/-- For the rows of Table 1: u digits of the digest, v of the checksum and the largest digit w, with u w < (w + 1)^v. -/
theorem _root_.Frm.Pre.winternitz_sizes :
    let l := Table1.map fun P => (P.n * 8 / P.w, P.p - P.n * 8 / P.w, 2 ^ P.w - 1)
    l = [(256, 9, 1), (128, 5, 3), (64, 3, 15), (32, 2, 255)] ∧ ∀ c ∈ l, c.1 * c.2.2 < (c.2.2 + 1) ^ c.2.1 := by decide
/-- **One signature of the instance covers only its own digest.** -/
theorem lms_cover (I : Bytes) {y₁ y : Nat} (h₁ : y₁ < 2 ^ 256) (h : y < 2 ^ 256) : (lms I).Covers y₁ y₁ y ↔ y₁ = y := by
  refine (Lms.cover_one (u := 128) (v := 5) (lms I) (by decide) (a := fun y => lmsDigits (P := Rfc8554.LMOTS.LMOTS_SHA256_N32_W2) (vec 32 y))
    (fun y => funext fun i => Fin.ext ((rfc8554_digits (P := Rfc8554.LMOTS.LMOTS_SHA256_N32_W2) (vec 32 y)).2.2 i)) y₁ y).trans ⟨fun e => ?_, fun e => by rw [e]⟩
  have d (y : Nat) (h : y < 2 ^ 256) (t : Nat) (ht : t < 128) : (lmsDigits (P := Rfc8554.LMOTS.LMOTS_SHA256_N32_W2) (vec 32 y) ⟨127 - t, by show _ < 128; omega⟩).val = y / 4 ^ t % 4 := by
    refine (coef_eq _ _ _ ⟨by decide, by rw [Vector.length_toList]; show (127 - t) * 2 < 8 * 32; omega⟩).trans ?_
    show digit (vec 32 y).toList (127 - t) 2 = _
    rw [digit, nat_vec, Nat.mod_eq_of_lt (a := y) h, Vector.length_toList, show 8 * 32 - 2 * (127 - t + 1) = 2 * t by omega, Nat.pow_mul]
  have a := digits_le (b := 4) (c := y₁) (c' := y) 128 fun t ht => by rw [← d _ h₁ t ht, ← d _ h t ht, e]; exact Nat.le_refl _
  have b := digits_le (b := 4) (c := y) (c' := y₁) 128 fun t ht => by rw [← d _ h₁ t ht, ← d _ h t ht, e]; exact Nat.le_refl _
  rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt h₁] at a b; omega

section
open Rfc8391
theorem base_for (X : Standards.Bytes) (w : Nat) [Winternitz w] {l : Nat} (v : Vector (Fin w) l) (i o t b c : Nat) (h)
    (hb : b < 8 ∧ ∀ h : i - 1 < X.length, b ≠ 0 → t = X[i - 1].toNat) (hv : ∀ j (h : j < l), j < o → v[j].val = digit X j (lg w))
    (j : Nat) (hj : j < l) : (base_w.for X w v i o t b c h)[j].val = digit X j (lg w) := by
  fun_induction base_w.for X w v i o t b c h with
  | case2 v i o t b c h hc => exact hv j hj (by omega)
  | case1 v i o t b c h hc e t' i' b' b'' v' ih =>
    have m : lg w * o + lg w ≤ 8 * X.length := Nat.le_trans (Nat.mul_le_mul_left _ (show o + 1 ≤ l by omega)) h.1
    have k : i' - 1 < X.length := by grind
    have ht : t' = X[i' - 1].toNat := by
      by_cases z : b = 0
      · simp [t', i', z]
      · simp only [t', i', z, dif_neg, if_neg, not_false_eq_true] at k ⊢; exact hb.2 k z
    refine ih ⟨by grind, fun _ _ => ht⟩ fun j hj ho => ?_
    simp only [v', Vector.getElem_set]; split
    · next z =>
      subst z
      refine .trans ?_ (digit_eq X (s := b'') k (by grind) (by grind))
      rw [← ht]; exact congrArg (_ &&& · - 1) (show w = 2 ^ lg w by rcases e with ⟨a, e⟩ | ⟨a, e⟩ <;> rw [e, a])
    · exact hv j hj (by omega)
theorem base_eq (X : Standards.Bytes) (w : Nat) [Winternitz w] (l h) (j : Nat) (hj : j < l) : (base_w X w l h)[j].val = digit X j (lg w) :=
  base_for X w _ _ _ _ _ _ _ ⟨by omega, fun _ z => absurd rfl z⟩ (fun _ _ z => absurd z (Nat.not_lt_zero _)) j hj

variable [P : WOTS]
/-- The digits of the message. -/
def wotsDigits (M : 𝔹 n) (i : Fin (len_1 n w)) : Fin (w - 1 + 1) := .ofNat _ (digit M.toList i (lg w))
/-- **The digits are those of RFC 8391.** For each parameter set of WOTS+ in note 000014 and each message, len_2 digits hold the checksum, and the
digits of Algorithms 5 and 6 are those of winternitz. -/
theorem rfc8391_digits (M : 𝔹 n) : len_1 n w * (w - 1) < (w - 1 + 1) ^ len_2 n w ∧
    ∀ i : Fin len, (baseWithChecksum M)[i].val = winternitz (len_2 n w) (wotsDigits M) i := by
  have e := lg_w w
  have w1 : w - 1 + 1 = 2 ^ lg w := by rcases e with ⟨a, e⟩ | ⟨a, e⟩ <;> rw [e, a]
  have w2 : w - 1 + 1 = w := by omega
  have d (i : Fin (len_1 n w)) : (wotsDigits M i).val = (baseWithChecksum M)[i.val].val := by
    simp only [baseWithChecksum]
    rw [Vector.getElem_append_left i.isLt, base_eq]
    exact Nat.mod_eq_of_lt (w1 ▸ Nat.mod_lt _ (Nat.two_pow_pos _))
  refine ⟨?_, fun i => ?_⟩
  · rw [w1, ← Nat.pow_mul]
    refine Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by omega) ?_)
    rcases e with ⟨_, e⟩ | ⟨_, e⟩ <;> simp only [len_2, e] <;> omega
  rw [winternitz_val w1]; split
  · next h => exact (d ⟨i, h⟩).symm
  · next h =>
    have hi : i.val - len_1 n w < len_2 n w := by have : i.val < len_1 n w + len_2 n w := i.isLt; omega
    have c (msg : Vector (Fin w) (len_1 n w)) (hm : ∀ j : Fin (len_1 n w), (wotsDigits M j).val = msg[j].val) :
        checksum msg = cksm (wotsDigits M) := by
      have f (L : List (Fin (len_1 n w))) (z : Nat) : L.foldl (fun c i => c + w - 1 - msg[i].val) z =
          z + (L.map fun i => w - 1 - (wotsDigits M i).val).sum := by
        induction L generalizing z with
        | nil => rfl
        | cons i L ih => rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, hm]; have := msg[i].isLt; omega
      simpa [checksum, cksm] using f (List.finRange _) 0
    simp only [baseWithChecksum, Fin.getElem_fin] at d ⊢
    rw [Vector.getElem_append_right _ (by omega), base_eq, ← c _ fun j => (d j).trans (by rw [Vector.getElem_append_left j.isLt]; rfl)]
    have r := P.range
    refine digit_top (s := 8 - len_2 n w * lg w % 8) ?_ (by rw [Vector.length_toList, ceilDiv]; omega) hi
    rw [toByte, BitVec.ofNatLT_eq_ofNat, ← Nat.shiftLeft_eq]
    exact (nat_vec _ _).trans (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_eq (checksum_fits _) (Nat.pow_mul ..)))
end

end Frm.Vec
