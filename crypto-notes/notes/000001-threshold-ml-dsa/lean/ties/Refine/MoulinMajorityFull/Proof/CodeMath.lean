import Refine.MoulinMajorityFull.Proof.StreamXof
/-! # Facts on left_encode and encode

A list of parts is short if each part has fewer than 2^61 bytes, so that its length in bits fits 64 bits. On short
lists encode is injective, and each part can be cut out of the bytes by its place. -/
open MoulinMajority
namespace Refine.MoulinMajorityFull.Code
open Common (Bytes)

def highFirst (d : Bytes) : ℕ := d.foldl (fun x b => x * 256 + b.val) 0
/-- The number of bytes in which left_encode writes x. -/
def digits (x : ℕ) : ℕ := x.log2 / 8 + 1
def leftEncode (x : ℕ) : Bytes := .ofNat 256 (digits x) :: (le (digits x) x).reverse
/-- The bytes of y from place a up to place b. -/
def between (y : Bytes) (a b : ℕ) : Bytes := (y.drop a).take (b - a)
/-- Each part has fewer than 2^61 bytes. -/
def ShortParts (p : List Bytes) : Prop := ∀ s ∈ p, s.length < 2 ^ 61
def one (s : Bytes) : Bytes := leftEncode (8 * s.length) ++ s
/-- The length of the encoding of parts that have these lengths. -/
def total (l : List ℕ) : ℕ := (l.map fun n => 1 + digits (8 * n) + n).sum

@[simp] theorem little_length (m x : ℕ) : (le m x).length = m := Byte.le_length m x
theorem little_succ (m x : ℕ) : le (m + 1) x = .ofNat 256 x :: le m (x / 256) := Byte.le_succ m x
theorem little_take (m k x : ℕ) (h : k ≤ m) : (le m x).take k = le k x := by
  apply List.ext_getElem (by simp [h])
  intro i h1 h2
  simp [le]
theorem digits_size (x : ℕ) : digits x = max 1 ((Nat.size x + 7) / 8) := by
  rcases Nat.eq_zero_or_pos x with rfl | h
  · decide
  · have : Nat.size x = x.log2 + 1 := le_antisymm (Nat.size_le.2 Nat.lt_log2_self) (Nat.lt_size.2 (Nat.log2_self_le h.ne'))
    unfold digits; omega
theorem highFirst_snoc (d : Bytes) (b : Fin 256) : highFirst (d ++ [b]) = highFirst d * 256 + b.val := by simp [highFirst]
theorem highFirst_little (m x : ℕ) : highFirst (le m x).reverse = x % 256 ^ m := by
  induction m generalizing x with
  | zero => simp [le, highFirst, Nat.mod_one]
  | succ m ih =>
    rw [little_succ, List.reverse_cons, highFirst_snoc, ih, pow_succ', Nat.mod_mul]
    simp only [Fin.val_ofNat]
    omega
theorem highFirst_lt (d : Bytes) : highFirst d < 256 ^ d.length := by
  induction d using List.reverseRecOn with
  | nil => simp [highFirst]
  | append_singleton d b ih =>
    rw [highFirst_snoc, List.length_append, List.length_singleton, pow_succ]
    omega
theorem one_le_digits (x : ℕ) : 1 ≤ digits x := Nat.le_add_left ..
theorem lt_digits (x : ℕ) : x < 256 ^ digits x := by
  refine (Nat.lt_size_self x).trans_le ?_
  rw [show 256 = 2 ^ 8 from rfl, ← pow_mul]
  exact Nat.pow_le_pow_right two_pos (by rw [digits_size]; omega)
theorem digits_le {x : ℕ} (h : x < 2 ^ 64) : digits x ≤ 8 := by
  have := Nat.size_le.2 h
  rw [digits_size]; omega
theorem leftEncode_cons (x : ℕ) : leftEncode x = .ofNat 256 (digits x) :: (le (digits x) x).reverse := rfl
@[simp] theorem leftEncode_length (x : ℕ) : (leftEncode x).length = 1 + digits x := by
  rw [leftEncode_cons]; simp [Nat.add_comm]
theorem highFirst_digits (x : ℕ) : highFirst (le (digits x) x).reverse = x := by
  rw [highFirst_little, Nat.mod_eq_of_lt (lt_digits x)]

@[simp] theorem one_length (s : Bytes) : (one s).length = 1 + digits (8 * s.length) + s.length := by simp [one]
@[simp] theorem encode_nil : encode [] = [] := by rw [encode_form]; rfl
theorem encode_cons (s : Bytes) (p : List Bytes) : encode (s :: p) = one s ++ encode p := Byte.encode_cons s p
theorem encode_append (p q : List Bytes) : encode (p ++ q) = encode p ++ encode q := by simp [encode_form]
theorem encode_snoc (p : List Bytes) (s : Bytes) : encode (p ++ [s]) = encode p ++ one s := by
  simp [encode_append, encode_cons]
@[simp] theorem total_nil : total [] = 0 := rfl
theorem total_cons (n : ℕ) (l : List ℕ) : total (n :: l) = 1 + digits (8 * n) + n + total l := by simp [total]
theorem total_append (a b : List ℕ) : total (a ++ b) = total a + total b := by simp [total]
theorem total_take_succ (l : List ℕ) (k : ℕ) (h : k < l.length) :
    total (l.take (k + 1)) = total (l.take k) + (1 + digits (8 * l[k]) + l[k]) := by
  rw [List.take_succ_eq_append_getElem h, total_append, total_cons]; simp
theorem total_take_le (l : List ℕ) (k : ℕ) : total (l.take k) ≤ total l := by
  conv_rhs => rw [← List.take_append_drop k l, total_append]
  omega
theorem encode_length (p : List Bytes) : (encode p).length = total (p.map List.length) := by
  induction p with
  | nil => rw [encode_nil]; rfl
  | cons s p ih => simp [encode_cons, total_cons, ih]
theorem short_nil : ShortParts [] := by simp [ShortParts]
theorem short_cons {s : Bytes} {p : List Bytes} : ShortParts (s :: p) ↔ s.length < 2 ^ 61 ∧ ShortParts p := by simp [ShortParts]
theorem short_append {p q : List Bytes} : ShortParts (p ++ q) ↔ ShortParts p ∧ ShortParts q := by
  simp only [ShortParts, List.mem_append, or_imp, forall_and]
theorem one_inj {a b r r' : Bytes} (ha : a.length < 2 ^ 61) (hb : b.length < 2 ^ 61) (h : one a ++ r = one b ++ r') :
    a = b ∧ r = r' := by
  have da := digits_le (x := 8 * a.length) (by omega)
  have db := digits_le (x := 8 * b.length) (by omega)
  simp only [one, leftEncode_cons, List.cons_append, List.append_assoc, List.cons.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have e : digits (8 * a.length) = digits (8 * b.length) := by
    have := congrArg Fin.val h1
    simp only [Fin.val_ofNat] at this
    omega
  obtain ⟨h3, h4⟩ := List.append_inj h2 (by simp [e])
  have := congrArg highFirst h3
  rw [highFirst_digits, highFirst_digits] at this
  exact List.append_inj h4 (by omega)
theorem one_ne_nil (s r : Bytes) : one s ++ r ≠ [] := by simp [one, leftEncode_cons]
theorem encode_prefix : ∀ {p q : List Bytes} {r : Bytes}, ShortParts p → ShortParts q → encode p ++ r = encode q →
    ∃ q', q = p ++ q' ∧ r = encode q'
  | [], q, _, _, _, h => ⟨q, rfl, by rwa [encode_nil] at h⟩
  | s :: p, [], _, _, _, h => by rw [encode_cons, List.append_assoc, encode_nil] at h; exact (one_ne_nil _ _ h).elim
  | s :: p, b :: q, r, hp, hq, h => by
    rw [encode_cons, encode_cons, List.append_assoc] at h
    obtain ⟨rfl, h1⟩ := one_inj (short_cons.1 hp).1 (short_cons.1 hq).1 h
    obtain ⟨q', rfl, h2⟩ := encode_prefix (short_cons.1 hp).2 (short_cons.1 hq).2 h1
    exact ⟨q', rfl, h2⟩
theorem encode_eq_nil {p : List Bytes} (h : encode p = []) : p = [] := by
  cases p with
  | nil => rfl
  | cons s p => rw [encode_cons] at h; exact (one_ne_nil _ _ h).elim
theorem encode_inj {p q : List Bytes} (hp : ShortParts p) (hq : ShortParts q) (h : encode p = encode q) : p = q := by
  obtain ⟨q', rfl, h1⟩ := encode_prefix (r := []) hp hq (by simpa)
  simp [encode_eq_nil h1.symm]
theorem encode_inj_of_lengths : ∀ {p q : List Bytes}, p.map List.length = q.map List.length → encode p = encode q → p = q
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp at h
  | a :: p, b :: q, h, e => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [encode_cons, one, h.1, List.append_assoc, List.append_cancel_left_eq] at e
    obtain ⟨rfl, e1⟩ := List.append_inj e h.1
    rw [encode_inj_of_lengths h.2 e1]
theorem encode_split (q : List Bytes) (k : ℕ) (h : k < q.length) :
    encode q = encode (q.take k) ++ (one q[k] ++ encode (q.drop (k + 1))) := by
  conv_lhs => rw [← List.take_append_drop k q, encode_append, List.drop_eq_getElem_cons h, encode_cons]
theorem short_of_length {p : List Bytes} (h : (encode p).length < 2 ^ 61) : ShortParts p := by
  induction p with
  | nil => exact short_nil
  | cons s p ih =>
    rw [encode_cons, List.length_append, one_length] at h
    exact short_cons.2 ⟨by omega, ih (by omega)⟩
theorem decodeParts_encode {p : List Bytes} (h : (encode p).length < 2 ^ 64) : decodeParts (encode p) = some p :=
  Byte.decode_encode p (h.trans_le (@Nat.pow_le_pow_right 2 (by decide) 64 2037 (by decide)))

theorem between_length {y : Bytes} {a b : ℕ} (h : b ≤ y.length) : (between y a b).length = b - a := by simp [between]; omega
theorem drop_eq_between (y : Bytes) {a b : ℕ} (h : a ≤ b) : y.drop a = between y a b ++ y.drop b := by
  conv_lhs => rw [← List.take_append_drop (b - a) (y.drop a)]
  rw [List.drop_drop, between]; congr 2; omega
theorem take_eq_between (y : Bytes) {a b : ℕ} (h : a ≤ b) : y.take b = y.take a ++ between y a b := by
  rw [between, ← List.take_add]; congr 1; omega
theorem between_mid (x s z : Bytes) : between (x ++ (s ++ z)) x.length (x.length + s.length) = s := by simp [between]
theorem carve {y : Bytes} {ls : List ℕ} {k n place start stop : ℕ} {p : List Bytes} (hk : k < ls.length) (hn : n = ls[k])
    (hy : y.length = total ls) (h1 : place = total (ls.take k)) (h3 : p.map List.length = ls.take k)
    (h5 : ∀ q, q.map List.length = ls → encode q = y → p = q.take k) (hs : start = place + (1 + digits (8 * n)))
    (he : stop = start + n) : stop = total (ls.take (k + 1)) ∧ (p ++ [between y start stop]).map List.length = ls.take (k + 1) ∧
    (y.take place = encode p ∧ between y place start = leftEncode (8 * n) ↔ y.take stop = encode (p ++ [between y start stop])) ∧
    ∀ q, q.map List.length = ls → encode q = y → p ++ [between y start stop] = q.take (k + 1) := by
  have t1 := total_take_succ ls k hk
  have t2 := total_take_le ls (k + 1)
  rw [← hn] at t1
  have l1 : (between y start stop).length = n := by rw [between_length (by omega)]; omega
  have lp : (encode p).length = place := by rw [encode_length, h3, h1]
  refine ⟨by omega, by rw [List.map_append, h3, List.take_succ_eq_append_getElem hk, ← hn]; simp [l1], ?_, fun q hq eq => ?_⟩
  · rw [encode_snoc, one, l1, take_eq_between y (show start ≤ stop by omega), take_eq_between y (show place ≤ start by omega),
      ← List.append_assoc, List.append_cancel_right_eq]
    exact ⟨fun h => by rw [h.1, h.2], fun h => List.append_inj h (by rw [lp, List.length_take]; omega)⟩
  · have hq' : k < q.length := by rw [← List.length_map List.length, hq]; exact hk
    have lq : q[k].length = n := by subst hq; simpa using hn.symm
    have := between_mid (encode (q.take k) ++ leftEncode (8 * q[k].length)) q[k] (encode (q.drop (k + 1)))
    rw [List.append_assoc, ← List.append_assoc _ q[k], ← one, ← encode_split q k hq', eq, List.length_append,
      leftEncode_length, ← h5 q hq eq, lp, lq, ← hs, ← he] at this
    rw [List.take_succ_eq_append_getElem hq', ← h5 q hq eq, this]
end Refine.MoulinMajorityFull.Code
