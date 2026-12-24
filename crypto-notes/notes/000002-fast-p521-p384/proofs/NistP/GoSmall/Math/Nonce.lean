import NistP.Protocol.SignExec
import NistP.Protocol.Ecdsa
/-! # Digests, and nonce.go on a model

A state of the hash function stands for the bytes that it has been given. -/
namespace NistP.GoSmall
open Exec Exec.Rfc6979 Hash

/-- The number that `leftmost` computes. -/
def leftmost (c : Params) (b : Bytes) : ℕ :=
  let b := b.take c.bytes
  beNat b >>> (8 * b.length - c.bits)

/-- STATUS: `leftmost` is `bits2int`. -/
theorem leftmost_eq {c : Params} (h : c.bits ≤ 8 * c.bytes) (b : Bytes) : leftmost c b = bits2int c b := by
  unfold leftmost bits2int
  by_cases l : b.length ≤ c.bytes
  · simp [List.take_of_length_le l]
  have e := beNat_append (b.take c.bytes) (b.drop c.bytes)
  have lt := beNat_lt (b.drop c.bytes)
  rw [List.take_append_drop] at e
  rw [show 256 = 2 ^ 8 from rfl, ← pow_mul] at e lt
  simp only [List.length_take, List.length_drop, Nat.min_eq_left (Nat.le_of_not_le l)] at e lt ⊢
  rw [e, show 8 * b.length - c.bits = 8 * (b.length - c.bytes) + (8 * c.bytes - c.bits) by omega, Nat.shiftRight_add]
  congr 1
  rw [Nat.shiftRight_eq_div_pow, mul_comm, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt lt, add_zero]

/-- STATUS: `bits2int` is below `2 n`, so one subtraction reduces it. -/
theorem bits2int_lt (C : Curve) (b : Bytes) : bits2int C.toParams b < 2 * C.n := by
  have := (bits2int_spec C.toParams b).1
  have := C.n_lower; have := C.bits_large
  have : 2 ^ C.bits = 2 * 2 ^ (C.bits - 1) := by rw [← pow_succ']; congr 1; omega
  omega

/-- STATUS: the candidate of `generateKey` is the low `bits` bits of the random bytes. -/
theorem masked {c : Params} (hc : c = params384 ∨ c = params521) (b : UInt8) {d : Bytes} (hd : d.length + 1 = c.bytes) :
    beNat ((b &&& 0xff >>> UInt8.ofNat (8 * c.bytes - c.bits)) :: d) = beNat (b :: d) % 2 ^ c.bits := by
  have lt := beNat_lt d
  have lb := b.toNat_lt
  rw [beNat_cons, beNat_cons]
  rcases hc with rfl | rfl
  · obtain e : d.length = 47 := by simpa [params384] using hd
    have : (b &&& 0xff >>> UInt8.ofNat (8 * 48 - 384)).toNat = b.toNat := by
      rw [UInt8.toNat_and]; exact (Nat.and_two_pow_sub_one_eq_mod _ 8).trans (Nat.mod_eq_of_lt lb)
    simp only [params384, this, e] at lt ⊢; omega
  · obtain e : d.length = 65 := by simpa [params521] using hd
    have : (b &&& 0xff >>> UInt8.ofNat (8 * 66 - 521)).toNat = b.toNat % 2 := by
      rw [UInt8.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 1
    simp only [params521, this, e] at lt ⊢; omega

variable (H : Bytes → Bytes) (hlen : ℕ)

/-- `setKey`, for the 64 bytes of `k`. -/
def setKey (k : Bytes) : Bytes × Bytes :=
  ((k ++ zeros (128 - k.length)).map (· ^^^ 0x36), (k ++ zeros (128 - k.length)).map (· ^^^ 0x5c))

def mac (pads : Bytes × Bytes) (a b : Bytes) : Bytes := H (pads.2 ++ H (pads.1 ++ a ++ b))

/-- The array `k` after a sum was written to it. -/
def keyOf (sum : Bytes) : Bytes := sum ++ zeros (64 - hlen)

/-- The last loop: while fewer than `size` bytes are there.  With empty hash values it would not end. -/
def fill (pads : Bytes × Bytes) (size : ℕ) (v t : Bytes) : Bytes :=
  if t.length < size ∧ mac H pads v [] ≠ [] then fill pads size (mac H pads v []) (t ++ mac H pads v []) else t
termination_by size - t.length
decreasing_by rename_i h; have := List.length_pos_iff.2 h.2; simp only [List.length_append]; omega

def nonce (c : Params) (x : Bytes) (e : ℕ) (further : Bytes) : ℕ :=
  let rest := beBytes c.bytes e ++ further
  let pads := setKey (keyOf hlen (mac H (setKey (zeros 64)) (List.replicate hlen 1) (0 :: x ++ rest)))
  let v := mac H pads (List.replicate hlen 1) []
  let pads := setKey (keyOf hlen (mac H pads v (1 :: x ++ rest)))
  let v := mac H pads v []
  leftmost c ((fill H pads c.bytes v []).take c.bytes)

variable {H hlen}

theorem mac_eq {k : Bytes} (hk : k.length = hlen) (h : hlen ≤ 64) (a b : Bytes) : mac H (setKey (keyOf hlen k)) a b = hmac H 128 k (a ++ b) := by
  have : keyOf hlen k ++ zeros (128 - (keyOf hlen k).length) = k ++ zeros (128 - k.length) := by
    simp only [keyOf, zeros, List.append_assoc, List.replicate_append_replicate, List.length_append, List.length_replicate, hk]
    congr 2; omega
  simp only [mac, setKey, this, hmac, if_neg (show ¬ k.length > 128 by omega), List.append_assoc]

/-- STATUS: the nonce is the first candidate of RFC 6979 with further data as in section 3.6, for SHA-384 on P-384 and SHA-512 on P-521
(here any `H` with results of that length). -/
theorem nonce_eq {c : Params} (hc : c = params384 ∧ hlen = 48 ∨ c = params521 ∧ hlen = 64) (hH : ∀ m, (H m).length = hlen) (d : ℕ) (h further : Bytes) :
    nonce H hlen c (beBytes c.bytes d) (bits2int c h % c.n) further =
      let s := initWith c (hmac H 128) hlen d h further
      bits2int c (draw (hmac H 128) s.K ((c.bits + 8 * hlen - 1) / (8 * hlen)) s.V).1 := by
  have l64 : hlen ≤ 64 := by omega
  have hm (p a b) : (mac H p a b).length = hlen := hH _
  have ne (p a b) : mac H p a b ≠ [] := fun e => by have := hm p a b; rw [e] at this; simp at this; omega
  have first (a b : Bytes) : mac H (setKey (zeros 64)) a b = hmac H 128 (zeros hlen) (a ++ b) := by
    rw [← mac_eq (length_zeros hlen) l64, show keyOf hlen (zeros hlen) = zeros 64 by simp only [keyOf, zeros, List.replicate_append_replicate]; congr 1; omega]
  have hh (k m) : (hmac H 128 k m).length = hlen := hH _
  have lm (b : Bytes) : leftmost c (b.take c.bytes) = bits2int c b := by
    rw [← leftmost_eq (by rcases hc with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide), leftmost, leftmost, List.take_take, min_self]
  simp only [nonce, first, mac_eq (hh _ _) l64, lm, initWith, update, List.append_nil, List.append_assoc, List.cons_append, List.nil_append]
  generalize hK : hmac H 128 (hmac H 128 (zeros hlen) _) (hmac .. ++ _) = K
  have hK' : K.length = hlen := hK ▸ hh _ _
  generalize hmac H 128 K _ = V
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have : fill H (setKey (keyOf 48 K)) 48 V [] = hmac H 128 K V := by
      rw [fill, if_pos (by simp [ne]), fill, if_neg (by simp [hm])]; simp [mac_eq hK' l64]
    simp [params384, this, draw]
  · have : fill H (setKey (keyOf 64 K)) 66 V [] = hmac H 128 K V ++ hmac H 128 K (hmac H 128 K V) := by
      rw [fill, if_pos (by simp [ne]), fill, if_pos (by simp [hm, ne]), fill, if_neg (by simp [hm])]; simp [mac_eq hK' l64]
    simp [params521, this, draw]

end NistP.GoSmall
