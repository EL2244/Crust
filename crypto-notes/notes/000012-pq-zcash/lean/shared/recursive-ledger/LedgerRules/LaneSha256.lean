import LedgerRules.LiveCodec
import Forms.Sha256Words
/-! SHA-256 of the transparent pool, and a form on machine words that compiled programs run. -/
namespace LedgerRules.ChainCircuits.TransparentLane
open Standards.Fips180 Agree.Sha2 in
/-- SHA-256 of FIPS 180-4. From `2 ^ 61` bytes on, where the standard ends, the same rule goes on over its compression function. -/
def sha256 (m : Bytes) : Bytes := let M := m.map (·.toBitVec)
  (if h : M.length < 2 ^ 61 then (SHA256.bytes M h).toList else bytes (n := 4) (hash64 SHA256.H0 M).toList).map .ofBitVec
namespace Fast
def shaK : Array UInt32 := #[0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0xfc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x6ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3, 0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]
@[inline] def rr (x n : UInt32) := x >>> n ||| x <<< (32 - n)
def shaRs (w : Array UInt32) : Nat → (a b c d e f g h : UInt32) → Array UInt32
  | 0, a, b, c, d, e, f, g, h => #[a, b, c, d, e, f, g, h]
  | n + 1, a, b, c, d, e, f, g, h => let t := h + (rr e 6 ^^^ rr e 11 ^^^ rr e 25) + (e &&& f ^^^ ~~~e &&& g) + shaK[63 - n]! + w[63 - n]!
    shaRs w n (t + (rr a 2 ^^^ rr a 13 ^^^ rr a 22) + (a &&& b ^^^ a &&& c ^^^ b &&& c)) a b c (d + t) e f g
def shaBlk (s : Array UInt32) (b : Array UInt8) (p : Nat) : Array UInt32 := Id.run do
  let mut w : Array UInt32 := .mkEmpty 64
  for i in [0:16] do let q := p + 4 * i; w := w.push (b[q]!.toUInt32 <<< 24 ||| b[q + 1]!.toUInt32 <<< 16 ||| b[q + 2]!.toUInt32 <<< 8 ||| b[q + 3]!.toUInt32)
  for i in [16:64] do let x := w[i - 15]!; let y := w[i - 2]!; w := w.push (w[i - 16]! + (rr x 7 ^^^ rr x 18 ^^^ x >>> 3) + w[i - 7]! + (rr y 17 ^^^ rr y 19 ^^^ y >>> 10))
  return s.zipWith (· + ·) (shaRs w 64 s[0]! s[1]! s[2]! s[3]! s[4]! s[5]! s[6]! s[7]!)
def shaIV : Array UInt32 := #[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]
/-- from the state s after k bytes -/
def shaFrom (s : Array UInt32) (k : Nat) (m : Bytes) : Bytes := let b := (m ++ 128 :: List.replicate ((119 - m.length % 64) % 64) 0 ++ (Codec.toLE 8 (8 * (k + m.length))).reverse).toArray
  ((List.range (b.size / 64)).foldl (fun s i => shaBlk s b (64 * i)) s).toList.flatMap fun (x : UInt32) => [(x >>> 24).toUInt8, (x >>> 16).toUInt8, (x >>> 8).toUInt8, x.toUInt8]
def sha : Bytes → Bytes := shaFrom shaIV 0
section
open Standards hiding Bytes
open Standards.Fips180
open Agree.Sha2 hiding rr

theorem shaRs_eq (w : Array UInt32) (n : Nat) (hn : n ≤ 64) (a b c d e f g h : UInt32) :
    words32 (shaRs w n a b c d e f g h) = Vector.toList (Eight.vec ((List.range' (64 - n) n).foldl
      (fun s t => SHA256.round (SHA256.K.toArray.getD t 0) w[t]!.toBitVec s)
      (a.toBitVec, b.toBitVec, c.toBitVec, d.toBitVec, e.toBitVec, f.toBitVec, g.toBitVec, h.toBitVec))) := by
  have K : ∀ t < 64, shaK[t]!.toBitVec = SHA256.K.toArray.getD t 0 := by decide +kernel
  induction n generalizing a b c d e f g h with
  | zero => rfl
  | succ n ih =>
    rw [shaRs, ih (by omega), List.range'_succ, List.foldl_cons, show 64 - (n + 1) + 1 = 64 - n by omega,
      show 64 - (n + 1) = 63 - n by omega, ← K _ (by omega)]
    congr 3
    simp only [SHA256.round, Ch, Maj, ← Sigma0_eq, ← Sigma1_eq, UInt32.add_assoc (_ + _ + _ + _ + _)]
    rfl

theorem shaBlk_eq (s : Array UInt32) (H : Vector (Word 32) 8) (hs : words32 s = H.toList) (P : List UInt8) (i : Nat)
    (hi : 64 * i + 64 ≤ P.length) :
    words32 (shaBlk s P.toArray (64 * i)) = (SHA256.processBlock H (block64 (bytes8 P) i)).toList := by
  have e (b p) : shaBlk s b p =
      s.zipWith (· + ·) (shaRs (words b p) 64 s[0]! s[1]! s[2]! s[3]! s[4]! s[5]! s[6]! s[7]!) := by
    simp only [shaBlk, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.forIn_pure_yield_eq_foldl,
      pure_bind, Id.run_pure]
    exact congrArg (fun w => s.zipWith (· + ·) (shaRs w 64 _ _ _ _ _ _ _ _)) rfl
  rw [e, ← eight_eq hs]
  refine block_eq (by rw [eight_eq hs, hs]) hi ?_
  rw [shaRs_eq _ _ (Nat.le_refl _), List.range_eq_range', eight]

theorem toLE_eq (k n : Nat) : bytes8 (Codec.toLE k n) = (bytesLE (n := k) (.ofNat _ n)).toList := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [Codec.toLE, bytes8, List.map_cons, ← bytes8, ih]
    refine List.ext_getElem (by simp) fun i hi _ => BitVec.eq_of_getLsbD_eq fun j hj => ?_
    cases i with
    | zero =>
      show (BitVec.ofNat 8 (n % 2 ^ 8)).getLsbD j = _
      simp [bytesLE, hj, BitVec.getLsbD_ofNat, show j < 8 * (k + 1) by omega, -BitVec.getLsbD_eq_getElem,
        Nat.testBit_mod_two_pow, -Nat.reducePow]
    | succ i =>
      have : i < k := by simpa using hi
      simp [bytesLE, hj, BitVec.getLsbD_ofNat, show 8 * (i + 1) + j < 8 * (k + 1) by omega, show 8 * i + j < 8 * k by omega,
        -BitVec.getLsbD_eq_getElem, show 256 = 2 ^ 8 from rfl, Nat.testBit_div_two_pow, -Nat.reducePow]
      congr 1; omega

theorem shaFrom_eq (s : Array UInt32) (H : Vector (Word 32) 8) (hs : words32 s = H.toList) (k : Nat) (m : List UInt8) :
    bytes8 (shaFrom s k m) = bytes (n := 4) (hashFrom H k (bytes8 m)).toList := by
  have p : bytes8 (m ++ 128 :: List.replicate ((119 - m.length % 64) % 64) 0 ++
      (Codec.toLE 8 (8 * (k + m.length))).reverse) = bytes8 m ++ [0x80] ++
        .replicate ((119 - (bytes8 m).length % 64) % 64) 0 ++
        (bytesBE (n := 8) (.ofNat _ (8 * (k + (bytes8 m).length)))).toList := by
    simp [bytesBE, Vector.toList_reverse]; exact toLE_eq 8 _
  have out (x : UInt32) : bytes8 [(x >>> 24).toUInt8, (x >>> 16).toUInt8, (x >>> 8).toUInt8, x.toUInt8] =
      (bytesBE (n := 4) x.toBitVec).toList := by
    have e (k) : x.toBitVec.extractLsb' k 8 = (x.toBitVec >>> k).setWidth 8 := by ext; simp
    simp [bytesBE, bytesLE, Vector.toList_reverse, Vector.toList_ofFn, List.ofFn_succ, e]
  rw [hashFrom, ← p, List.length_map, ← blocks_eq (fun s H hs => shaBlk_eq s H hs _) _ (fun _ => List.mem_range.1) s _ hs,
    shaFrom, bytes, List.flatMap_map, bytes8, List.map_flatMap]
  simp only [out, List.size_toArray]

/-- The bytes of a string of the standard. -/
def u8 (X : Standards.Bytes) : Bytes := X.map .ofBitVec

theorem bytes8_u8 (X) : bytes8 (u8 X) = X := by simp [u8, bytes8, Function.comp_def]

theorem eq_u8 {x X} (h : bytes8 x = X) : x = u8 X := by simp [← h, u8, bytes8, Function.comp_def]

end
end Fast
open Agree.Sha2 in
@[csimp] theorem sha256_eq_fast : @sha256 = @Fast.sha := by
  funext m
  refine (Fast.eq_u8 ?_).symm
  rw [Fast.sha, Fast.shaFrom_eq Fast.shaIV Standards.Fips180.SHA256.H0 rfl, hashFrom_zero]
  by_cases h : (bytes8 m).length < 2 ^ 61
  · rw [dif_pos h, SHA256_eq]
  · rw [dif_neg h]
end LedgerRules.ChainCircuits.TransparentLane
