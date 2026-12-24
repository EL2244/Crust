import Forms.Sha2
import Sylvanite.Spec.Tokens.Sha256
/-! SHA-256 on lists of words, as the code computes it and as the kernel evaluates it quickly, is `sha256`. -/
namespace Sylvanite.Tok
namespace Sha

abbrev W := BitVec 32

def K : List W := [
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

def H0 : List W :=
  [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

def ch (x y z : W) : W := (x &&& y) ^^^ (~~~x &&& z)
def maj (x y z : W) : W := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)
def bigS0 (x : W) : W := x.rotateRight 2 ^^^ x.rotateRight 13 ^^^ x.rotateRight 22
def bigS1 (x : W) : W := x.rotateRight 6 ^^^ x.rotateRight 11 ^^^ x.rotateRight 25
def s0 (x : W) : W := x.rotateRight 7 ^^^ x.rotateRight 18 ^^^ x >>> 3
def s1 (x : W) : W := x.rotateRight 17 ^^^ x.rotateRight 19 ^^^ x >>> 10

/-- A one bit, zeros, and the length in bits (modulo `2 ^ 64`), to a multiple of 64 bytes. -/
def pad (m : Bytes) : Bytes :=
  m ++ [0x80] ++ List.replicate ((119 - m.length % 64) % 64) 0 ++ be 8 (8 * m.length % 2 ^ 64)

/-- The four bytes from position `j`, most significant first. -/
def word (p : Bytes) (j : ℕ) : W := p[j]! ++ p[j + 1]! ++ p[j + 2]! ++ p[j + 3]!

/-- The first `16 + n` words of the message schedule of the block at position `j`. -/
def schedule (p : Bytes) (j : ℕ) : ℕ → List W
  | 0 => (List.range 16).map fun i => word p (j + 4 * i)
  | n + 1 => let w := schedule p j n; w ++ [s1 w[n + 14]! + w[n + 9]! + s0 w[n + 1]! + w[n]!]

/-- One round on the working variables a, .., h. -/
def round (s : List W) (k w : W) : List W :=
  let t1 := s[7]! + bigS1 s[4]! + ch s[4]! s[5]! s[6]! + k + w
  let t2 := bigS0 s[0]! + maj s[0]! s[1]! s[2]!
  [t1 + t2, s[0]!, s[1]!, s[2]!, s[3]! + t1, s[4]!, s[5]!, s[6]!]

def compress (h : List W) (p : Bytes) (j : ℕ) : List W :=
  let w := schedule p j 48
  List.zipWith (· + ·) h ((List.range 64).foldl (fun s i => round s K[i]! w[i]!) h)

def hash (m : Bytes) : Bytes :=
  let p := pad m
  ((List.range (p.length / 64)).foldl (fun h i => compress h p (64 * i)) H0).flatMap fun x => be 4 x.toNat

open Standards Standards.Fips180 Agree.Sha2

theorem be_eq (n x : Nat) : be n x = (bytesBE (n := n) (.ofNat _ x)).toList := by
  refine List.ext_getElem (by simp [be]) fun i hi _ => ?_
  have hi : i < n := by simpa [be] using hi
  ext z hz
  simp only [be, bytesBE, bytesLE, List.getElem_map, List.getElem_reverse, List.getElem_range, List.length_range,
    Vector.getElem_toList, Vector.getElem_reverse, Vector.getElem_ofFn, ← BitVec.getLsbD_eq_getElem,
    BitVec.getLsbD_ofNat, BitVec.getLsbD_extractLsb', show 256 = 2 ^ 8 from rfl, ← Nat.pow_mul, Nat.testBit_div_two_pow]
  rw [decide_eq_true (show 8 * (n - 1 - i) + z < 8 * n by omega), Bool.true_and, Nat.add_comm]

theorem pad_eq (m : Bytes) : Sha.pad m = pad64 m := by
  rw [Sha.pad, be_eq, pad64]; congr 3
  exact BitVec.eq_of_toNat_eq (by simp)

theorem word_eq (p : Bytes) (j : Nat) (h : j + 4 ≤ p.length) :
    Sha.word p j = .ofNat 32 (natOfBytesBE ((p.drop j).take 4)) := by
  have e : (p.drop j).take 4 = [p[j]!, p[j + 1]!, p[j + 2]!, p[j + 3]!] := by
    refine List.ext_getElem (by simp; omega) fun i hi _ => ?_
    match i with
    | 0 | 1 | 2 | 3 => simp [getElem!_pos, show j < p.length ∧ j + 1 < p.length ∧ j + 2 < p.length ∧ j + 3 < p.length by omega]
    | i + 4 => simp at hi
  rw [e, Sha.word, ← natOfBitsMsb_bitsOfBytesMsb]
  refine (word_bitsMsb _).symm.trans (congrArg (fun X => BitVec.ofNat 32 (natOfBitsMsb X)) ?_)
  simp only [bitsMsb_append (m := 24) (n := 8), bitsMsb_append (m := 16) (n := 8), bitsMsb_append (m := 8) (n := 8),
    Vector.toList_append, bitsOfBytesMsb_cons, bitsOfBytesMsb_nil, List.append_nil, List.append_assoc]

theorem schedule_eq (p : Bytes) (i n : Nat) (h : 64 * i + 64 ≤ p.length) :
    Sha.schedule p (64 * i) n = (SHA256.schedule (block64 p i) (16 + n)).toList := by
  induction n with
  | zero =>
    refine List.ext_getElem (by simp [Sha.schedule]) fun t _ ht => ?_
    have ht : t < 16 := by simpa using ht
    rw [Vector.getElem_toList, SHA256.getElem_schedule, dif_pos (by omega)]
    simp [Sha.schedule, block64, word_eq p _ (show 64 * i + 4 * t + 4 ≤ _ by omega)]
  | succ n ih =>
    rw [Sha.schedule, ih, ← Nat.add_assoc, SHA256.schedule, dif_neg (by omega), Vector.toList_push]
    simp (disch := rw [Vector.length_toList]; omega) only [getElem!_pos, Vector.getElem_toList, SHA256.σ0, SHA256.σ1, ROTR_eq_rotateRight,
      show 16 + n - 2 = n + 14 by omega, show 16 + n - 7 = n + 9 by omega, show 16 + n - 15 = n + 1 by omega,
      show 16 + n - 16 = n by omega]
    rfl

theorem compress_eq (H : Vector W 8) (p : Bytes) (i : Nat) (h : 64 * i + 64 ≤ p.length) :
    Sha.compress H.toList p (64 * i) = (SHA256.processBlock H (block64 p i)).toList := by
  let list (s : W × W × W × W × W × W × W × W) :=
    [s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2]
  have round (s k w) : Sha.round (list s) k w = list (SHA256.round k w s) := by
    simp only [SHA256.round, SHA256.Sigma0, SHA256.Sigma1, ROTR_eq_rotateRight]; rfl
  have get (v : Vector W 64) (t : Fin 64) : v.toList[t.val]! = v[t] := by simp
  have range : List.range 64 = (List.finRange 64).map Fin.val := by decide
  have K : Sha.K = SHA256.K.toList := by decide
  rw [Sha.compress, schedule_eq p i 48 h, SHA256.processBlock_eq, range, List.foldl_map, toList_eight H, K]
  rw [show [H[0], H[1], H[2], H[3], H[4], H[5], H[6], H[7]] = list (H[0], H[1], H[2], H[3], H[4], H[5], H[6], H[7]) from rfl,
    List.foldl_hom list (g₁ := fun s t => SHA256.round SHA256.K[t] (SHA256.schedule (block64 p i) 64)[t] s)
      fun s t => by rw [round, get, get]]
  generalize List.foldl _ _ _ = s
  simp [list, BitVec.add_comm]

theorem blocks_eq (p : Bytes) : (List.range (p.length / 64)).foldl (fun h i => compress h p (64 * i)) H0 =
    ((List.range (p.length / 64)).foldl (fun H i => SHA256.processBlock H (block64 p i)) SHA256.H0).toList := by
  have loop (L : List Nat) (hL : ∀ i ∈ L, i < p.length / 64) (H : Vector W 8) :
      L.foldl (fun h i => compress h p (64 * i)) H.toList =
        (L.foldl (fun H i => SHA256.processBlock H (block64 p i)) H).toList := by
    induction L generalizing H with
    | nil => rfl
    | cons i L ih =>
      obtain ⟨hi, hL⟩ := List.forall_mem_cons.1 hL
      rw [List.foldl_cons, compress_eq _ _ _ (by omega), ih hL, List.foldl_cons]
  rw [show H0 = SHA256.H0.toList by decide, loop _ fun _ => List.mem_range.1]

theorem parse_eq (p : Bytes) : (parse512 (bitsOfBytesMsb p)).toList = (List.range (p.length / 64)).map (block64 p) := by
  refine List.ext_getElem (by simp; omega) fun i hi _ => Vector.ext fun j hj => ?_
  rw [Vector.getElem_toList, getElem_parse512, List.getElem_map, List.getElem_range, block64, Vector.getElem_ofFn,
    ← natOfBitsMsb_bitsOfBytesMsb, bitsOfBytesMsb_take, bitsOfBytesMsb_drop]
  congr 4; dsimp only; omega

end Sha

open Standards.Fips180 Agree.Sha2 in
theorem sha256_eq : sha256 = Sha.hash := funext fun m => by
  rw [sha256, Sha.hash, Sha.blocks_eq]
  split
  · rw [SHA256_eq, Sha.pad_eq]; simp [Sha.be_eq, Agree.Sha2.bytes, Agree.Sha2.hash64]
  · rw [← List.foldl_map (f := block64 _), ← Sha.parse_eq, ← SHA256.hashComputation_eq]; rfl

end Sylvanite.Tok
