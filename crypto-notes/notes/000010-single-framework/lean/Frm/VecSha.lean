import Frm.SigSha
import Frm.VecCurve
import Standards.Fips180.Fast
/-! SHA-256 and SHA-512 on numbers, which the kernel evaluates quickly, and the proof that they are the functions of FIPS 180-4. -/
namespace Frm.Vec
open Standards Standards.Fips180

/-- Words of w bits, the constants, and the amounts of Σ₀, Σ₁, σ₀ and σ₁. The last amounts of σ₀ and σ₁ are shifts. -/
structure Sha where
  w : Nat
  (K H : List (Word w))
  (S0 S1 s0 s1 : Nat × Nat × Nat)
namespace Sha
variable (S : Sha)
/-- The word x written twice, so that a shift is a rotation in the lower word. -/
def twice (x : Nat) : Nat := (x.shiftLeft S.w).lor x
def mix (t : Nat × Nat × Nat) (x y : Nat) : Nat := ((x.shiftRight t.1).xor (x.shiftRight t.2.1)).xor (y.shiftRight t.2.2)
/-- The rounds for a list of constants. The number m holds the words W_t, …, W_{t+15}, the first on top. -/
def run : List (Word S.w) → (a b c d e f g h m : Nat) → List Nat
  | [], a, b, c, d, e, f, g, h, _ => [a, b, c, d, e, f, g, h]
  | k :: l, a, b, c, d, e, f, g, h, m =>
    let q := 2 ^ S.w
    let w := m / q ^ 15 % q; let x := m / q ^ 1 % q; let y := m / q ^ 14 % q
    let t := h + mix S.S1 (S.twice e) (S.twice e) + (g ^^^ e &&& (f ^^^ g)) + k.toNat + w
    now ((t + (mix S.S0 (S.twice a) (S.twice a) + (a &&& (b ^^^ c) ^^^ b &&& c))) % q) fun a' =>
    now ((d + t) % q) fun e' =>
    now (m % q ^ 15 * q + (mix S.s1 (S.twice x) x + m / q ^ 6 % q + mix S.s0 (S.twice y) y + w) % q) fun m' =>
    run l a' a b c e' e f g m'
def compress (s : List Nat) (m : Nat) : List Nat := match s with
  | [a, b, c, d, e, f, g, h] => List.zipWith (fun x y => (x + y) % 2 ^ S.w) (S.run S.K a b c d e f g h m) s
  | _ => []
/-- The hash of a message of l bits, padded to n blocks of 16 words. -/
def hash (x : Bytes) : Nat :=
  let l := 8 * x.len
  let n := (l + 2 * S.w) / (16 * S.w) + 1
  now ((x.val % 2 ^ l * 2 + 1) * 2 ^ (16 * S.w * n - l - 1) + l) fun y =>
  ((List.range n).foldl (fun s i => S.compress s (y / 2 ^ (16 * S.w * (n - 1 - i)) % 2 ^ (16 * S.w))) (S.H.map (·.toNat))).foldl
    (fun v a => v * 2 ^ S.w + a) 0


variable {w : Nat}
def rot (n : Nat) (x : Word w) : Word w := (x >>> n) ||| (x <<< (w - n))
def big (t : Nat × Nat × Nat) (x : Word w) : Word w := rot t.1 x ^^^ rot t.2.1 x ^^^ rot t.2.2 x
def small (t : Nat × Nat × Nat) (x : Word w) : Word w := rot t.1 x ^^^ rot t.2.1 x ^^^ x >>> t.2.2
abbrev Eight (w : Nat) := Word w × Word w × Word w × Word w × Word w × Word w × Word w × Word w
def round (k W : Word S.w) : Eight S.w → Eight S.w
  | (a, b, c, d, e, f, g, h) =>
    let t := h + big S.S1 e + Ch e f g + k + W
    (t + (big S.S0 a + Maj a b c), a, b, c, d + t, e, f, g)
def nats : Eight w → List Nat
  | (a, b, c, d, e, f, g, h) => [a.toNat, b.toNat, c.toNat, d.toNat, e.toNat, f.toNat, g.toNat, h.toNat]
def Fits (t : Nat × Nat × Nat) : Prop := t.1 ≤ S.w ∧ t.2.1 ≤ S.w ∧ t.2.2 ≤ S.w

theorem rot_eq {n : Nat} (h : n ≤ S.w) (x : Word S.w) : BitVec.ofNat S.w ((S.twice x.toNat).shiftRight n) = rot n x := by
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  show (BitVec.ofNat _ ((x.toNat <<< S.w ||| x.toNat) >>> n)).getLsbD i = _
  simp only [rot, BitVec.getLsbD_ofNat, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft, BitVec.testBit_toNat,
    BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and, Bool.or_comm]
  by_cases c : i < S.w - n
  · simp [c, show ¬ S.w ≤ n + i by omega]
  · simp [c, show S.w ≤ n + i by omega, show n + i - S.w = i - (S.w - n) by omega]
theorem big_eq {t} (h : S.Fits t) (x : Word S.w) : BitVec.ofNat S.w (mix t (S.twice x.toNat) (S.twice x.toNat)) = big t x := by
  rw [big, ← S.rot_eq h.1, ← S.rot_eq h.2.1, ← S.rot_eq h.2.2, ← BitVec.ofNat_xor, ← BitVec.ofNat_xor]; rfl
theorem small_eq {t} (h : S.Fits t) (x : Word S.w) : BitVec.ofNat S.w (mix t (S.twice x.toNat) x.toNat) = small t x := by
  rw [small, ← S.rot_eq h.1, ← S.rot_eq h.2.1, ← BitVec.ofNat_xor,
    ← BitVec.ofNat_toNat (x := x >>> t.2.2) S.w |>.trans (BitVec.setWidth_eq _), ← BitVec.ofNat_xor, BitVec.toNat_ushiftRight]; rfl
theorem ch_eq (e f g : Word w) : g ^^^ e &&& (f ^^^ g) = Ch e f g := by
  ext i; simp only [Ch, BitVec.getElem_xor, BitVec.getElem_and, BitVec.getElem_not]
  cases e[i] <;> cases f[i] <;> cases g[i] <;> rfl
theorem maj_eq (a b c : Word w) : a &&& (b ^^^ c) ^^^ b &&& c = Maj a b c := by
  ext i; simp only [Maj, BitVec.getElem_xor, BitVec.getElem_and]
  cases a[i] <;> cases b[i] <;> cases c[i] <;> rfl
theorem shift {q m n j : Nat} (hn : n < q) (hj : j < 15) : (m % q ^ 15 * q + n) / q ^ (j + 1) % q = m / q ^ j % q := by
  rw [Nat.pow_succ' (n := j), ← Nat.div_div_eq_div_mul, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hn,
    Nat.zero_add, show 15 = j + (14 - j + 1) by omega, Nat.pow_add, Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (show q ∣ q ^ (14 - j + 1) from Nat.dvd_mul_left _ _)]

variable (fit : S.Fits S.S0 ∧ S.Fits S.S1 ∧ S.Fits S.s0 ∧ S.Fits S.s1) {W : Nat → Word S.w}
  (hW : ∀ t, W (t + 16) = small S.s1 (W (t + 14)) + W (t + 9) + small S.s0 (W (t + 1)) + W t)
include fit hW in
theorem run_eq : ∀ (l : List (Word S.w)) (t m : Nat) (a b c d e f g h : Word S.w),
    (∀ j ≤ 15, m / (2 ^ S.w) ^ j % 2 ^ S.w = (W (t + (15 - j))).toNat) →
    S.run l a.toNat b.toNat c.toNat d.toNat e.toNat f.toNat g.toNat h.toNat m =
      nats ((l.zipIdx t).foldl (fun s p => S.round p.1 (W p.2) s) (a, b, c, d, e, f, g, h))
  | [], _, _, _, _, _, _, _, _, _, _, _ => rfl
  | k :: l, t, m, a, b, c, d, e, f, g, h, hm => by
    simp only [run, now_eq, hm 15 (by omega), hm 1 (by omega), hm 14 (by omega), hm 6 (by omega), ← BitVec.toNat_ofNat,
      BitVec.ofNat_add, BitVec.ofNat_xor, BitVec.ofNat_and, BitVec.ofNat_toNat, BitVec.setWidth_eq, S.big_eq fit.1, S.big_eq fit.2.1,
      S.small_eq fit.2.2.1, S.small_eq fit.2.2.2, ch_eq, maj_eq, Nat.reduceSub, Nat.add_zero, ← hW]
    refine run_eq l (t + 1) _ _ _ _ _ _ _ _ _ fun j hj => ?_
    cases j with
    | zero => rw [Nat.pow_zero, Nat.div_one, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (BitVec.isLt _)]
    | succ j => rw [shift (BitVec.isLt _) (by omega), hm j (by omega)]; congr 2; omega

/-- The message schedule, for all t. -/
def seq (M : Block S.w) (t : Nat) : Word S.w := if h : t < 16 then M[t] else
  small S.s1 (seq M (t - 2)) + seq M (t - 7) + small S.s0 (seq M (t - 15)) + seq M (t - 16)
def block (H : Vector (Word S.w) 8) (M : Block S.w) : Vector (Word S.w) 8 :=
  let s := S.K.zipIdx.foldl (fun s p => S.round p.1 (S.seq M p.2) s) (H[0], H[1], H[2], H[3], H[4], H[5], H[6], H[7])
  #v[s.1 + H[0], s.2.1 + H[1], s.2.2.1 + H[2], s.2.2.2.1 + H[3], s.2.2.2.2.1 + H[4],
    s.2.2.2.2.2.1 + H[5], s.2.2.2.2.2.2.1 + H[6], s.2.2.2.2.2.2.2 + H[7]]
include fit in
theorem compress_eq (H : Vector (Word S.w) 8) (M : Block S.w) (m : Nat)
    (hm : ∀ j (h : j < 16), m / (2 ^ S.w) ^ (15 - j) % 2 ^ S.w = M[j].toNat) :
    S.compress (H.toList.map (·.toNat)) m = (S.block H M).toList.map (·.toNat) := by
  rw [Fast.toList8 H]
  simp only [List.map, compress]
  rw [S.run_eq fit (W := S.seq M) (fun t => by rw [seq, dif_neg (by omega)]; rfl) _ 0 _ _ _ _ _ _ _ _ _ fun j hj => by
    rw [seq, Nat.zero_add, dif_pos (by omega), ← hm, show 15 - (15 - j) = j by omega]]
  rfl

theorem nat_append (X Y : Bits) : natOfBitsMsb (X ++ Y) = natOfBitsMsb X * 2 ^ Y.length + natOfBitsMsb Y := by
  simp only [natOfBitsMsb, List.reverse_append, natOfBitsLsb_append, List.length_reverse, Nat.add_comm, Nat.mul_comm]
theorem nat_lt (X : Bits) : natOfBitsMsb X < 2 ^ X.length := Nat.lt_pow_two_of_testBit _ fun i h => by
  rw [natOfBitsMsb, testBit_natOfBitsLsb, List.getElem?_eq_none (by simpa using h)]; rfl
theorem nat_bits (x : Word w) : natOfBitsMsb (bitsMsb x).toList = x.toNat := by
  rw [natOfBitsMsb, bitsMsb, Vector.toList_reverse, List.reverse_reverse, natOfBitsLsb_bitsLsb]
theorem nat_zeros (k : Nat) : natOfBitsMsb (.replicate k false) = 0 := Nat.eq_of_testBit_eq fun i => by
  rw [natOfBitsMsb, testBit_natOfBitsLsb, List.reverse_replicate, List.getElem?_replicate]; split <;> simp
theorem nat_part (P : Bits) {a r : Nat} (h : a + r ≤ P.length) :
    natOfBitsMsb ((P.drop a).take r) = natOfBitsMsb P / 2 ^ (P.length - a - r) % 2 ^ r := by
  have l : ((P.drop a).take r).length = r := by simp; omega
  have := nat_lt ((P.drop a).take r)
  have b := nat_lt ((P.drop a).drop r)
  have l' : ((P.drop a).drop r).length = P.length - a - r := by simp; omega
  conv => rhs; enter [1, 1]; rw [← List.take_append_drop a P, ← List.take_append_drop r (P.drop a), ← List.append_assoc]
  rw [l] at this; rw [l'] at b
  rw [nat_append, nat_append, l, l', Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt b, Nat.zero_add,
    Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt this]
theorem nat_words (l : List (Word w)) : natOfBitsMsb (l.flatMap fun x => (bitsMsb x).toList) =
    (l.map (·.toNat)).foldl (fun v a => v * 2 ^ w + a) 0 := by
  rw [← l.reverse_reverse]
  induction l.reverse with
  | nil => rfl
  | cons x l ih => rw [List.reverse_cons, List.flatMap_append, nat_append, ih]; simp [nat_bits]
theorem nat_list (x : Bytes) : natOfBitsMsb (bitsOfBytesMsb x.list) = x.val % 2 ^ (8 * x.len) := by
  rw [Bytes.list, vec, bitsOfBytesMsb_bytesBE, nat_bits, BitVec.toNat_ofNat]
theorem length_list (x : Bytes) : x.list.length = x.len := Vector.length_toList

include fit in
theorem hash_eq (x : Bytes) {k : Nat} {P : Bits} (hl : 8 * x.len < 2 ^ (2 * S.w))
    (hP : P = bitsOfBytesMsb x.list ++ [true] ++ .replicate k false ++ (bitsMsb (n := 2 * S.w) (.ofNat _ (8 * x.len))).toList)
    (hn : P.length = 16 * S.w * ((8 * x.len + 2 * S.w) / (16 * S.w) + 1)) {N : Nat} (hN : N = (8 * x.len + 2 * S.w) / (16 * S.w) + 1)
    (M : Vector (Block S.w) N) (hM : ∀ i j (hi : i < N) (hj : j < 16),
      M[i][j] = .ofNat _ (natOfBitsMsb ((P.drop (S.w * (16 * i + j))).take S.w)))
    (H : Vector (Word S.w) 8) (hH : S.H = H.toList) :
    S.hash x = natOfBitsMsb ((M.toList.foldl S.block H).toList.flatMap fun x => (bitsMsb x).toList) := by
  have y : (x.val % 2 ^ (8 * x.len) * 2 + 1) * 2 ^ (P.length - 8 * x.len - 1) + 8 * x.len = natOfBitsMsb P := by
    have : P.length - 8 * x.len - 1 = k + 2 * S.w := by simp [hP, length_list]
    rw [this, hP, nat_append, nat_append, nat_append, nat_list, nat_bits, nat_zeros, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl]
    simp [Nat.pow_add, Nat.mul_assoc, show natOfBitsMsb [true] = 1 from rfl]
  simp only [hash, now_eq, nat_words, ← hN, hH] at hn ⊢
  rw [← hn, y, ← foldl_finRange, show List.range N = (List.finRange N).map (·.val) from List.ext_getElem (by simp) (by simp),
    List.foldl_map]
  congr 1
  refine foldl_finRange_rel (fun _ s (H : Vector (Word S.w) 8) => s = H.toList.map (·.toNat)) _ _ rfl fun i _ H e => ?_
  refine e ▸ S.compress_eq fit H _ _ fun j hj => ?_
  obtain ⟨d, hd⟩ : ∃ d, N = i + d + 1 := ⟨N - 1 - i, by omega⟩
  obtain ⟨c, hc⟩ : ∃ c, 15 = j + c := ⟨15 - j, by omega⟩
  have e : P.length = S.w * (16 * i + j) + S.w + (16 * S.w * d + S.w * c) := by rw [hn]; generalize i.val = i at *; subst hd; grind
  rw [Fin.getElem_fin, hM _ _ _ hj, BitVec.toNat_ofNat, nat_part _ (by omega), Nat.mod_mod, ← Nat.pow_mul, show N - 1 - i = d by omega,
    show 15 - j = c by omega, show P.length - S.w * (16 * i + j) - S.w = 16 * S.w * d + S.w * c by omega, Nat.pow_add,
    ← Nat.div_div_eq_div_mul, show 16 * S.w = S.w * c + (S.w * j + S.w) by grind, Nat.pow_add, Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (by omega))]
end Sha

abbrev fast256 : Sha := ⟨32, SHA256.K.toList, SHA256.H0.toList, (2, 13, 22), (6, 11, 25), (7, 18, 3), (17, 19, 10)⟩
abbrev fast512 : Sha := ⟨64, SHA512.K.toList, SHA512.H0.toList, (28, 34, 39), (14, 18, 41), (1, 8, 7), (19, 61, 6)⟩

theorem block_eq (S : Sha) {n : Nat} (K : Vector (Word S.w) n) (h : S.K = K.toList) (H M) {l} (hl : List.finRange n = l)
    {F} (hF : ∀ s t, S.round K[t] (S.seq M t.val) s = F s t) : S.block H M =
    let s := l.foldl F (H[0], H[1], H[2], H[3], H[4], H[5], H[6], H[7])
    #v[s.1 + H[0], s.2.1 + H[1], s.2.2.1 + H[2], s.2.2.2.1 + H[3], s.2.2.2.2.1 + H[4],
      s.2.2.2.2.2.1 + H[5], s.2.2.2.2.2.2.1 + H[6], s.2.2.2.2.2.2.2 + H[7]] := by
  rw [Sha.block, h, show K.toList.zipIdx = (List.finRange n).map fun t => (K[t], t.val) from List.ext_getElem (by simp) (by simp),
    List.foldl_map, hl]
  simp only [hF]
theorem seq256 (M : Block fast256.w) (t : Nat) : ∀ h : t < 64, (SHA256.schedule M 64)[t] = fast256.seq M t :=
  Nat.strongRecOn t fun t ih h => by
    rw [SHA256.getElem_schedule M h, Sha.seq]; split
    · rw [dif_pos (by omega)]
    · rw [dif_neg (by omega), ih _ (by omega), ih _ (by omega), ih _ (by omega), ih _ (by omega)]
      generalize fast256.seq M = W; rfl
theorem block256 : fast256.block = SHA256.processBlock := funext fun H => funext fun M => by
  rw [SHA256.processBlock_eq]
  generalize hl : List.finRange 64 = l
  exact block_eq fast256 SHA256.K (Eq.refl SHA256.K.toList) H M hl fun s t => by
    rw [← seq256 M t t.2, Fin.getElem_fin (SHA256.schedule M 64)]; generalize SHA256.K[t] = k, (SHA256.schedule M 64)[t.val] = W; rfl
theorem seq512 (M : Block fast512.w) (t : Nat) : ∀ h : t < 80, (SHA512.schedule M 80)[t] = fast512.seq M t :=
  Nat.strongRecOn t fun t ih h => by
    rw [SHA512.getElem_schedule M h, Sha.seq]; split
    · rw [dif_pos (by omega)]
    · rw [dif_neg (by omega), ih _ (by omega), ih _ (by omega), ih _ (by omega), ih _ (by omega)]
      generalize fast512.seq M = W; rfl
theorem block512 : fast512.block = SHA512.processBlock := funext fun H => funext fun M => by
  rw [SHA512.processBlock_eq]
  generalize hl : List.finRange 80 = l
  exact block_eq fast512 SHA512.K (Eq.refl SHA512.K.toList) H M hl fun s t => by
    rw [← seq512 M t t.2, Fin.getElem_fin (SHA512.schedule M 80)]; generalize SHA512.K[t] = k, (SHA512.schedule M 80)[t.val] = W; rfl

theorem sha256_eq : sha256 = fun x => if x.len < 2 ^ 61 then fast256.hash x else 0 := funext fun x => by
  have l := Sha.length_list x
  unfold sha256 digest; split <;> rename_i h <;> rw [l] at h
  · replace h : x.len < 2 ^ 61 := h
    obtain ⟨k, a, b, e⟩ := pad512_eq (bitsOfBytesMsb x.list) (by simp; omega)
    simp only [length_bitsOfBytesMsb, l] at a e
    have p := congrArg List.length e
    simp only [List.length_append, length_bitsOfBytesMsb, l, List.length_replicate, Vector.length_toList, List.length_singleton] at p
    rw [if_pos h, fast256.hash_eq (by simp [Sha.Fits]) x (by simp only; omega) e (by simp only; omega) (by simp only; omega) _
      (getElem_parse512 _) _ rfl, block256,
      ← natOfBitsMsb_bitsOfBytesMsb, ← SHA256.hashComputation_eq, Fast.toList8]
    exact congrArg _ ((bitsOfBytesMsb_bytesOfBitsMsb (n := 32) _).trans (toList_append8 ..))
  · exact (if_neg h).symm
theorem sha512_eq : sha512 = fun x => if x.len < 2 ^ 125 then fast512.hash x else 0 := funext fun x => by
  have l := Sha.length_list x
  unfold sha512 digest; split <;> rename_i h <;> rw [l] at h
  · replace h : x.len < 2 ^ 125 := h
    obtain ⟨k, a, b, e⟩ := pad1024_eq (bitsOfBytesMsb x.list) (by simp; omega)
    simp only [length_bitsOfBytesMsb, l] at a e
    have p := congrArg List.length e
    simp only [List.length_append, length_bitsOfBytesMsb, l, List.length_replicate, Vector.length_toList, List.length_singleton] at p
    rw [if_pos h, fast512.hash_eq (by simp [Sha.Fits]) x (by simp only; omega) e (by simp only; omega) (by simp only; omega) _
      (getElem_parse1024 _) _ rfl, block512,
      ← natOfBitsMsb_bitsOfBytesMsb, ← SHA512.hashComputation_eq, Fast.toList8]
    exact congrArg _ ((bitsOfBytesMsb_bytesOfBitsMsb (n := 64) _).trans (toList_append8 ..))
  · exact (if_neg h).symm

open Sha
theorem nat_vec (n x : Nat) : natOfBytesBE (vec n x).toList = x % 256 ^ n := by
  rw [← natOfBitsMsb_bitsOfBytesMsb, show 256 ^ n = 2 ^ (8 * n) from (Nat.pow_mul 2 8 n).symm]; exact nat_list ⟨n, x⟩
theorem bytes_lt (X : Standards.Bytes) : natOfBytesBE X < 256 ^ X.length := by
  have := nat_lt (bitsOfBytesMsb X)
  rwa [natOfBitsMsb_bitsOfBytesMsb, length_bitsOfBytesMsb, Nat.pow_mul] at this
theorem bytes_ext {X Y : Standards.Bytes} (l : X.length = Y.length) (h : natOfBytesBE X = natOfBytesBE Y) : X = Y := by
  rw [← natOfBitsMsb_bitsOfBytesMsb, ← natOfBitsMsb_bitsOfBytesMsb] at h
  refine bitsOfBytesMsb_inj (List.reverse_inj.1 (List.ext_getElem (by simp [l]) fun i a b => ?_))
  have := congrArg (·.testBit i) h
  simpa only [natOfBitsMsb, testBit_natOfBitsLsb, List.getElem?_eq_getElem, a, b, Option.getD_some] using this
theorem vec_nat {n : Nat} (v : Vector Byte n) : vec n (natOfBytesBE v.toList) = v :=
  Vector.toList_inj.1 (bytes_ext (by simp) (by
    have := bytes_lt v.toList
    rw [nat_vec, Nat.mod_eq_of_lt (by simpa using this)]))

end Frm.Vec
