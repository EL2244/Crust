import Fips204.Proof.Pack
import Fips204.Run.Quick
/-! # Keccak on natural numbers, which the kernel runs fast

A natural number holds the state in its low 1,600 bits, and stream r d x m holds
the first m blocks of the sponge's output. now makes the kernel evaluate a value once, before it is used. -/
namespace Fips204.Twin
open Keccak Run Pack
variable {β : Type}

def now (n : ℕ) (k : ℕ → β) : β := n.casesOn (k 0) fun m => k (m + 1)
theorem now_eq (n : ℕ) (k : ℕ → β) : now n k = k n := by cases n <;> rfl

def ln (n s : ℕ) : ℕ := Nat.land (Nat.shiftRight n s) 18446744073709551615
def rot (r s x : ℕ) : ℕ := Nat.land (Nat.lor (Nat.shiftLeft x r) (Nat.shiftRight x s)) 18446744073709551615
def flip (x : ℕ) : ℕ := Nat.xor 18446744073709551615 x
noncomputable def pack (l : List ℕ) : ℕ :=
  l.rec 0 fun x _ r => Nat.lor x (Nat.shiftLeft (Nat.lor (Nat.shiftRight x 32) (Nat.shiftLeft r 32)) 32)
/-! One round in four steps. Each step is a function of its own, so that the kernel substitutes all arguments at once. -/
def chiN (c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 : ℕ) : List ℕ :=
  [Nat.xor (Nat.xor b0 (Nat.land (flip b1) b2)) c, Nat.xor b1 (Nat.land (flip b2) b3), Nat.xor b2 (Nat.land (flip b3) b4),
    Nat.xor b3 (Nat.land (flip b4) b0), Nat.xor b4 (Nat.land (flip b0) b1), Nat.xor b5 (Nat.land (flip b6) b7),
    Nat.xor b6 (Nat.land (flip b7) b8), Nat.xor b7 (Nat.land (flip b8) b9), Nat.xor b8 (Nat.land (flip b9) b5),
    Nat.xor b9 (Nat.land (flip b5) b6), Nat.xor b10 (Nat.land (flip b11) b12), Nat.xor b11 (Nat.land (flip b12) b13),
    Nat.xor b12 (Nat.land (flip b13) b14), Nat.xor b13 (Nat.land (flip b14) b10), Nat.xor b14 (Nat.land (flip b10) b11),
    Nat.xor b15 (Nat.land (flip b16) b17), Nat.xor b16 (Nat.land (flip b17) b18), Nat.xor b17 (Nat.land (flip b18) b19),
    Nat.xor b18 (Nat.land (flip b19) b15), Nat.xor b19 (Nat.land (flip b15) b16), Nat.xor b20 (Nat.land (flip b21) b22),
    Nat.xor b21 (Nat.land (flip b22) b23), Nat.xor b22 (Nat.land (flip b23) b24), Nat.xor b23 (Nat.land (flip b24) b20),
    Nat.xor b24 (Nat.land (flip b20) b21)]
def rhoN (c a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 d0 d1 d2 d3 d4 : ℕ) : List ℕ :=
  chiN c
    (rot 0 64 (Nat.xor a0 d0)) (rot 44 20 (Nat.xor a6 d1)) (rot 43 21 (Nat.xor a12 d2)) (rot 21 43 (Nat.xor a18 d3))
    (rot 14 50 (Nat.xor a24 d4)) (rot 28 36 (Nat.xor a3 d3)) (rot 20 44 (Nat.xor a9 d4)) (rot 3 61 (Nat.xor a10 d0))
    (rot 45 19 (Nat.xor a16 d1)) (rot 61 3 (Nat.xor a22 d2)) (rot 1 63 (Nat.xor a1 d1)) (rot 6 58 (Nat.xor a7 d2))
    (rot 25 39 (Nat.xor a13 d3)) (rot 8 56 (Nat.xor a19 d4)) (rot 18 46 (Nat.xor a20 d0)) (rot 27 37 (Nat.xor a4 d4))
    (rot 36 28 (Nat.xor a5 d0)) (rot 10 54 (Nat.xor a11 d1)) (rot 15 49 (Nat.xor a17 d2)) (rot 56 8 (Nat.xor a23 d3))
    (rot 62 2 (Nat.xor a2 d2)) (rot 55 9 (Nat.xor a8 d3)) (rot 39 25 (Nat.xor a14 d4)) (rot 41 23 (Nat.xor a15 d0))
    (rot 2 62 (Nat.xor a21 d1))
def thetaN (c a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 p0 p1 p2 p3 p4 : ℕ) : List ℕ :=
  rhoN c a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24
    (Nat.xor p4 (rot 1 63 p1)) (Nat.xor p0 (rot 1 63 p2)) (Nat.xor p1 (rot 1 63 p3)) (Nat.xor p2 (rot 1 63 p4))
    (Nat.xor p3 (rot 1 63 p0))
def parityN (c a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 : ℕ) : List ℕ :=
  thetaN c a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24
    (Nat.xor (Nat.xor (Nat.xor (Nat.xor a0 a5) a10) a15) a20) (Nat.xor (Nat.xor (Nat.xor (Nat.xor a1 a6) a11) a16) a21)
    (Nat.xor (Nat.xor (Nat.xor (Nat.xor a2 a7) a12) a17) a22) (Nat.xor (Nat.xor (Nat.xor (Nat.xor a3 a8) a13) a18) a23)
    (Nat.xor (Nat.xor (Nat.xor (Nat.xor a4 a9) a14) a19) a24)
def lanes (c n : ℕ) : List ℕ := parityN c
    (ln n 0) (ln n 64) (ln n 128) (ln n 192) (ln n 256) (ln n 320) (ln n 384) (ln n 448) (ln n 512) (ln n 576) (ln n 640)
    (ln n 704) (ln n 768) (ln n 832) (ln n 896) (ln n 960) (ln n 1024) (ln n 1088) (ln n 1152) (ln n 1216) (ln n 1280) (ln n 1344)
    (ln n 1408) (ln n 1472) (ln n 1536)
/-- The number n holds the state in its low 1,600 bits. -/
def Rep (n : ℕ) (A : State) : Prop := ∀ l < 25, ∀ z < 64, (lane A l).getLsbD z = n.testBit (64 * l + z)

theorem mask_bit (z : ℕ) : Nat.testBit 18446744073709551615 z = decide (z < 64) := Nat.testBit_two_pow_sub_one 64 z
theorem ln_eq {n A} (h : Rep n A) (l : ℕ) (hl : l < 25) : ln n (64 * l) = (lane A l).toNat := Nat.eq_of_testBit_eq fun z => by
  show ((n >>> (64 * l)) &&& 18446744073709551615).testBit z = (lane A l).getLsbD z
  rw [Nat.testBit_and, Nat.testBit_shiftRight, mask_bit]
  by_cases c : z < 64
  · rw [h l hl z c]; simp [c]
  · simp [c, BitVec.getLsbD_of_ge _ _ (not_lt.1 c)]
theorem xor_eq (x y : Lane) : Nat.xor x.toNat y.toNat = (x ^^^ y).toNat := (BitVec.toNat_xor x y).symm
theorem and_eq (x y : Lane) : Nat.land x.toNat y.toNat = (x &&& y).toNat := (BitVec.toNat_and x y).symm
theorem flip_eq (x : Lane) : flip x.toNat = (~~~x).toNat := by rw [BitVec.not_def, BitVec.toNat_xor]; rfl
theorem rot_eq (r s : ℕ) (h : r + s = 64 ∧ r < 64) (x : Lane) : rot r s x.toNat = (x.rotateLeft r).toNat := Nat.eq_of_testBit_eq fun z => by
  show ((x.toNat <<< r ||| x.toNat >>> s) &&& 18446744073709551615).testBit z = (x.rotateLeft r).getLsbD z
  rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, mask_bit, BitVec.getLsbD_rotateLeft, Nat.mod_eq_of_lt h.2]
  have e (k) : x.toNat.testBit k = x.getLsbD k := rfl
  rw [e, e]
  by_cases c : z < r
  · simp [c, show ¬ r ≤ z by omega, show z < 64 by omega, show 64 - r = s by omega]
  · simp [c, show r ≤ z by omega, BitVec.getLsbD_of_ge x (s + z) (by omega), Bool.and_comm]
theorem pack_bit (l : List Lane) (i z : ℕ) (hz : z < 64) : (pack (l.map (·.toNat))).testBit (64 * i + z) = (l.getD i 0).getLsbD z := by
  induction l generalizing i with
  | nil => simp [pack]
  | cons x l ih =>
    have e (x r : ℕ) : x ||| (x >>> 32 ||| r <<< 32) <<< 32 = x ||| r <<< 64 := Nat.eq_of_testBit_eq fun j => by
      simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
      by_cases c : 32 ≤ j
      · simp [c, show 32 + (j - 32) = j by omega, show (32 ≤ j - 32) = (64 ≤ j) by simp; omega, Nat.sub_sub]
      · simp [c, show ¬ 64 ≤ j by omega]
    show (x.toNat ||| (x.toNat >>> 32 ||| pack (l.map (·.toNat)) <<< 32) <<< 32).testBit _ = _
    rw [e, Nat.testBit_or, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp [show ¬ 64 ≤ z by omega]; rfl
    | succ i =>
      rw [show 64 * (i + 1) + z - 64 = 64 * i + z by omega, ih, show x.toNat.testBit (64 * (i + 1) + z) = false from BitVec.getLsbD_of_ge x _ (by omega)]
      simp [show 64 ≤ 64 * (i + 1) + z by omega]
theorem lanes_eq {n A} (h : Rep n A) (c : Lane) : lanes c.toNat n = (quick c A).toList.map (·.toNat) := by
  have e (l s : ℕ) (hl : l < 25) (hs : s = 64 * l) : ln n s = (lane A l).toNat := hs ▸ ln_eq h l hl
  simp (disch := decide) only [lanes, parityN, thetaN, rhoN, chiN, 
    e 0 0 (by decide) rfl, e 1 64 (by decide) rfl, e 2 128 (by decide) rfl, e 3 192 (by decide) rfl, e 4 256 (by decide) rfl,
    e 5 320 (by decide) rfl, e 6 384 (by decide) rfl, e 7 448 (by decide) rfl, e 8 512 (by decide) rfl, e 9 576 (by decide) rfl,
    e 10 640 (by decide) rfl, e 11 704 (by decide) rfl, e 12 768 (by decide) rfl, e 13 832 (by decide) rfl,
    e 14 896 (by decide) rfl, e 15 960 (by decide) rfl, e 16 1024 (by decide) rfl, e 17 1088 (by decide) rfl,
    e 18 1152 (by decide) rfl, e 19 1216 (by decide) rfl, e 20 1280 (by decide) rfl, e 21 1344 (by decide) rfl,
    e 22 1408 (by decide) rfl, e 23 1472 (by decide) rfl, e 24 1536 (by decide) rfl,
    xor_eq, and_eq, flip_eq, rot_eq]
  rfl
theorem Rep.round {n A} (h : Rep n A) (c : Lane) : Rep (pack (lanes c.toNat n)) (round A c) := fun l hl z hz => by
  rw [lanes_eq h, pack_bit _ _ _ hz, ← quick_eq, lane]; simp [List.getD_eq_getElem?_getD]
noncomputable def turns (u : List ℕ) : ℕ → ℕ := u.rec id fun c _ r n => now (pack (lanes c n)) r
theorem Rep.turns (u : List Lane) {n A} (h : Rep n A) : Rep (turns (u.map (·.toNat)) n) (u.foldl Keccak.round A) := by
  induction u generalizing n A with
  | nil => exact h
  | cons c u ih =>
    have e : Twin.turns ((c :: u).map (·.toNat)) n = now (pack (lanes c.toNat n)) (Twin.turns (u.map (·.toNat))) := rfl
    rw [e, now_eq, List.foldl_cons]; exact ih (h.round c)
def cs : List ℕ := [0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000, 0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009, 0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a, 0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003, 0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a, 0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]
noncomputable def kf (n : ℕ) : ℕ := turns cs n
theorem Rep.kf {n A} (h : Rep n A) : Rep (kf n) (keccakF A) := by
  have e : cs = constants.map (·.toNat) := by decide +kernel
  rw [Twin.kf, e, constants_eq, keccakF_form]; exact h.turns _
theorem Rep.byte {n A} (h : Rep n A) (i : ℕ) (_ : i < 200) (b : Fin 256) : Rep (Nat.xor n (Nat.shiftLeft b.val (8 * i))) (xorByte A i b) := fun l hl z hz => by
  show _ = (n ^^^ b.val <<< (8 * i)).testBit _
  have hb (k) (hk : 8 ≤ k) : b.val.testBit k = false := Nat.testBit_lt_two_pow (b.isLt.trans_le (Nat.pow_le_pow_right (n := 2) (by omega) hk))
  rw [xorByte, lane_set, Nat.testBit_xor, Nat.testBit_shiftLeft, ← h l hl z hz]
  split_ifs with c
  · rw [c.1, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat]
    by_cases d : z < 8 * (i % 8)
    · simp [d, show ¬ 8 * i ≤ 64 * l + z by omega]
    · simp [d, hz, show 8 * i ≤ 64 * l + z by omega, show z - 8 * (i % 8) < 64 by omega, show 64 * l + z - 8 * i = z - 8 * (i % 8) by omega]
  · by_cases d : 8 * i ≤ 64 * l + z
    · simp [hb (64 * l + z - 8 * i) (by omega)]
    · simp [d]
noncomputable def mix (P : Bytes) : ℕ → ℕ → ℕ := P.rec (fun _ n => n) fun b _ r i n => r (Nat.succ i) (Nat.xor n (Nat.shiftLeft b.val (8 * i)))
theorem Rep.mix (P : Bytes) {i n A} (h : Rep n A) (hi : i + P.length ≤ 200) : Rep (mix P i n) ((P.zipIdx i).foldl (fun A x => xorByte A x.2 x.1) A) := by
  induction P generalizing i n A with
  | nil => exact h
  | cons b P ih => exact ih (h.byte i (by simp at hi; omega) b) (by simp at hi; omega)
theorem Rep.read {n A} (h : Rep n A) (i : ℕ) (hi : i < 200) : (readByte A i).val = n / 256 ^ i % 256 := Nat.eq_of_testBit_eq fun z => by
  show ((lane A (i / 8) >>> (8 * (i % 8))).toNat % 2 ^ 8).testBit z = (n / 256 ^ i % 2 ^ 8).testBit z
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, show 256 ^ i = 2 ^ (8 * i) by rw [pow_mul]; rfl, Nat.testBit_div_two_pow]
  by_cases c : z < 8
  · have : (lane A (i / 8) >>> (8 * (i % 8))).toNat.testBit z = (lane A (i / 8)).getLsbD (8 * (i % 8) + z) := BitVec.getLsbD_ushiftRight ..
    rw [this, h _ (by omega) _ (by omega)]; congr 2; omega
  · simp [c]
noncomputable def soak (r m : ℕ) : Bytes → ℕ → ℕ := m.rec (fun _ n => n) fun _ f P n => now (kf (mix (P.take r) 0 n)) (f (P.drop r))
theorem Rep.soak (r : ℕ) (hr : r ≤ 200) (m : ℕ) (P : Bytes) {n A} (h : Rep n A) :
    Rep (soak r m P n) ((List.range m).foldl (fun A i => keccakF (xorBlock A (part P (r * i) r))) A) := by
  induction m generalizing P n A with
  | zero => exact h
  | succ m ih =>
    have := ih (P.drop r) (h.mix (P.take r) (i := 0) (by simp; omega)).kf
    have e : Twin.soak r (m + 1) P n = now (Twin.kf (Twin.mix (P.take r) 0 n)) (Twin.soak r m (P.drop r)) := rfl
    rw [e, now_eq, List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
    simpa only [part, xorBlock, List.drop_drop, Nat.mul_zero, List.drop_zero, Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one, Nat.add_comm] using this
/-- The first m + 1 blocks, with the rest of the last state above them. -/
noncomputable def out (r m : ℕ) : ℕ → ℕ := m.rec id fun _ f n => n % 256 ^ r + 256 ^ r * now (kf n) f
theorem Rep.out (r : ℕ) (hr : 0 < r ∧ r ≤ 200) (m : ℕ) {n A} (h : Rep n A) (i : ℕ) (hi : i < r * (m + 1)) :
    (readByte (keccakF^[i / r] A) (i % r)).val = out r m n / 256 ^ i % 256 := by
  induction m generalizing n A i with
  | zero => rw [Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega : i < r)]; exact h.read i (by omega)
  | succ m ih =>
    have e : Twin.out r (m + 1) n = n % 256 ^ r + 256 ^ r * now (Twin.kf n) (Twin.out r m) := rfl
    rw [e, now_eq]
    by_cases c : i < r
    · obtain ⟨k, rfl⟩ : ∃ k, r = i + (k + 1) := ⟨r - i - 1, by omega⟩
      rw [Nat.div_eq_of_lt c, Nat.mod_eq_of_lt c, Function.iterate_zero, id, h.read i (by omega), pow_add, Nat.mul_assoc,
        Nat.add_mul_div_left _ _ (by positivity), Nat.mod_mul_right_div_self, pow_succ', Nat.mul_assoc, Nat.add_mul_mod_self_left, Nat.mod_mul_right_mod]
    · obtain ⟨k, rfl⟩ : ∃ k, i = r + k := ⟨i - r, by omega⟩
      rw [Nat.add_div_left _ hr.1, Nat.add_mod_left, Function.iterate_succ_apply, ih h.kf k (by rw [Nat.mul_succ] at hi; omega), pow_add, ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity)), Nat.zero_add]
theorem rep_zero : Rep 0 (Vector.replicate 25 0) := fun l hl z _ => by simp [lane, hl]
theorem mix_eq (P : Bytes) (i n : ℕ) : mix P i n = n ^^^ number P <<< (8 * i) := by
  induction P generalizing i n with
  | nil => simp [mix]
  | cons b P ih =>
    have e : number (b :: P) = b.val ^^^ number P <<< 8 := by
      refine Nat.eq_of_testBit_eq fun z => ?_
      rw [number_cons, add_comm, show 256 * number P = 2 ^ 8 * number P from rfl, Nat.testBit_two_pow_mul_add _ b.isLt,
        Nat.testBit_xor, Nat.testBit_shiftLeft]
      split_ifs with c
      · simp [show ¬ 8 ≤ z by omega]
      · simp [show 8 ≤ z by omega, Nat.testBit_lt_two_pow (b.isLt.trans_le (Nat.pow_le_pow_right (n := 2) (by omega) (not_lt.1 c)))]
    refine (ih (i + 1) (n ^^^ b.val <<< (8 * i))).trans ?_
    rw [e, Nat.shiftLeft_xor_distrib, ← Nat.shiftLeft_add, Nat.xor_assoc, mul_add, add_comm 8]
theorem number_split (P : Bytes) (r : ℕ) : number (P.take r) = number P % 256 ^ r ∧ number (P.drop r) = number P / 256 ^ r := by
  rcases le_total r P.length with h | h
  · have e := number_append (P.take r) (P.drop r)
    have l := number_lt (P.take r)
    rw [List.take_append_drop, List.length_take, min_eq_left h] at *
    rw [e, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by positivity), Nat.mod_eq_of_lt l, Nat.div_eq_of_lt l, zero_add]
    exact ⟨rfl, rfl⟩
  · have l := (number_lt P).trans_le (Nat.pow_le_pow_right (by norm_num) h)
    rw [List.take_of_length_le h, List.drop_of_length_le h, Nat.mod_eq_of_lt l, Nat.div_eq_of_lt l]
    exact ⟨rfl, rfl⟩
/-- The same on the number of the padded input. -/
noncomputable def soakN (r m : ℕ) : ℕ → ℕ → ℕ :=
  m.rec (fun _ n => n) fun _ f P n => now (kf (Nat.xor n (P % 256 ^ r))) fun n => now (P / 256 ^ r) fun P => f P n
theorem soakN_eq (r m : ℕ) (P : Bytes) (n : ℕ) : soakN r m (number P) n = soak r m P n := by
  induction m generalizing P n with
  | zero => rfl
  | succ m ih =>
    show now _ (fun n => now _ fun P => soakN r m P n) = now _ (soak r m (P.drop r))
    rw [now_eq, now_eq, now_eq, ← ih, mix_eq, (number_split P r).1, (number_split P r).2]; rfl
noncomputable def num (x : Bytes) : ℕ := x.rec 0 fun a _ r => Nat.add a.val (Nat.mul 256 r)
theorem num_eq (x : Bytes) : num x = number x := by
  induction x with
  | nil => rfl
  | cons a x ih => rw [number_cons, ← ih]; rfl
noncomputable def len (x : Bytes) : ℕ := x.rec 0 fun _ _ r => Nat.add r 1
theorem len_eq (x : Bytes) : len x = x.length := by
  induction x with
  | nil => rfl
  | cons a x ih => rw [List.length_cons, ← ih]; rfl
theorem number_pad (r : ℕ) (hr : 0 < r) (d : Fin 256) (hd : d.val < 128) (x : Bytes) : (pad r d x).length / r = x.length / r + 1 ∧
    number (pad r d x) = number x + 256 ^ x.length * (d + 128 * 256 ^ (r - x.length % r - 1)) := by
  have := Nat.mod_lt x.length hr
  have z (n : ℕ) : number (List.replicate n 0) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ, number_cons, ih]; rfl
  constructor
  · have : (pad r d x).length = r * (x.length / r + 1) := by
      have := Nat.div_add_mod x.length r
      simp only [pad, List.length_append, mul_add]; split_ifs <;> simp <;> omega
    rw [this, Nat.mul_div_cancel_left _ hr]
  · simp only [pad, number_append]
    split_ifs with h
    · rw [h, number_cons, Fin.val_add]; simp; omega
    · obtain ⟨n, e⟩ : ∃ n, r - x.length % r = n + 2 := ⟨r - x.length % r - 2, by omega⟩
      rw [e, List.cons_append, number_cons, number_append, z, number_cons]
      simp [pow_succ]; ring
/-- The first m blocks of the output, as a number, with the rest of the last state above them. -/
noncomputable def stream (r : ℕ) (d : Fin 256) (x : Bytes) (m : ℕ) : ℕ := now (num x) fun S => now (len x) fun n =>
  now (soakN r (n / r + 1) (S + 256 ^ n * (d + 128 * 256 ^ (r - n % r - 1))) 0) (out r (m - 1))
theorem sponge_eq (r : ℕ) (hr : 0 < r ∧ r ≤ 200) (d : Fin 256) (hd : d.val < 128) (x m i) (hi : i < r * m) :
    (sponge r d x i).val = stream r d x m / 256 ^ i % 256 := by
  obtain ⟨a, b⟩ := number_pad r hr.1 d hd x
  rw [stream, now_eq, now_eq, now_eq, len_eq, num_eq, ← a, ← b, soakN_eq, sponge]
  exact (rep_zero.soak r hr.2 _ _).out r hr _ i (by cases m <;> simp_all)
noncomputable def hN (x : Bytes) (m : ℕ) : ℕ := stream 136 0x1F x m
noncomputable def gN (x : Bytes) (m : ℕ) : ℕ := stream 168 0x1F x m
theorem G_eq (x : Bytes) (m i : ℕ) (hi : i < 168 * m) : (real.G x i).val = gN x m / 256 ^ i % 256 := by
  rw [real, shake128]; exact sponge_eq 168 (by omega) _ (by decide) x m i hi
theorem h_eq (x : Bytes) (m n : ℕ) (h : n ≤ 136 * m) : real.h x n = integerToBytes (hN x m) n :=
  List.ext_getElem (by simp [Xof.h, integerToBytes]) fun i h1 _ => Fin.ext (by
    have hi : i < n := by simpa [Xof.h] using h1
    simp only [Xof.h, real, shake256, integerToBytes, List.getElem_ofFn, List.getElem_map, List.getElem_range]
    exact sponge_eq 136 (by omega) _ (by decide) x m i (by omega))
theorem sha3_eq (x : Bytes) : sha3 32 x = integerToBytes (stream 136 0x06 x 1) 32 :=
  List.ext_getElem (by simp [sha3, integerToBytes]) fun i h1 _ => Fin.ext (by
    have hi : i < 32 := by simpa [sha3] using h1
    simp only [sha3, integerToBytes, List.getElem_ofFn, List.getElem_map, List.getElem_range]
    exact sponge_eq 136 (by omega) _ (by decide) x 1 i (by omega))

end Fips204.Twin
