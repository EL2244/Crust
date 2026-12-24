import SpendWindowRules.RecordChain
import Forms.TurboShake
/-! The trees' hash on bytes: TurboSHAKE128 (RFC 9861) on one block, with 32 bytes of output.
Byte strings are little-endian numbers. -/
set_option exponentiation.threshold 2000
namespace SpendWindowRules

open Standards Standards.Rfc9861 in
/-- TurboSHAKE128 of the len < 168 low bytes of m, with a domain byte d from 01 to 7F; 0 for other len and d -/
def turbo (m len d : Nat) : Word :=
  if h : len < 168 ∧ d < 256 ∧ IsSeparator (.ofNat 8 d) then
    .ofNat 256 (natOfBytesLE (TurboSHAKE128 (bytesLE (n := len) (.ofNat _ m)) (.ofNat 8 d) 32 h.2.2))
  else 0

/-! The form on numbers, which the kernel evaluates. -/
namespace Fast
def roundConstants : List Nat := [0x000000008000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003,
  0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A, 0x8000000080008081,
  0x8000000000008080, 0x0000000080000001, 0x8000000080008008]
def offsets : List Nat := [0,1,62,28,27,36,44,6,55,20,3,10,43,25,39,41,45,15,21,8,18,2,61,56,14]
def lane (s i : Nat) : Nat := (s >>> (64*i)) % 2^64
def lanes (f : Nat → Nat) : Nat := (List.range 25).foldr (fun i r => r <<< 64 ||| f i) 0
def rotl (x n : Nat) : Nat := (x <<< n ||| x >>> (64 - n)) % 2^64
def theta (s : Nat) : Nat :=
  let c := lanes fun x => if x < 5 then lane s x ^^^ lane s (x+5) ^^^ lane s (x+10) ^^^ lane s (x+15) ^^^ lane s (x+20) else 0
  lanes fun i => lane s i ^^^ lane c ((i+4) % 5) ^^^ rotl (lane c ((i+1) % 5)) 1
def rhoPi (s : Nat) : Nat := lanes fun j => let i := (j%5 + 3*(j/5)) % 5 + 5*(j%5); rotl (lane s i) (offsets.getD i 0)
def chi (s : Nat) : Nat :=
  lanes fun i => lane s i ^^^ ((lane s (i/5*5 + (i+1)%5) ^^^ (2^64 - 1)) &&& lane s (i/5*5 + (i+2)%5))
/-- Keccak-p[1600, 12] -/
def keccak12 (s : Nat) : Nat := roundConstants.foldl (fun s k => chi (rhoPi (theta s)) ^^^ k) s
def block (m len d : Nat) : Word := .ofNat 256 (keccak12 (m ^^^ d <<< (8*len) ^^^ 0x80 <<< (8*167)))
def turbo (m len d : Nat) : Word :=
  if len < 168 ∧ d < 256 ∧ Standards.Rfc9861.IsSeparator (.ofNat 8 d) then block (m % 2^(8*len)) len d else 0

open Standards Standards.Fips202 Standards.Rfc9861 Agree Agree.Lanes
theorem keccak12_eq (s : Nat) : str (nat (keccak12 s)) = KECCAK_p 1600 12 (str (nat s)) := by
  have lt (s i) : lane s i < 2 ^ 64 := Nat.mod_lt _ (by decide)
  have lt' (x n) : rotl x n < 2 ^ 64 := Nat.mod_lt _ (by decide)
  have x5 (s a b c d e) : lane s a ^^^ lane s b ^^^ lane s c ^^^ lane s d ^^^ lane s e < 2 ^ 64 := by
    iterate 4 refine Nat.xor_lt_two_pow ?_ (lt ..)
    exact lt ..
  have pk {f : Nat → Nat} (h : ∀ i, f i < 2 ^ 64) {j z} (hj : j < 25) (hz : z < 64) :
      nat (Fast.lanes f) j z = (f j).testBit z :=
    nat_foldr (f := f) (fun _ _ => h _)
      (fun _ _ s => by rw [← Nat.shiftLeft_add_eq_or_of_lt (h _), Nat.shiftLeft_eq, Nat.mul_comm]) hj hz
  have ln (s i) {z} (hz : z < 64) : (lane s i).testBit z = nat s i z := testBit_lane _ _ hz
  refine (foldl_eq nat id _ (fun _ => True) (fun s c _ hc => ⟨trivial, ?_⟩) (n := 12) (by decide) (by decide) s trivial).2
  refine round_of (t := nat (Fast.theta s)) (b := nat (Fast.rhoPi (Fast.theta s)))
    (fun j hj z hz => ?_) (fun j hj z hz => ?_) fun j hj z hz => ?_
  · have col {x z} (hz : z < 64) : nat (Fast.lanes fun x => if x < 5 then lane s x ^^^ lane s (x + 5) ^^^
        lane s (x + 10) ^^^ lane s (x + 15) ^^^ lane s (x + 20) else 0) (x % 5) z = column (nat s) (x % 5) z := by
      rw [pk (fun _ => by split; exact x5 ..; decide) (by omega) hz, if_pos (by omega)]
      simp only [Nat.testBit_xor, ln _ _ hz, column]
    rw [Fast.theta, pk (fun _ => Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (lt ..) (lt ..)) (lt' ..)) hj hz, Nat.testBit_xor,
      Nat.testBit_xor, rotl, testBit_rotl (lt ..) (by omega) hz, ln _ _ hz, ln _ _ hz, ln _ _ (by omega),
      col hz, col (by omega), Lanes.theta]
  · rw [Fast.rhoPi, pk (fun _ => lt' ..) hj hz]
    exact (testBit_rotl (lt ..) (Keccak.offsets_lt _ (source_lt j)) hz).trans (ln _ _ (by omega))
  · rw [nat_xor_constant _ (c := c) hc, Fast.chi,
      pk (fun _ => Nat.xor_lt_two_pow (lt ..) (Nat.and_lt_two_pow _ (lt ..))) hj hz]
    simp only [Nat.testBit_xor, Nat.testBit_and, ln _ _ hz, Nat.testBit_two_pow_sub_one, hz, decide_true,
      Bool.xor_true, Lanes.chi, id]

theorem block_eq (M : Bytes) (hM : M.length < 168) (D : Byte) (hD : IsSeparator D) :
    (block (natOfBytesLE M) M.length D.toNat).toNat = natOfBytesLE (TurboSHAKE128 M D 32 hD) := by
  refine eq_natOfBytesLE (BitVec.isLt _) fun i hi j hj => ?_
  show (TurboSHAKE 168 _ _ 32 (by decide))[i].getLsbD j = _
  rw [TurboShake.one_block (S := str (nat (natOfBytesLE M ^^^ D.toNat <<< (8 * M.length) ^^^ 0x80 <<< (8 * 167)))) _ hM D
    (fun i hi => ?_) hi (by omega) hj, ← keccak12_eq, getElem_str_nat, block, BitVec.toNat_ofNat,
    Nat.testBit_mod_two_pow, decide_eq_true (by omega), Bool.true_and]
  have one (b : Byte) (k : Nat) : (b.toNat <<< (8 * k)).testBit i =
      ((List.replicate k 0 ++ [b]).getD (i / 8) 0).getLsbD (i % 8) := by
    rw [← testBit_natOfBytesLE, natOfBytesLE_append, natOfBytesLE_zeros]; simp [natOfBytesLE]
  have := A.getD_ending M D (167 - M.length) (i / 8)
  rw [getElem_str_nat, Nat.testBit_xor, Nat.testBit_xor, testBit_natOfBytesLE, one, show 0x80 = (0x80 : Byte).toNat from rfl, one, pad_eq, val_mod,
    show (-(M.length + 1 : Int) % (168 : Nat)).toNat = 167 - M.length by omega, List.getD_eq_getElem?_getD (l := M ++ _),
    ← this, show M.length + (167 - M.length) = 167 by omega, BitVec.getLsbD_xor]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append, List.length_replicate, List.getElem?_replicate]
  by_cases c : i / 8 < 168
  · by_cases c' : i / 8 < M.length <;> simp [c, c']
  · simp [c, show ¬ i / 8 < M.length by omega, show ¬ i / 8 < 167 by omega, show ¬ i / 8 - 167 = 0 by omega,
      show ¬ i / 8 - M.length = 0 by omega, List.getElem?_cons]
end Fast

open Standards Agree.Lanes in
@[csimp] theorem turbo_eq_fast : @turbo = @Fast.turbo := by
  funext m len d
  rw [turbo, Fast.turbo]
  split
  next h =>
    have e : m % 2^(8*len) = natOfBytesLE (bytesLE (n := len) (.ofNat _ m)).toList :=
      eq_natOfBytesLE (Nat.mod_lt _ (Nat.two_pow_pos _)) fun i hi j hj => by
        simp [bytesLE, hj, BitVec.getLsbD_ofNat, Nat.testBit_mod_two_pow, -BitVec.getLsbD_eq_getElem]
    rw [← Fast.block_eq _ (by simpa using h.1), ← e, BitVec.ofNat_toNat, BitVec.setWidth_eq, Vector.length_toList,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt h.2.1]
  next => rfl

/-- The number whose little-endian bytes are the n bytes of x, read from the left. -/
def fromHex (n x : Nat) : Nat := (List.range n).foldl (fun r i => r * 256 + x >>> (8*i) % 256) 0
/-- The pattern message of RFC 9861, for n ≤ 251 bytes -/
def ptn (n : Nat) : Nat := (List.range n).foldr (fun i r => r * 256 + i) 0
/-- Vectors of RFC 9861, section 5. -/
theorem turbo_rfc :
    (turbo 0 0 0x1F).toNat = fromHex 32 0x1E415F1C5983AFF2169217277D17BB538CD945A397DDEC541F1CE41AF2C1B74C ∧
    (turbo (ptn 17) 17 0x1F).toNat = fromHex 32 0x9C97D036A3BAC819DB70EDE0CA554EC6E4C2A1A4FFBFD9EC269CA6A111161233 := by
  rw [turbo_eq_fast]; decide +kernel

def Quad.pack (q : Quad) : Nat := q.a.toNat + (q.b.toNat + (q.c.toNat + q.d.toNat * 2^256) * 2^256) * 2^256
/-- key (32 bytes), four words (128 bytes), position (7 bytes) -/
def message (key : Word) (q : Quad) (pos : Nat) : Nat := key.toNat + (q.pack + pos * 2^1024) * 2^256
/-- The domain byte and the 167 bytes of a call, under the trees' key P -/
def Call.block (P : Word) : Call → Nat × Nat
  | .leaf q => (0x2B, message P q (4 * 2^48))
  | .node q => (0x2B, message P q (5 * 2^48))
  | .record prev q f lo => (0x2C, message prev q (f.toNat + lo.toNat * 2^24))
def hashBlock (x : Nat × Nat) : Word := turbo x.2 167 x.1
/-- The hash H of section 3 -/
def treeHash (P : Word) (c : Call) : Word := hashBlock (c.block P)
theorem treeHash_fast : treeHash = fun P c => Fast.turbo (c.block P).2 167 (c.block P).1 := turbo_eq_fast ▸ rfl

theorem split_inj {m a b a' b' : Nat} (h : a < m) (h' : a' < m) (e : a + b * m = a' + b' * m) : a = a' ∧ b = b' := by
  have k := congrArg (· % m) e
  simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt h'] at k
  subst k
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_left_cancel e)⟩
theorem split_lt {m n a b : Nat} (h : a < m) (k : b < n) : a + b * m < n * m :=
  Nat.lt_of_lt_of_le (by rw [Nat.succ_mul]; omega) (Nat.mul_le_mul_right m (Nat.succ_le_of_lt k))
theorem Quad.pack_lt (q : Quad) : q.pack < 2^1024 :=
  split_lt q.a.isLt (split_lt q.b.isLt (split_lt q.c.isLt q.d.isLt))
theorem message_inj {k k' : Word} {q q' : Quad} {p p' : Nat} (e : message k q p = message k' q' p') : k = k' ∧ q = q' ∧ p = p' := by
  obtain ⟨e0, e⟩ := split_inj k.isLt k'.isLt e
  obtain ⟨e, e5⟩ := split_inj q.pack_lt q'.pack_lt e
  obtain ⟨e1, e⟩ := split_inj q.a.isLt q'.a.isLt e
  obtain ⟨e2, e⟩ := split_inj q.b.isLt q'.b.isLt e
  obtain ⟨e3, e4⟩ := split_inj q.c.isLt q'.c.isLt e
  cases q; cases q'
  exact ⟨BitVec.eq_of_toNat_eq e0, by simp only [Quad.mk.injEq]; exact ⟨BitVec.eq_of_toNat_eq e1, BitVec.eq_of_toNat_eq e2,
    BitVec.eq_of_toNat_eq e3, BitVec.eq_of_toNat_eq e4⟩, e5⟩
/-- Different calls are different inputs. -/
theorem block_inj (P : Word) {x y : Call} (e : x.block P = y.block P) : x = y := by
  have e1 := congrArg Prod.fst e; have e2 := congrArg Prod.snd e
  cases x <;> cases y <;> simp only [Call.block] at e1 e2 <;> try omega
  all_goals obtain ⟨a, b, c⟩ := message_inj e2
  · rw [b]
  · omega
  · omega
  · rw [b]
  · next f lo _ _ f' lo' =>
    obtain ⟨c1, c2⟩ := split_inj f.isLt f'.isLt c
    rw [a, b, BitVec.eq_of_toNat_eq c1, BitVec.eq_of_toNat_eq c2]
/-- Every message fits in 167 bytes. -/
theorem block_lt (P : Word) (x : Call) : (x.block P).2 < 2^(8*167) := by
  have k : ∀ (k : Word) (q : Quad) p, p < 2^56 → message k q p < 2^(8*167) := fun k q p l => split_lt k.isLt (split_lt q.pack_lt l)
  cases x with
  | leaf q => exact k _ _ _ (by omega)
  | node q => exact k _ _ _ (by omega)
  | record prev q f lo => exact k _ _ _ (by have := f.isLt; have := lo.isLt; omega)

/-- An input x of the spender's reads is a preimage of 0 under TurboSHAKE128, or collides with an input of the validators. -/
def Broken (P : Word) (Honest : Call → Prop) (rs : List Read) : Prop := ∃ x ∈ rs.flatMap Read.calls,
  hashBlock (x.block P) = 0 ∨ ∃ y, Honest y ∧ y.block P ≠ x.block P ∧ hashBlock (y.block P) = hashBlock (x.block P)
theorem broken_of {P Honest} {rs : List Read} (c : ∃ x ∈ rs.flatMap Read.calls, Clash (treeHash P) Honest x) : Broken P Honest rs :=
  c.imp fun _ c => ⟨c.1, c.2.imp_right fun ⟨y, u, v, z⟩ => ⟨y, u, fun e => v (block_inj P e), z⟩⟩

variable {E L b : Nat} {P : Word} {nf : Nat → Word} {p q : List (Op Word)} {a1 a2 : Act Word} {s s' : St Word Quad} {rs : List Read}
/-- Theorem 1(i) on bytes, one-word rule. -/
theorem oneWord_double_spend (h : 1 < E) (l : L < E) : let S := oneWord E L; let H := treeHash P; let e := (a2.h - L) / E
    run S (tops H) init (p ++ .act a1 :: q) = some s → step S (tops H) s (.act a2) = some s' → Shows S nf a1 → Shows S nf a2 →
    b ≤ a1.h / E → s.recs.length ≤ 2^24 → passes H nf b (chain H oneSpine s.recs e) e rs = true →
    Broken P (Honest H oneSpine S s) rs :=
  fun r1 r2 s1 s2 hb small ps => broken_of (oneWord_second_spend (uniClock_ok h (Nat.le_of_lt l)) r1 r2 s1 s2 hb small ps)
/-- Theorem 1(i) on bytes, two-word rule. -/
theorem twoWord_double_spend (l : L < E) : let S := twoWord E L; let H := treeHash P; let e := a2.h / E
    run S (tops H) init (p ++ .act a1 :: q) = some s → step S (tops H) s (.act a2) = some s' → Shows S nf a1 → Shows S nf a2 →
    b ≤ a1.h / E → s.recs.length ≤ 2^24 → passes H nf b (chain H twoSpine s.recs (e - 1)) (e - 1) rs = true →
    Broken P (Honest H twoSpine S s) rs :=
  fun r1 r2 s1 s2 hb small ps => broken_of (twoWord_second_spend l r1 r2 s1 s2 hb small ps)

end SpendWindowRules
