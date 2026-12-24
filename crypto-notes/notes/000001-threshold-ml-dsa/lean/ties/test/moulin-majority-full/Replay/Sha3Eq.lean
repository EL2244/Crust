import Common.Basic
import Refine.MoulinMajorityFull.Proof.Keccak.Spec
import Refine.MoulinMajorityFull.Proof.SpongeSpec
import Refine.MoulinMajorityFull.Proof.StreamXof
import Replay.Sha3Round
import Moulin.Proof.Members.Game
/-! # The fast sponge gives the bytes of the specification's sponge -/
namespace Replay.Sha3
open Common Rust
open Shared.Games.Roster (field)
open Refine.MoulinMajorityFull.Keccak.Spec (Lane State lane keccakF readByte xorByte xorBlock)
open Refine.MoulinMajorityFull

/-! ## Byte arrays as lists -/
def view (b : ByteArray) : Bytes := b.data.toList.map fin8
theorem view_empty : view .empty = [] := rfl
theorem view_push (b : ByteArray) (x : UInt8) : view (b.push x) = view b ++ [fin8 x] := by simp [view, ByteArray.push]
theorem view_length (b : ByteArray) : (view b).length = b.size := by simp [view]
theorem view_append (a b : ByteArray) : view (a ++ b) = view a ++ view b := by simp [view]
theorem get_view (b : ByteArray) (i : ℕ) : fin8 (b.get! i) = (view b).getD i 0 := by
  obtain ⟨d⟩ := b
  show fin8 d[i]! = _
  by_cases h : i < d.size
  · simp [view, h, List.getD_eq_getElem?_getD]
  · simp [view, h, List.getD_eq_getElem?_getD]; rfl
theorem fin8_of (x : Fin 256) : fin8 x.val.toUInt8 = x := Fin.ext (by simp [fin8])
theorem view_pushAll : ∀ (l : Bytes) (b : ByteArray), view (pushAll l b) = view b ++ l
  | [], b => by simp [pushAll]
  | x :: l, b => by rw [pushAll, view_pushAll l, view_push, fin8_of]; simp
theorem view_ofBytes (l : Bytes) : view (ofBytes l) = l := by rw [ofBytes, view_pushAll, view_empty]; rfl
theorem consAll_eq (b : ByteArray) : ∀ k l, consAll b k l = (List.range k).map (fun i => (view b).getD i 0) ++ l
  | 0, l => rfl
  | k + 1, l => by rw [consAll, consAll_eq b k, get_view, List.range_succ]; simp
theorem toBytes_eq (b : ByteArray) : toBytes b = view b := by
  rw [toBytes, consAll_eq, List.append_nil, ← view_length]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getD_eq_getElem?_getD, h2]
theorem view_extract (b : ByteArray) (n : ℕ) : view (b.extract 0 n) = (view b).take n := by
  simp [view, ByteArray.data_extract, List.map_take]

/-! ## Padding -/
theorem view_zeros : ∀ k b, view (zeros k b) = view b ++ List.replicate k 0
  | 0, b => by simp [zeros]
  | k + 1, b => by rw [zeros, view_zeros k, view_push, List.replicate_succ]; simp; rfl
theorem fin8_add (a b : UInt8) : fin8 (a + b) = fin8 a + fin8 b := Fin.ext (by simp [fin8, Fin.val_add])
theorem view_pad (r : ℕ) (d : UInt8) (m : ByteArray) : view (pad r d m) = Keccak.pad r (fin8 d) (view m) := by
  unfold pad Keccak.pad
  rw [view_length]
  dsimp only
  split
  · rw [view_push, fin8_add]; rfl
  · rw [view_push, view_zeros, view_push]; simp; rfl

/-! ## A block enters the state -/
/-- The first n bytes of lane l of the bytes f. -/
def part (f : ℕ → Fin 256) (l : ℕ) : ℕ → Keccak.Spec.Lane
  | 0 => 0
  | n + 1 => part f l n ^^^ BitVec.ofNat 64 (f (8 * l + n)) <<< (8 * n)
theorem part_congr {f g : ℕ → Fin 256} {l l' : ℕ} : ∀ n, (∀ k < n, f (8 * l + k) = g (8 * l' + k)) → part f l n = part g l' n
  | 0, _ => rfl
  | n + 1, h => by rw [part, part, part_congr n fun k hk => h k (by omega), h n (by omega)]
theorem part_zero (l : ℕ) : ∀ n, part (fun _ => 0) l n = 0
  | 0 => rfl
  | n + 1 => by simp [part, part_zero l n]
theorem part_snoc (P : Bytes) (b : Fin 256) (l : ℕ) : ∀ n, part ((P ++ [b]).getD · 0) l n = part (P.getD · 0) l n ^^^
    if 8 * l ≤ P.length ∧ P.length < 8 * l + n then BitVec.ofNat 64 b <<< (8 * (P.length - 8 * l)) else 0
  | 0 => by rw [if_neg (by omega)]; simp [part]
  | n + 1 => by
    rw [part, part, part_snoc P b l n]
    rcases Nat.lt_trichotomy (8 * l + n) P.length with h | h | h
    · rw [if_neg (by omega), if_neg (by omega), List.getD_append _ _ _ _ h]; simp
    · rw [if_neg (by omega), if_pos (by omega), h, List.getD_eq_default P _ (le_refl _), show P.length - 8 * l = n by omega]
      simp [List.getD_eq_getElem?_getD]
    · rw [List.getD_eq_default (P ++ [b]) _ (by simp; omega), List.getD_eq_default P _ h.le]
      by_cases c : 8 * l ≤ P.length
      · rw [if_pos ⟨c, h⟩, if_pos ⟨c, by omega⟩]; simp
      · rw [if_neg (by omega), if_neg (by omega)]; simp
theorem lane_xorByte (A : Keccak.Spec.State) (i : ℕ) (b : Fin 256) {l : ℕ} (h : l < 25) :
    Keccak.Spec.lane (Keccak.Spec.xorByte A i b) l = Keccak.Spec.lane A l ^^^ if i / 8 = l then BitVec.ofNat 64 b <<< (8 * (i % 8)) else 0 := by
  unfold Keccak.Spec.xorByte
  split
  · next e => subst e; simp [Keccak.Spec.lane, h]
  · next e => simp [Keccak.Spec.lane, h, e]
theorem lane_xorBlock (A : Keccak.Spec.State) (P : Bytes) {l : ℕ} (h : l < 25) : Keccak.Spec.lane (Keccak.Spec.xorBlock A P) l = Keccak.Spec.lane A l ^^^ part (P.getD · 0) l 8 := by
  induction P using List.reverseRecOn with
  | nil => simp [Keccak.Spec.xorBlock, part_zero]
  | append_singleton P b ih =>
    have e : Keccak.Spec.xorBlock A (P ++ [b]) = Keccak.Spec.xorByte (Keccak.Spec.xorBlock A P) P.length b := by simp [Keccak.Spec.xorBlock, List.zipIdx_append]
    rw [e, lane_xorByte _ _ _ h, ih, part_snoc, BitVec.xor_assoc]
    congr 2
    by_cases c : P.length / 8 = l
    · rw [if_pos c, if_pos (by omega), show P.length - 8 * l = P.length % 8 by omega]
    · rw [if_neg c, if_neg (by omega)]
theorem widen (x : UInt8) : x.toUInt64.toBitVec = BitVec.ofNat 64 (fin8 x) := by
  apply BitVec.eq_of_toNat_eq
  have := x.toNat_lt
  simp [fin8]
theorem shifted (x n : UInt64) (h : n.toNat < 64) : (x <<< n).toBitVec = x.toBitVec <<< n.toNat := by
  rw [UInt64.toBitVec_shiftLeft, BitVec.shiftLeft_eq', BitVec.toNat_umod]
  exact congrArg _ (Nat.mod_eq_of_lt h)
theorem word_eq (b : ByteArray) (i : ℕ) : (word b i).toBitVec = part (fun j => (view b).getD (i + j) 0) 0 8 := by
  simp only [word, UInt64.toBitVec_xor, part, ← get_view]
  rw [shifted _ 8 (by decide), shifted _ 16 (by decide), shifted _ 24 (by decide), shifted _ 32 (by decide),
    shifted _ 40 (by decide), shifted _ 48 (by decide), shifted _ 56 (by decide)]
  simp only [widen, BitVec.ofNat_eq_ofNat, BitVec.zero_xor, Nat.mul_zero, Nat.add_zero, Nat.zero_add, BitVec.shiftLeft_zero]
  rfl
theorem get_xorLanes (s : St) (b : ByteArray) (i n : ℕ) {l : ℕ} (h : l < 25) :
    (xorLanes s b i n).get l = s.get l ^^^ laneIn b i n l := by
  interval_cases l <;> rfl
theorem xorLanes_eq (s : St) (b : ByteArray) (i n : ℕ) : (xorLanes s b i n).vec = Keccak.Spec.xorBlock s.vec (Shared.Games.Roster.field (view b) i (8 * n)) := by
  refine state_ext fun l hl => ?_
  rw [lane_xorBlock _ _ hl, vec_lane, vec_lane, get_xorLanes _ _ _ _ hl, UInt64.toBitVec_xor, laneIn]
  congr 1
  split
  · next c =>
    rw [word_eq]
    refine part_congr 8 fun k hk => ?_
    simp only [Shared.Games.Roster.field, List.getD_eq_getElem?_getD]
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop]
    congr 2; omega
  · next c =>
    rw [show (0 : UInt64).toBitVec = 0 from rfl, ← part_zero l 8]
    refine part_congr 8 fun k hk => ?_
    rw [List.getD_eq_default _ _ (by simp only [Shared.Games.Roster.field, List.length_take]; omega)]

theorem absorbFrom_eq (n : ℕ) (p : ByteArray) : ∀ k i s, (absorbFrom n p k i s).vec =
    (List.range' i k).foldl (fun A i => Keccak.Spec.keccakF (Keccak.Spec.xorBlock A (Shared.Games.Roster.field (view p) (8 * n * i) (8 * n)))) s.vec
  | 0, _, _ => rfl
  | k + 1, i, s => by rw [absorbFrom, absorbFrom_eq n p k, List.range'_succ, List.foldl_cons, permute_eq, xorLanes_eq]
theorem zero_vec : St.zero.vec = Vector.replicate 25 0 := by
  refine state_ext fun l hl => ?_
  rw [vec_lane]
  interval_cases l <;> rfl
theorem absorbed_eq (n : ℕ) (d : UInt8) (m : ByteArray) :
    (absorbed n d m).vec = Keccak.absorb (8 * n) (Keccak.pad (8 * n) (fin8 d) (view m)) := by
  rw [absorbed, absorbFrom_eq, Keccak.absorb, zero_vec, ← view_length, view_pad, List.range_eq_range']
  rfl

/-! ## Bytes leave the state -/
theorem low (w : UInt64) (k : ℕ) (h : k < 8) : fin8 (w >>> (8 * k).toUInt64).toUInt8 = .ofNat 256 (w.toBitVec >>> (8 * k)).toNat := by
  apply Fin.ext
  have e : (8 * k) % 2 ^ 64 % 64 = 8 * k := by omega
  simp only [fin8, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.toUInt64_eq, UInt64.toNat_ofNat', e, Fin.val_ofNat,
    BitVec.toNat_ushiftRight, UInt64.toNat_toBitVec]
theorem byte_eq (s : St) (j : ℕ) : fin8 (s.byte j) = Keccak.Spec.readByte s.vec j := by
  rw [St.byte, low _ _ (Nat.mod_lt _ (by omega)), Keccak.Spec.readByte, vec_lane]
theorem iterate_eq : ∀ k (s : St), (permute^[k] s).vec = Keccak.Spec.keccakF^[k] s.vec
  | 0, _ => rfl
  | k + 1, s => by rw [Function.iterate_succ_apply, Function.iterate_succ_apply, iterate_eq k, permute_eq]
/-- Byte i of the sponge, at a rate of n lanes. -/
theorem sponge_eq (n : ℕ) (d : UInt8) (m : ByteArray) (i : ℕ) :
    Keccak.sponge (8 * n) (fin8 d) (view m) i = fin8 ((permute^[i / (8 * n)] (absorbed n d m)).byte (i % (8 * n))) := by
  rw [byte_eq, iterate_eq, absorbed_eq, Keccak.sponge]

theorem view_pushWord (b : ByteArray) (s : St) (l : ℕ) :
    view (pushWord b (s.get l)) = view b ++ (List.range 8).map fun k => Keccak.Spec.readByte s.vec (8 * l + k) := by
  have e (k : ℕ) (h : k < 8) : Keccak.Spec.readByte s.vec (8 * l + k) = fin8 (s.get l >>> (8 * k).toUInt64).toUInt8 := by
    rw [low _ _ h, Keccak.Spec.readByte, vec_lane, show (8 * l + k) / 8 = l by omega, show (8 * l + k) % 8 = k by omega]
  rw [List.map_congr_left fun k hk => e k (List.mem_range.1 hk)]
  simp only [pushWord, view_push, List.append_assoc]
  congr 1
theorem view_pushLanes (s : St) : ∀ k l b, view (pushLanes s k l b) = view b ++ (List.range (8 * k)).map fun j => Keccak.Spec.readByte s.vec (8 * l + j)
  | 0, _, _ => by simp [pushLanes]
  | k + 1, l, b => by
    rw [pushLanes, view_pushLanes s k, view_pushWord, List.append_assoc, show 8 * (k + 1) = 8 + 8 * k by omega, List.range_add,
      List.map_append, List.map_map]
    congr 2
    exact List.map_congr_left fun j _ => congrArg _ (by dsimp only; omega)
theorem squeeze_state (n : ℕ) : ∀ k s b, (squeeze n k s b).1 = permute^[k] s
  | 0, _, _ => rfl
  | k + 1, s, b => by rw [squeeze, squeeze_state n k, Function.iterate_succ_apply]
theorem view_squeeze (n : ℕ) (hn : 0 < n) : ∀ k s b, view (squeeze n k s b).2 =
    view b ++ (List.range (8 * n * k)).map fun i => Keccak.Spec.readByte (Keccak.Spec.keccakF^[i / (8 * n)] s.vec) (i % (8 * n))
  | 0, _, _ => by simp [squeeze]
  | k + 1, s, b => by
    rw [squeeze, view_squeeze n hn k, view_pushLanes, List.append_assoc, show 8 * n * (k + 1) = 8 * n + 8 * n * k by ring,
      List.range_add, List.map_append, List.map_map]
    refine congrArg (view b ++ ·) (congrArg₂ (· ++ ·) ?_ ?_)
    · refine List.map_congr_left fun j hj => ?_
      have := List.mem_range.1 hj
      rw [Nat.div_eq_of_lt this, Nat.mod_eq_of_lt this]; simp
    · refine List.map_congr_left fun j _ => ?_
      simp only [Function.comp]
      rw [Nat.add_div_left _ (by omega), Nat.add_mod_left, Function.iterate_succ_apply, permute_eq]
/-- k blocks of output from the absorbed state are the sponge's first bytes. -/
theorem squeeze_first (n : ℕ) (hn : 0 < n) (d : UInt8) (m : ByteArray) (k : ℕ) :
    view (squeeze n k (absorbed n d m) .empty).2 = Xof.first (Keccak.sponge (8 * n) (fin8 d) (view m)) (8 * n * k) := by
  rw [view_squeeze n hn, view_empty, List.nil_append, absorbed_eq, Fips204.Keccak.sponge_fun]; rfl
theorem take_first (t : Xof) {a b : ℕ} (h : a ≤ b) : (Xof.first t b).take a = Xof.first t a := by
  simp [Xof.first, ← List.map_take, List.take_range, Nat.min_eq_left h]
theorem output_eq (n : ℕ) (hn : 0 < n) (d : UInt8) (m : ByteArray) (len : ℕ) :
    view (output n d m len) = Xof.first (Keccak.sponge (8 * n) (fin8 d) (view m)) len := by
  unfold output
  dsimp only
  split
  · next h =>
    have := squeeze_first n hn d m 1
    rw [view_extract, show pushLanes (absorbed n d m) n 0 .empty = (squeeze n 1 (absorbed n d m) .empty).2 from rfl, this,
      take_first _ (by omega)]
  · rw [view_extract, squeeze_first n hn, take_first _ (Nat.lt_mul_div_succ len (by omega)).le]

theorem shake256_eq (m : ByteArray) (len : ℕ) : view (shake256 m len) = Xof.first (Keccak.shake256 (view m)) len := by
  rw [Keccak.shake256]; exact output_eq 17 (by omega) 0x1F m len
theorem shake128_eq (m : ByteArray) (len : ℕ) : view (shake128 m len) = Xof.first (Keccak.shake128 (view m)) len := by
  rw [Keccak.shake128]; exact output_eq 21 (by omega) 0x1F m len
theorem sha3_512_eq (m : ByteArray) (i : Fin 64) : fin8 ((sha3_512 m).get! i.val) = Keccak.sha3 (view m) i := by
  rw [get_view, sha3_512, output_eq 9 (by omega)]
  simp [Xof.first, List.getD_eq_getElem?_getD, Keccak.sha3]; rfl
end Replay.Sha3
