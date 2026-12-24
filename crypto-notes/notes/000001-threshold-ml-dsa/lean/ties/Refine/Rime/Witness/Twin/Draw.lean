import Refine.Rime.Witness.Twin.Base
/-! # Blocks of F, pieces and coins on natural numbers -/
namespace RimeTwin
open Common Finset Fips204.Twin Fips204.Keccak
open Fips204.Pack (number joined number_append number_cons number_lt pow256)
open Fips204 (integerToBytes joined_digit joined_lt)
open Rime (Strings stockPiece)
set_option exponentiation.threshold 2000

/-! ## KMACXOF256 under one key and label -/
def nameBlock : Bytes := [1, 136, 1, 32, 75, 77, 65, 67, 1, 32, 114, 105, 109, 101] ++ .replicate 122 0
/-- The state after the block of the name and the block of the key. -/
noncomputable def afterKey (key : Bytes) : ℕ := now (kf (num nameBlock)) fun a => kf (Nat.xor a (num ([1, 136, 2, 1, 0] ++ key)))
/-- The last block at the counter 0, with its padding. -/
noncomputable def lastBlock (purpose : ℕ) (label : Bytes) : ℕ :=
  purpose % 256 + 256 ^ 5 * (num label + 256 ^ 64 * (256 + 256 ^ 2 * (4 + 128 * 256 ^ 64)))
noncomputable def blockN (st tl n : ℕ) : ℕ := Nat.mod (kf (Nat.xor st (Nat.add tl (Nat.mul 256 n)))) (Nat.pow 2 1088)
theorem mod_pow_lt (N c : ℕ) : Nat.mod N (Nat.pow 2 c) < 2 ^ c := Nat.mod_lt _ (Nat.two_pow_pos _)
theorem blockN_lt (st tl n : ℕ) : blockN st tl n < 2 ^ 1088 := mod_pow_lt ..
theorem number_zeros (n : ℕ) : number (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, number_cons, ih]; rfl
theorem bit_mod (N a b z : ℕ) (h : z + a < b) : (N % 2 ^ b / 2 ^ a).testBit z = (N / 2 ^ a).testBit z := by
  rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow, decide_eq_true h, Bool.true_and]
theorem byte_mod (N a b : ℕ) (h : a + 8 ≤ b) : N % 2 ^ b / 2 ^ a % 2 ^ 8 = N / 2 ^ a % 2 ^ 8 := Nat.eq_of_testBit_eq fun z => by
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases c : z < 8
  · rw [bit_mod _ _ _ _ (by omega)]
  · simp [c]
theorem soak_three {R h k t : ℕ} (e : R = 256 ^ 136) (hh : h < R) (hk : k < R) (ht : t < R) :
    soakN 136 3 (h + R * (k + R * t)) 0 = kf (Nat.xor (kf (Nat.xor (kf h) k)) t) := by
  have p : 0 < R := by omega
  have s (m P n : ℕ) : soakN 136 (m + 1) P n = soakN 136 m (P / R) (kf (Nat.xor n (P % R))) := by
    rw [e]
    show now _ (fun n => now _ fun P => soakN 136 m P n) = _
    rw [now_eq, now_eq]
  rw [s, s, s, Nat.add_mul_div_left _ _ p, Nat.div_eq_of_lt hh, zero_add, Nat.add_mul_div_left _ _ p, Nat.div_eq_of_lt hk, zero_add,
    Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hh, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt ht]
  exact congrArg (fun x => kf (Nat.xor (kf (Nat.xor (kf x) k)) t)) (Nat.zero_xor h)
theorem out_byte (N a : ℕ) (h : a + 8 ≤ 1088) : out 136 (1 - 1) N / 2 ^ a % 256 = Nat.mod N (Nat.pow 2 1088) / 2 ^ a % 256 :=
  (byte_mod N a 1088 h).symm
variable {key label : Bytes} (hk : key.length = 32) (hl : label.length = 64)
include hk hl
theorem block_eq (p : ℕ) {n : ℕ} (hn : n < 2 ^ 32) (i : Fin 136) :
    (blockOf key p n label i).val = blockN (afterKey key) (lastBlock p label) n / 256 ^ i.val % 256 := by
  have name : bytepad (encodeString [0x4B, 0x4D, 0x41, 0x43] ++ encodeString (Rime.ascii "rime")) 136 = nameBlock := by rewrite [Fips204.Keccak.bytepad_fun, Fips204.Keccak.encodeString_fun, Fips204.Keccak.leftEncode_fun]; decide +kernel
  have keyed : bytepad (encodeString key) 136 = ([1, 136, 2, 1, 0] ++ key) ++ .replicate 99 0 := by
    have a : leftEncode 136 = [1, 136] := by rewrite [Fips204.Keccak.leftEncode_fun]; decide +kernel
    have b : leftEncode 256 = [2, 1, 0] := by rewrite [Fips204.Keccak.leftEncode_fun]; decide +kernel
    simp only [bytepad, encodeString, hk, a, b, List.length_append, List.length_cons, List.length_nil]; rfl
  have zero : rightEncode 0 = [0, 1] := by rewrite [Fips204.Keccak.rightEncode_fun]; decide +kernel
  rw [blockOf, kmacXof256, cshake256N, if_neg (by simp), name, keyed, zero, sponge_eq 136 (by omega) _ (by decide) _ 1 _ (by omega),
    stream, now_eq, now_eq, now_eq, len_eq, num_eq]
  generalize hx : (Fin.ofNat 256 p :: integerToBytes n 4 ++ label) ++ [0, 1] = x
  have lx : x.length = 71 := by simp [← hx, integerToBytes, hl]
  have nx : number x + 256 ^ 71 * (4 + 128 * 256 ^ 64) = lastBlock p label + 256 * n := by
    rw [← hx, List.cons_append, List.cons_append, number_cons, List.append_assoc, number_append, number_append, integerToBytes,
      Fips204.number_digits, lastBlock, num_eq, List.length_map, List.length_range, hl, Nat.mod_eq_of_lt (show n < 256 ^ 4 by omega),
      show number [0, 1] = 256 from rfl, Fin.val_ofNat]
    ring
  have l₁ : nameBlock.length = 136 := rfl
  have l₂ : (([1, 136, 2, 1, 0] ++ key) ++ List.replicate 99 (0 : Fin 256)).length = 136 := by simp [hk]
  have b₂ := number_lt (([1, 136, 2, 1, 0] ++ key) ++ List.replicate 99 (0 : Fin 256))
  have b₃ : number x + 256 ^ 71 * (4 + 128 * 256 ^ 64) < 256 ^ 136 := by
    have := number_lt x
    rw [lx] at this
    rw [show (256 : ℕ) ^ 136 = 256 ^ 71 * (256 * 256 ^ 64) by rw [← pow_succ', ← pow_add]]
    have q : 0 < 256 ^ 64 := by positivity
    generalize (256 : ℕ) ^ 64 = a at *
    generalize (256 : ℕ) ^ 71 = b at *
    nlinarith
  rw [List.append_assoc _ _ [0, 1], hx, List.length_append, List.length_append, l₁, l₂, lx, number_append, number_append, l₁, l₂]
  rw [l₂] at b₂
  have := soak_three rfl (l₁ ▸ number_lt nameBlock) b₂ b₃
  rw [show (136 + (136 + 71)) / 136 + 1 = 3 from rfl, show 136 - (136 + (136 + 71)) % 136 - 1 = 64 from rfl, show ((4 : Fin 256) : ℕ) = 4 from rfl,
    pow_add 256 136, pow_add 256 136, mul_assoc, mul_assoc, add_assoc, ← mul_add, add_assoc, ← mul_add, this, nx, number_append, number_zeros,
    mul_zero, add_zero, blockN, afterKey, now_eq, num_eq, num_eq, pow256, Nat.add_eq, Nat.mul_eq]
  exact out_byte _ _ (by have := i.2; omega)
theorem block_bytes (p : ℕ) {n : ℕ} (hn : n < 2 ^ 32) :
    List.ofFn (blockOf key p n label) = integerToBytes (blockN (afterKey key) (lastBlock p label) n) 136 :=
  List.ext_getElem (by rw [integerToBytes, List.length_ofFn, List.length_map, List.length_range]) fun i h _ => Fin.ext (by
    simp only [integerToBytes, List.getElem_ofFn, List.getElem_map, List.getElem_range, Fin.val_ofNat]
    exact block_eq hk hl p hn ⟨i, h.trans_eq List.length_ofFn⟩)

/-! ## Coins -/
omit hk hl in
/-- The 64 coins of the accept test, at 64 bits each. -/
noncomputable def coinsN (key label : Bytes) : ℕ := now (afterKey key) fun st => now (lastBlock 5 label) fun tl =>
  mk 64 (fun m => Nat.mod (blockN st tl m) (Nat.pow 2 64)) 64
theorem coinsN_spec (m : Fin 64) : Rime.le ((blockOf key 5 m label).cut 0 8) = dig 64 (coinsN key label) m := by
  have e (i : Fin 8) : ((blockOf key 5 m label).cut 0 8 i).val = blockN (afterKey key) (lastBlock 5 label) m / 256 ^ i.val % 256 := by
    rw [Rime.Block.cut, block_eq hk hl 5 (by have := m.2; omega), Fin.val_ofNat, zero_add, Nat.mod_eq_of_lt (show i.val < 136 by omega)]
  rw [coinsN, now_eq, now_eq, dig_eq, mk_eq, joined_digit (fun _ _ => mod_pow_lt ..) m.2, Rime.le, Fin.sum_univ_eight]
  simp only [e]
  show _ = blockN _ _ _ % 2 ^ 64
  generalize blockN _ _ _ = N
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 8).val = 3 from rfl, show (4 : Fin 8).val = 4 from rfl,
    show (5 : Fin 8).val = 5 from rfl, show (6 : Fin 8).val = 6 from rfl, show (7 : Fin 8).val = 7 from rfl]
  omega

/-! ## Pieces -/
omit hk hl
/-- The half-bytes under 9 of four blocks. -/
def keptOf (f : ℕ → ℕ) : List ℕ :=
  ((List.range 4).flatMap fun b => integerToBytes (f b) 136).flatMap (fun x => [x.val % 16, x.val / 16]) |>.filter (· < 9)
/-- S holds the stock piece of the key and the label. -/
noncomputable def pieceIs (key label : Bytes) (S : ℕ) : Bool := Nat.beq (len key) 32 && Nat.beq (len label) 64 &&
  now (afterKey key) fun st => now (lastBlock 7 label) fun tl => allN 11 fun m => tab 4 (fun b => blockN st tl (4 * m + b)) fun f =>
    now (Nat.shiftRight S (1024 * m)) fun s => ((keptOf f).take 256).map (8 - ·) == (List.range 256).map (dig 4 s)
theorem pieceIs_spec {key label : Bytes} {S : ℕ} (h : pieceIs key label S = true) :
    stockPiece (fun i => blockOf key 7 i label) = some (pieceOf S) := by
  simp only [pieceIs, now_eq, tab_eq, len_eq, Bool.and_eq_true, Nat.beq_eq, allN_iff, beq_iff_eq] at h
  obtain ⟨⟨hk, hl⟩, h⟩ := h
  have kept (m : ℕ) (hm : m < 11) : Strings.kept (fun i : Fin 320 => blockOf key 7 i label) m =
      keptOf (cut 4 fun b => blockN (afterKey key) (lastBlock 7 label) (4 * m + b)) := by
    rw [Strings.kept, keptOf]
    congr 2
    refine List.flatMap_congr fun b hb => ?_
    have := List.mem_range.1 hb
    rw [cut_eq _ this, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega), block_bytes hk hl 7 (by omega)]
  have one (m : ℕ) (hm : m < 11) : 256 ≤ (Strings.kept (fun i : Fin 320 => blockOf key 7 i label) m).length ∧
      ∀ k < 256, 4 - ((Strings.kept (fun i : Fin 320 => blockOf key 7 i label) m).getD k 0 : ℤ) = (dig 4 S (256 * m + k) : ℤ) - 4 := by
    have e := h m hm
    rw [← kept m hm] at e
    have small : ∀ x ∈ Strings.kept (fun i : Fin 320 => blockOf key 7 i label) m, x < 9 := fun x hx =>
      of_decide_eq_true (List.mem_filter.1 hx).2
    generalize Strings.kept _ m = L at *
    have l : 256 ≤ L.length := by have := congrArg List.length e; simp at this; omega
    refine ⟨l, fun k hk => ?_⟩
    have := congrArg (·[k]?) e
    simp only [List.getElem?_map, List.getElem?_take, hk, if_true, List.getElem?_range hk, List.getElem?_eq_getElem (show k < L.length by omega),
      Option.map_some, Option.some.injEq] at this
    have s := small _ (List.getElem_mem (show k < L.length by omega))
    have d : dig 4 (Nat.shiftRight S (1024 * m)) k = dig 4 S (256 * m + k) := by
      rw [dig_eq, dig_eq, show Nat.shiftRight S (1024 * m) = S / 2 ^ (1024 * m) from Nat.shiftRight_eq_div_pow .., Nat.div_div_eq_div_mul,
        ← pow_add, show 1024 * m + 4 * k = 4 * (256 * m + k) by omega]
    rw [List.getD_eq_getElem _ _ (by omega), ← d, ← this]; omega
  rw [stockPiece, if_pos fun m hm => (one m hm).1]
  refine congrArg some (Prod.ext (funext fun k => ?_) (funext fun k => ?_))
  · have := k.2
    exact ((one _ (by omega)).2 _ (Nat.mod_lt _ (by omega))).trans (by rw [Nat.div_add_mod]; simp [pieceOf, pairOf, ints])
  · have := k.2
    exact ((one _ (by omega)).2 _ (Nat.mod_lt _ (by omega))).trans (by
      rw [show 256 * (5 + k.val / 256) + k.val % 256 = 1280 + k.val by omega]; simp [pieceOf, pairOf, ints])
end RimeTwin
