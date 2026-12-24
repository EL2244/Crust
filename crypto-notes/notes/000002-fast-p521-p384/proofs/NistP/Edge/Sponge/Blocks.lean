import NistP.Edge.Sponge.Probe
import NistP.Edge.Sponge.Many
set_option linter.deprecated false
/-! # shake256_load and shake256_blocks (the portable width) -/
namespace NistP.Edge.Shake
open Sponge Words NistP.Hash
variable {P : Program} {X : Outside} {ρ : String → String} {γ : Nat → Nat} {m : Mem}

theorem or_bytes {l : Bytes} {k : Nat} (h : k + 8 ≤ l.length) :
    (l.getD k 0).toNat ||| (l.getD (k + 1) 0).toNat <<< 8 ||| (l.getD (k + 2) 0).toNat <<< 16 ||| (l.getD (k + 3) 0).toNat <<< 24 |||
      (l.getD (k + 4) 0).toNat <<< 32 ||| (l.getD (k + 5) 0).toNat <<< 40 ||| (l.getD (k + 6) 0).toNat <<< 48 |||
      (l.getD (k + 7) 0).toNat <<< 56 = unle (slice l k 8) := by
  have e : slice l k 8 = (List.range 8).map fun i => l.getD (k + i) 0 := by
    apply List.ext_getElem (by simp [length_slice]; omega)
    intro i h1 h2
    simp at h2
    simp [slice, List.getD_eq_getElem?_getD, show k + i < l.length by omega]
  have add (a b n : Nat) (h : a < 2 ^ n) : a ||| b <<< n = a + b * 2 ^ n := by
    rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt h, Nat.shiftLeft_eq, Nat.add_comm]
  have lt (i : Nat) : (l.getD i 0).toNat < 256 := UInt8.toNat_lt _
  have := lt k; have := lt (k + 1); have := lt (k + 2); have := lt (k + 3); have := lt (k + 4); have := lt (k + 5); have := lt (k + 6)
  rw [e, add _ _ 8 (by omega), add _ _ 16 (by omega), add _ _ 24 (by omega), add _ _ 32 (by omega), add _ _ 40 (by omega),
    add _ _ 48 (by omega), add _ _ 56 (by omega)]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons, List.map_nil, unle, Nat.add_zero]
  omega

theorem load (hP : P.Has common ρ γ) {p : Ptr} {w : Bytes} (hw : w.length = 8) (h : m.Holds p w) :
    Ran P X (ρ "shake256_load") [.ptr p] m (.int (unle w)) m := by
  edge_enter hP
  edge
  have := or_bytes (l := w) (k := 0) (by omega)
  simp only [Nat.zero_add] at this
  rw [this, slice_all rfl hw.symm]

/-- Blocks of 136 bytes into the state, each followed by the permutation. -/
def soak (A : Keccak.State) (d : Bytes) (k : Nat) : Keccak.State :=
  (pieces 136 k d).foldl (fun a block => Keccak.permute (List.zipWith (· ^^^ ·) a (Keccak.lanes block))) A


theorem soak_succ (A : Keccak.State) (d : Bytes) (k : Nat) :
    soak A d (k + 1) = Keccak.permute (List.zipWith (· ^^^ ·) (soak A d k) (Keccak.lanes (slice d (136 * k) 136))) := by
  rw [soak, pieces_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]; rfl

theorem length_soak {A : Keccak.State} (h : A.length = 25) (d : Bytes) : ∀ k, (soak A d k).length = 25
  | 0 => h
  | k + 1 => by rw [soak_succ, length_permute]

@[simp] theorem length_upto (a w : Keccak.State) (j : Nat) : (upto a w j).length = 25 := by simp [upto]

def u64 : Ty := ⟨64, false, true⟩
def i64 : Ty := ⟨64, true, false⟩
theorem cast_back (x : Nat) (h : x < 2 ^ 64) : u64.pat (i64.val (i64.pat (u64.val x))) = x := by
  simp only [Ty.pat, Ty.val, u64, i64, Bool.false_eq_true, false_and, if_false, true_and]
  by_cases h2 : 2 ^ 64 ≤ 2 * x <;> simp [h2, Int.emod_emod_of_dvd] <;> omega

/-- The rounds of shake256_blocks. -/
def blockRounds : Code → Code
  | .loop (.seq _ (.seq _ (.seq _ (.loop (.seq _ c) _)))) _ => c
  | _ => .stop

theorem explicit70 (v : Array Val) (h : v.size = 70) : v = ((List.range 70).map fun i => v.getD i .unset).toArray := by
  apply Array.ext (by simp [h])
  intro i h1 h2
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h1]

theorem range70 : List.range 70 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69] := by decide

theorem weave_one {a : Keccak.State} (h : a.length = 25) : weave 1 (fun _ => a) = a := by
  apply List.ext_getElem (by simp [weave, h])
  intro i h1 h2
  simp [weave, List.getD_eq_getElem?_getD, h2]

theorem data_write {g al : Nat} {l c : List Cell} {p : Ptr} (h : m.Data g al l) (k : m.opened p.blk = true) : (m.write p c).Data g al l := by
  rw [Mem.Data, Mem.getElem?_write, show m[g]? = _ from h, Option.map_some, if_neg (Mem.ne_of_opened k (Ly.data_opened h)).symm]

theorem constants' (hP : P.Has common ρ γ) (hl : P.Loaded m) : m.Data (γ 0) 8 (bytes (words Keccak.roundConstants)) :=
  hP.block hl 0 (by decide +kernel)

local notation "i32" => Ty.mk 32 true false

/-- shake256_blocks around its rounds. -/
def blocksCode (load : String) (R : Code) : Code :=
  .loop (.seq (.ite (.seq (.set 3 (.get 2)) (.seq (.set 2 (.bin .sub u64 (.get 2) (.num 1))) (.get 3))) .unset .brk)
    (.seq (.seq (.set 4 (.num 0)) (.loop (.seq (.ite (.bin .lt i32 (.get 4) (.num 17)) .unset .brk)
      (.store 8 (.step 8 i32 (.get 0) (.get 4)) (.bin .xor u64 (.load 8 (.step 8 i32 (.get 0) (.get 4)))
        (.cast i64 u64 (.cast u64 i64 (.call (.fn load) (.arg (.step 1 i32 (.get 1) (.bin .mul i32 (.num 8) (.get 4))) .nil)))))))
      (.set 4 (.bin .add i32 (.get 4) (.num 1))))) R))
    (.set 1 (.step 1 i32 (.get 1) (.num 136)))

theorem shape_blocks : Text.shake.shake256_blocks =
    ⟨3, 70, blocksCode "shake256_load" (looped 6 (blockRounds Text.shake.shake256_blocks.body))⟩ := by rfl

theorem rename_blocks {ρ γ R} : (blocksCode "shake256_load" R).rename ρ γ = blocksCode (ρ "shake256_load") (R.rename ρ γ) := rfl

attribute [local irreducible] Words.looped

theorem blocks_runs : (List.range 12).all (turn 1 70 0 0 6 [1, 2, 5] (blockRounds Text.shake.shake256_blocks.body)) = true := by
  decide +kernel

theorem blocks (hP : P.Has common ρ γ) (hc : m.Data (γ 0) 8 (bytes (words Keccak.roundConstants))) {a b : Ptr} {A : Keccak.State} {d : Bytes} {n : Nat} (hA : A.length = 25)
    (ha : m.room a 200 8 = true) (hr : m.read a 200 = bytes (words A)) (hb : m.Holds b d) (hd : 136 * n ≤ d.length) (hn : 0 < n ∧ n < 2 ^ 63)
    (hab : a.apart 200 b d.length = true) :
    Ran P X (ρ "shake256_blocks") [.ptr a, .ptr b, .int n] m .unset (m.write a (bytes (words (soak A d n)))) := by
  have ⟨b1, b2, b3, b4⟩ := Ly.ok_facts hb.1
  have hf := hP.funcs "shake256_blocks" Text.shake.shake256_blocks rfl
  rw [shape_blocks] at hf
  rw [rename_blocks] at hf
  edge_enter hf
  refine Eqn.intro rfl ?_
  edge_loop (fun s : Nat × Ptr × Val => [(0, .ptr s.2.1), (1, .ptr { b with off := b.off + 136 * s.1 }), (2, .int (n - s.1)), (6, s.2.2)])
    (fun s : Nat × Ptr × Val => m.write a (bytes (words (soak A d s.1)))) (fun s => s.1 ≤ n ∧ Like m a 200 s.2.1) (fun s => n - s.1)
  · edge_again (0, a, .unset)
    case memory => show m = m.write a (bytes (words A)); rw [← hr, Mem.write_read]
    all_goals (have f := Ly.ok_facts (Ly.room_ok ha); unfold Like; exact ⟨rfl, rfl, f.2.1, f.2.2.1, f.2.2.2⟩)
  rintro ⟨k, q, r6⟩ _ ⟨hk, q1, q2, q3, q4, q5⟩
  dsimp only at hk q1 q2 q3 q4 q5 ⊢
  have hq : m.room q 200 8 = true := by
    rw [Mem.room_iff, Mem.ok_iff, q1, q2]
    exact ⟨⟨(Ly.ok_facts (Ly.room_ok ha)).1, q3, q4, q5, Ly.ok_aligned (Ly.room_ok ha)⟩, Ly.room_opened ha⟩
  rw [Mem.write_ptr m _ (show a.blk = q.blk from q1.symm) (show a.off = q.off from q2.symm)]
  clear q3 q4 q5
  have hS := length_soak hA d k
  generalize hS' : soak A d k = S at hS
  edge
  edge_split h0
  · edge
    have hblk : (slice d (136 * k) 136).length = 136 := length_slice_le (by omega)
    generalize hB : slice d (136 * k) 136 = blk at hblk
    edge_loop (fun j : Nat => [(4, .int j)]) (fun j : Nat => m.write a (bytes (words (upto S (Keccak.lanes blk) j)))) (fun j => j ≤ 17) (fun j => 17 - j)
    · edge_again 0
      rw [upto_zero hS]
    edge_turn j hj
    edge [length_words, length_upto]
    edge_split h1
    · edge [length_words, length_upto] calls [load hP]
      edge_again (j + 1)
      have lt := unle_lt (slice d (136 * k + 8 * j) 8)
      rw [length_slice_le (by omega)] at lt
      have lw := lane_window blk j (by omega)
      rw [le_eq_unle, window_eq, ← hB, slice_slice (by omega)] at lw
      rw [q2, Nat.add_sub_cancel_left, show 8 * j / 8 = j by omega, Nat.mod_eq_of_lt lt, UInt64.ofNat_xor, UInt64.ofNat_toNat, ← lw, hB, upto_succ (a := S) (w := Keccak.lanes blk) (j := j) (by omega)]
    · edge
      rw [show j = 17 by omega, upto_all hS hblk]
      have hX := (show (List.zipWith (· ^^^ ·) S (Keccak.lanes blk)).length = 25 by simp [hS, length_lanes])
      generalize hY : List.zipWith (· ^^^ ·) S (Keccak.lanes blk) = Y at hX
      refine looped_sound (r := 6) (b := blockRounds Text.shake.shake256_blocks.body) (N := 1) (g := 0) (nv := 70) (x := 0) (kept := [1, 2, 5]) (al := 8)
        (fun k hk => List.all_eq_true.1 blocks_runs k (List.mem_range.2 hk)) (by decide) (A := fun _ => Y) (fun _ => hX) (p := q) ?_ ?_ ?_ ?_ ?_ ?_ rfl ?_
      · rfl
      · rfl
      · intro y hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl
        · exact ⟨_, rfl, by simp [Val.before]; omega⟩
        · exact ⟨_, rfl, rfl⟩
        · exact ⟨_, rfl, rfl⟩
      · rw [Mem.room_iff, Mem.ok_iff] at hq ⊢
        simpa using hq
      · rw [weave_one hX, Ly.read_within ⟨by rw [q1], by omega, by simp [length_words, hX]; omega⟩
          (by simp [length_words, hX]; have := Ly.ok_facts (Ly.room_ok ha); omega), slice_all (by omega) (by simp [length_words, hX])]
      · exact data_write hc (Ly.room_opened ha)
      · intro w v' s1 s2 ⟨q', e0, l1, l2, l3, l4, l5⟩
        rw [weave_one (length_permute _), Ly.write_over ⟨by rw [q1], by omega, by simp [length_words, length_permute]; omega⟩ rfl]
        have g0 : v'.getD 0 .unset = .ptr q' := by simp [Array.getD_eq_getD_getElem?, e0]
        have g1 : v'.getD 1 .unset = .ptr { b with off := b.off + 136 * k } := by simp [Array.getD_eq_getD_getElem?, s2 1 (by simp)]
        have g2 : v'.getD 2 .unset = .int ((n - k + 18446744073709551615) % 18446744073709551616) := by
          simp [Array.getD_eq_getD_getElem?, s2 2 (by simp)]
        have g5 : v'.getD 5 .unset = .unset := by simp [Array.getD_eq_getD_getElem?, s2 5 (by simp)]
        rw [explicit70 v' s1, range70]
        simp only [List.map, g0, g1, g2, g5]
        edge
        edge_again (k + 1, q', v'.getD 6 .unset)
        · rw [soak_succ, hS', hB, hY]
        · simp only [Mem.extent_write] at l5
          exact ⟨l1.trans q1, l2.trans q2, q2 ▸ l3, q2 ▸ l4, q1 ▸ l5⟩
  · edge
    rw [← hS', show k = n by omega]

end NistP.Edge.Shake
