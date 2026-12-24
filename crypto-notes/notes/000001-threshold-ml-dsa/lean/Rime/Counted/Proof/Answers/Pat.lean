import Rime.Counted.Proof.Answers.Sha
import Rime.Counted.Proof.Bytes.Shape
open Cost Rime.Counted.Strings Rime.Encoding
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option exponentiation.threshold 7000
set_option maxRecDepth 4000
namespace Rime.Counted.Answers
open Classical Cost.Val Rime.Keygen
open Rime
open Common (Bytes)
open Rime.Encoding (le16 le64 bytes_length le64_length)
open Rime.Counted.Strings (slice_mid body_inj of_len flat_keys)
variable {x : Caps} {y : Bytes}

def Slices (p : ℕ) : ℕ → List Bytes → Prop | _, [] => True | a, v :: l => slice p a v.length = body v ∧ Slices p (a + v.length) l
theorem slices_of : ∀ (l : List Bytes) (u e : Bytes), Slices (pack (u ++ (l.flatten ++ e))) u.length l
  | [], _, _ => trivial
  | v :: l, u, e => ⟨by rw [List.flatten_cons, List.append_assoc]; exact slice_mid .., by
    have := slices_of l (u ++ v) e; rwa [List.length_append, List.append_assoc, ← List.append_assoc v] at this⟩
theorem laid_out (l : List Bytes) (e : Bytes) : Slices (pack (l.flatten ++ e)) 0 l ∧ pack (l.flatten ++ e) / 2 ^ (8 * l.flatten.length) = pack e :=
  ⟨slices_of l [] e, pack_div ..⟩
theorem cut_up : ∀ (ms : List ℕ) (y : Bytes), ms.sum ≤ y.length → ∃ (l : List Bytes) (e : Bytes), l.map List.length = ms ∧ y = l.flatten ++ e ∧ ms.sum + e.length = y.length
  | [], y, _ => ⟨[], y, rfl, rfl, Nat.zero_add _⟩
  | m :: ms, y, h => by
    rw [List.sum_cons] at *
    obtain ⟨l, e, h1, h2, h3⟩ := cut_up ms (y.drop m) (by simp; omega)
    refine ⟨y.take m :: l, e, by simp [h1]; omega, by rw [List.flatten_cons, List.append_assoc, ← h2, List.take_append_drop], by simp at h3; omega⟩
theorem pb_def {n : ℕ} (b : B n) : pack b.bytes = pb b := by rw [pb]
theorem flat_len' (l : List Key) : (flat l).length = 32 * l.length := Strings.flat_len l
theorem flat_slice : ∀ (l : List Key) j (h : j < l.length), slice (pack (flat l)) (32 * j) 32 = body l[j].bytes
  | k :: l, 0, _ => by have := slice_mid [] k.bytes (flat l); rwa [bytes_length] at this
  | k :: l, j + 1, h => by
    have := pack_div k.bytes (flat l)
    rw [bytes_length] at this
    rw [show 32 * (j + 1) = 32 + 32 * j by omega, ← slice_shift, show flat (k :: l) = k.bytes ++ flat l from rfl, this]; exact flat_slice l j _

theorem heads (l : ℕ) : (headOf "rime/masked-65/dkg/coin" l).length = 72 ∧ (headOf "rime/masked-65/dkg/rho" l).length = 72 ∧ (headOf "rime/masked-65/piece/key" l).length = 72 ∧
    (headOf "rime/masked-65/dkg/deal" l).length = 72 := ⟨head_len l, head_len l, head_len l, head_len l⟩
theorem code_coin (pid i c) : x.C.code (.h (.coin pid i c)) = [headOf "rime/masked-65/dkg/coin" 64, pid.bytes, mid i 32].flatten ++ c.bytes := by
  change Encoding.frame "rime/masked-65/dkg/coin" _ = _; simp [frame_eq, headOf, mid, bytes_length, le16_len, number]
theorem code_rho (V c) : x.C.code (.h (.rho V c)) = [headOf "rime/masked-65/dkg/rho" 64, V.bytes, le64 (32 * x.ρ.n)].flatten ++ flat (List.ofFn c) := by
  change Encoding.frame "rime/masked-65/dkg/rho" _ = _; simp [frame_eq, headOf, bytes_length, flat_len']
theorem code_key (k sid C) : x.C.code (.h (.pieceKey k sid C)) =
    [headOf "rime/masked-65/piece/key" 32, k.bytes, le64 64, sid.bytes, le64 2 ++ le16 (setNo C.1)].flatten ++ [] := by
  change Encoding.frame "rime/masked-65/piece/key" _ = _; simp [frame_eq, headOf, bytes_length, le16_len]
theorem code_deal (pid i j l) : x.C.code (.h (.dealDigest pid i j l)) =
    [headOf "rime/masked-65/dkg/deal" 64, pid.bytes, mid i 2, le16 (j + 1), le64 (32 * l.length)].flatten ++ flat l := by
  change Encoding.frame "rime/masked-65/dkg/deal" _ = _; simp [frame_eq, headOf, mid, bytes_length, le16_len, flat_len', number]
def placed (s : String) (V : Dig) (i : ℕ) (d : Seed) : Bytes := [headOf s 64, V.bytes, le64 2, le16 (i + 1), le64 48].flatten ++ d.bytes
theorem code_image (V i d) : x.C.code (.h (.image V i d)) = placed "rime/masked-65/dkg/image" V i d := by
  change Encoding.frame "rime/masked-65/dkg/image" _ = _; simp [frame_eq, placed, headOf, bytes_length, le16_len, number]
theorem code_cm (V i d) : x.C.code (.s (.commit V i d)) = placed "rime/masked-65/commit" V i d := by
  change Encoding.frame "rime/masked-65/commit" _ = _; simp [frame_eq, placed, headOf, bytes_length, le16_len, number]
theorem coin_has (pid i c) (e : y = x.C.code (.h (.coin pid i c))) : y.length = 186 ∧ slice (pack y) 0 72 = body (headOf "rime/masked-65/dkg/coin" 64) ∧
    slice (pack y) 72 64 = body pid.bytes ∧ slice (pack y) 136 18 = body (mid i 32) ∧ pack y / 2 ^ (8 * 154) = pb c := by
  have := laid_out [headOf "rime/masked-65/dkg/coin" 64, pid.bytes, mid i 32] c.bytes
  rw [← code_coin, ← e] at this
  simp only [Slices, List.flatten_cons, List.flatten_nil, List.length_append, heads, bytes_length, mid_len, List.length_nil, pb_def] at this
  exact ⟨by simp [e, code_coin, heads, bytes_length, mid_len], this.1.1, this.1.2.1, this.1.2.2.1, this.2⟩
theorem coin_of {i : Party x.G} (l : y.length = 186) (h1 : slice (pack y) 0 72 = body (headOf "rime/masked-65/dkg/coin" 64)) (h2 : slice (pack y) 136 18 = body (mid i 32)) :
    ∃ pid c, y = x.C.code (.h (.coin pid i c)) := by
  obtain ⟨_ | ⟨A, _ | ⟨B, _ | ⟨C, _ | _⟩⟩⟩, e, m, rfl, k⟩ := cut_up [72, 64, 18] y (by rw [l]; decide) <;> simp only [List.map, List.cons.injEq, reduceCtorEq, and_false, and_true] at m
  have s := (laid_out [A, B, C] e).1
  simp only [Slices, m] at s
  obtain ⟨pid, rfl⟩ := of_len m.2.1; obtain ⟨c, rfl⟩ := of_len (v := e) (n := 32) (by rw [l] at k; simp only [List.sum_cons, List.sum_nil] at k; omega)
  exact ⟨pid, c, by rw [code_coin, body_inj (m.1.trans (head_len 64).symm) (s.1.symm.trans h1), body_inj (m.2.2.trans (mid_len ..).symm) (s.2.2.1.symm.trans h2)]⟩
theorem rho_has (V c) (e : y = x.C.code (.h (.rho V c))) : y.length = 144 + 32 * x.ρ.n ∧ slice (pack y) 0 72 = body (headOf "rime/masked-65/dkg/rho" 64) ∧
    slice (pack y) 72 64 = body V.bytes ∧ slice (pack y) 136 8 = body (le64 (32 * x.ρ.n)) ∧ pack y / 2 ^ (8 * 144) = pack (flat (List.ofFn c)) ∧
    ∀ j : Party x.G, slice (pack y) (144 + 32 * j) 32 = body (c j).bytes := by
  have := laid_out [headOf "rime/masked-65/dkg/rho" 64, V.bytes, le64 (32 * x.ρ.n)] (flat (List.ofFn c))
  rw [← code_rho, ← e] at this
  simp only [Slices, List.flatten_cons, List.flatten_nil, List.length_append, heads, bytes_length, le64_length, List.length_nil] at this
  refine ⟨by simp [e, code_rho, heads, bytes_length, le64_length, flat_len']; omega, this.1.1, this.1.2.1, this.1.2.2.1, this.2, fun j => ?_⟩
  rw [← slice_shift, this.2, flat_slice _ j (by simp), List.getElem_ofFn]
theorem rho_of (l : y.length = 144 + 32 * x.ρ.n) (h1 : slice (pack y) 0 72 = body (headOf "rime/masked-65/dkg/rho" 64)) (h2 : slice (pack y) 136 8 = body (le64 (32 * x.ρ.n))) :
    ∃ V c, y = x.C.code (.h (.rho V c)) := by
  obtain ⟨_ | ⟨A, _ | ⟨B, _ | ⟨C, _ | _⟩⟩⟩, e, m, rfl, k⟩ := cut_up [72, 64, 8] y (by rw [l]; simp) <;> simp only [List.map, List.cons.injEq, reduceCtorEq, and_false, and_true] at m
  have s := (laid_out [A, B, C] e).1
  simp only [Slices, m] at s
  obtain ⟨V, rfl⟩ := of_len m.2.1; obtain ⟨c, lc, rfl⟩ := flat_keys (v := e) (k := x.ρ.n) (by rw [l] at k; simp only [List.sum_cons, List.sum_nil] at k; omega)
  refine ⟨V, fun j => c.get ⟨j.val, lc ▸ j.2⟩, ?_⟩
  rw [code_rho, body_inj (m.1.trans (head_len 64).symm) (s.1.symm.trans h1), body_inj (m.2.2.trans (le64_length _).symm) (s.2.2.1.symm.trans h2)]
  congr 2; exact List.ext_getElem (by simp [lc]) fun _ _ _ => by simp
theorem key_has (k sid C) (e : y = x.C.code (.h (.pieceKey k sid C))) : y.length = 186 ∧ slice (pack y) 0 72 = body (headOf "rime/masked-65/piece/key" 32) ∧
    slice (pack y) 72 32 = body k.bytes ∧ slice (pack y) 104 8 = body (le64 64) ∧ slice (pack y) 112 64 = body sid.bytes ∧
    slice (pack y) 176 10 = body (le64 2 ++ le16 (setNo C.1)) := by
  have := (laid_out [headOf "rime/masked-65/piece/key" 32, k.bytes, le64 64, sid.bytes, le64 2 ++ le16 (setNo C.1)] []).1
  rw [← code_key, ← e] at this
  simp only [Slices, List.length_append, heads, bytes_length, le64_length, le16_len] at this
  exact ⟨by simp [e, code_key, heads, bytes_length, le64_length, le16_len], this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1⟩
theorem key_of {C : PieceSet x.G} (l : y.length = 186) (h1 : slice (pack y) 0 72 = body (headOf "rime/masked-65/piece/key" 32)) (h2 : slice (pack y) 104 8 = body (le64 64))
    (h3 : slice (pack y) 176 10 = body (le64 2 ++ le16 (setNo C.1))) : ∃ k sid, y = x.C.code (.h (.pieceKey k sid C)) := by
  obtain ⟨_ | ⟨A, _ | ⟨B, _ | ⟨C, _ | ⟨D, _ | ⟨E, _ | _⟩⟩⟩⟩⟩, e, m, rfl, k⟩ := cut_up [72, 32, 8, 64, 10] y (by rw [l]; decide) <;>
    simp only [List.map, List.cons.injEq, reduceCtorEq, and_false, and_true] at m
  have s := (laid_out [A, B, C, D, E] e).1
  simp only [Slices, m] at s
  obtain ⟨a, rfl⟩ := of_len m.2.1; obtain ⟨b, rfl⟩ := of_len m.2.2.2.1; obtain rfl : e = [] := List.length_eq_zero_iff.1 (by rw [l] at k; simp only [List.sum_cons, List.sum_nil] at k; omega)
  exact ⟨a, b, by rw [code_key, body_inj (m.1.trans (head_len 32).symm) (s.1.symm.trans h1), body_inj (m.2.2.1.trans (le64_length _).symm) (s.2.2.1.symm.trans h2),
    body_inj (m.2.2.2.2.trans (by simp [le64_length, le16_len])) (s.2.2.2.2.1.symm.trans h3)]⟩
theorem two_slices {p a m k : ℕ} {u v : Bytes} (hu : u.length = m) (hv : v.length = k) :
    slice p a (m + k) = body (u ++ v) ↔ slice p a m = body u ∧ slice p (a + m) k = body v := by
  have lu := lit_ok hu
  have e : slice p a (m + k) = slice p a m + slice p (a + m) k * 2 ^ (8 * m) := by
    rw [← slice_shift, slice, slice, slice, mul_add, pow_add, Nat.mod_mul, mul_comm (2 ^ (8 * m))]
  have l : slice p a m < 2 ^ (8 * m) := slice_lt
  rw [e, body_append, hu]
  refine ⟨fun h => ?_, fun h => by rw [h.1, h.2]⟩
  have a1 := congrArg (· % 2 ^ (8 * m)) h; have a2 := congrArg (· / 2 ^ (8 * m)) h
  simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt l, Nat.mod_eq_of_lt lu, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt l, Nat.div_eq_of_lt lu, Nat.zero_add] at a1 a2
  exact ⟨a1, a2⟩
theorem deal_has (pid i j l) (e : y = x.C.code (.h (.dealDigest pid i j l))) : y.length = 164 + 32 * l.length ∧ slice (pack y) 0 72 = body (headOf "rime/masked-65/dkg/deal" 64) ∧
    slice (pack y) 72 64 = body pid.bytes ∧ slice (pack y) 136 18 = body (mid i 2) ∧ slice (pack y) 154 2 = body (le16 (j + 1)) ∧
    slice (pack y) 156 8 = body (le64 (32 * l.length)) ∧ pack y / 2 ^ (8 * 164) = pack (flat l) := by
  have := laid_out [headOf "rime/masked-65/dkg/deal" 64, pid.bytes, mid i 2, le16 (j + 1), le64 (32 * l.length)] (flat l)
  rw [← code_deal, ← e] at this
  simp only [Slices, List.flatten_cons, List.flatten_nil, List.length_append, heads, bytes_length, le64_length, le16_len, mid_len, List.length_nil] at this
  exact ⟨by simp [e, code_deal, heads, bytes_length, le64_length, le16_len, mid_len, flat_len']; omega, this.1.1, this.1.2.1, this.1.2.2.1, this.1.2.2.2.1,
    this.1.2.2.2.2.1, this.2⟩
theorem deal_of {i j : Party x.G} {n : ℕ} (l : y.length = 164 + 32 * n) (h1 : slice (pack y) 0 72 = body (headOf "rime/masked-65/dkg/deal" 64))
    (h2 : slice (pack y) 136 18 = body (mid i 2)) (h3 : slice (pack y) 154 2 = body (le16 (j + 1))) (h4 : slice (pack y) 156 8 = body (le64 (32 * n))) :
    ∃ pid z, z.length = n ∧ y = x.C.code (.h (.dealDigest pid i j z)) := by
  obtain ⟨_ | ⟨A, _ | ⟨B, _ | ⟨C, _ | ⟨D, _ | ⟨E, _ | _⟩⟩⟩⟩⟩, e, m, rfl, k⟩ := cut_up [72, 64, 18, 2, 8] y (by rw [l]; simp) <;>
    simp only [List.map, List.cons.injEq, reduceCtorEq, and_false, and_true] at m
  have s := (laid_out [A, B, C, D, E] e).1
  simp only [Slices, m] at s
  obtain ⟨a, rfl⟩ := of_len m.2.1; obtain ⟨c, rfl, rfl⟩ := flat_keys (v := e) (k := n) (by rw [l] at k; simp only [List.sum_cons, List.sum_nil] at k; omega)
  exact ⟨a, c, rfl, by rw [code_deal, body_inj (m.1.trans (head_len 64).symm) (s.1.symm.trans h1), body_inj (m.2.2.1.trans (mid_len ..).symm) (s.2.2.1.symm.trans h2),
    body_inj (m.2.2.2.1.trans (le16_len _).symm) (s.2.2.2.1.symm.trans h3), body_inj (m.2.2.2.2.trans (le64_length _).symm) (s.2.2.2.2.1.symm.trans h4)]⟩
theorem placed_has {s : String} (hs : s.length ≤ 26) (V i d) (e : y = placed s V i d) : y.length = 202 ∧ slice (pack y) 0 72 = body (headOf s 64) ∧
    slice (pack y) 72 64 = body V.bytes ∧ slice (pack y) 136 8 = body (le64 2) ∧ slice (pack y) 144 2 = body (le16 (i + 1)) ∧
    slice (pack y) 146 8 = body (le64 48) ∧ pack y / 2 ^ (8 * 154) = pb d := by
  have := laid_out [headOf s 64, V.bytes, le64 2, le16 (i + 1), le64 48] d.bytes
  rw [← placed, ← e] at this
  simp only [Slices, List.flatten_cons, List.flatten_nil, List.length_append, head_len _ hs, bytes_length, le64_length, le16_len, List.length_nil, pb_def] at this
  exact ⟨by simp [e, placed, head_len _ hs, bytes_length, le64_length, le16_len], this.1.1, this.1.2.1, this.1.2.2.1, this.1.2.2.2.1, this.1.2.2.2.2.1, this.2⟩
theorem placed_of {s : String} (hs : s.length ≤ 26) {i : ℕ} (l : y.length = 202) (h1 : slice (pack y) 0 72 = body (headOf s 64)) (h2 : slice (pack y) 136 8 = body (le64 2))
    (h3 : slice (pack y) 144 2 = body (le16 (i + 1))) (h4 : slice (pack y) 146 8 = body (le64 48)) : ∃ V d, y = placed s V i d := by
  obtain ⟨_ | ⟨A, _ | ⟨B, _ | ⟨C, _ | ⟨D, _ | ⟨E, _ | _⟩⟩⟩⟩⟩, e, m, rfl, k⟩ := cut_up [72, 64, 8, 2, 8] y (by rw [l]; decide) <;>
    simp only [List.map, List.cons.injEq, reduceCtorEq, and_false, and_true] at m
  have t := (laid_out [A, B, C, D, E] e).1
  simp only [Slices, m] at t
  obtain ⟨a, rfl⟩ := of_len m.2.1; obtain ⟨c, rfl⟩ := of_len (v := e) (n := 48) (by rw [l] at k; simp only [List.sum_cons, List.sum_nil] at k; omega)
  exact ⟨a, c, by rw [placed, body_inj (m.1.trans (head_len 64 hs).symm) (t.1.symm.trans h1), body_inj (m.2.2.1.trans (le64_length _).symm) (t.2.2.1.symm.trans h2),
    body_inj (m.2.2.2.1.trans (le16_len _).symm) (t.2.2.2.1.symm.trans h3), body_inj (m.2.2.2.2.trans (le64_length _).symm) (t.2.2.2.2.1.symm.trans h4)]⟩
end Rime.Counted.Answers
