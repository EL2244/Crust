import Sponge.Keccak
import Lang.KeccakProofB
/-! The sponge byte by byte over any function on lanes, and its tie to the sponge over π. -/
namespace Threshold.Sponge
open Keccak (byte xorByte xorBlock State close xorAt pad xorAt_cons xorAt_zeros xorByte_both repeat_succ')
variable (F : State → State)

def stepF (r : Nat) (s : State × Nat) (b : Nat) : State × Nat :=
  if s.2 + 1 = r then (F (xorByte s.1 s.2 b), 0) else (xorByte s.1 s.2 b, s.2 + 1)
def feedF (r : Nat) (s : State × Nat) (m : Bytes) : State × Nat := m.foldl (stepF F r) s
def absorbF (r : Nat) : Nat → State → Bytes → State
  | 0, A, _ => A
  | n + 1, A, P => absorbF r n (F (xorBlock A (P.take r))) (P.drop r)
variable {F}
theorem feedF_append (r : Nat) (s : State × Nat) (m m' : Bytes) : feedF F r s (m ++ m') = feedF F r (feedF F r s m) m' :=
  List.foldl_append
theorem feedF_fill (r : Nat) (A : State) (p : Nat) (P : Bytes) (h : p + P.length = r) (h0 : P ≠ []) :
    feedF F r (A, p) P = (F (xorAt A p P), 0) := by
  induction P generalizing A p with
  | nil => exact absurd rfl h0
  | cons b P ih =>
    rw [xorAt_cons]
    cases P with
    | nil => simp only [List.length] at h; simp [feedF, stepF, h, xorAt]
    | cons c P =>
      have hp : ¬ p + 1 = r := by simp only [List.length] at h; omega
      have : feedF F r (A, p) (b :: c :: P) = feedF F r (xorByte A p b, p + 1) (c :: P) := by simp [feedF, stepF, hp]
      rw [this]; exact ih _ _ (by simp only [List.length] at h ⊢; omega) (by simp)
theorem feedF_blocks {r : Nat} (hr : 0 < r) (n : Nat) (A : State) (P : Bytes) (h : P.length = n * r) :
    feedF F r (A, 0) P = (absorbF F r n A P, 0) := by
  induction n generalizing A P with
  | zero => have : P = [] := List.eq_nil_of_length_eq_zero (by omega); subst this; rfl
  | succ n ih =>
    have hl : r ≤ P.length := by rw [h, Nat.succ_mul]; omega
    have ht : (P.take r).length = r := by rw [List.length_take]; omega
    conv => lhs; rw [← List.take_append_drop r P]
    rw [feedF_append, feedF_fill r A 0 _ (by omega) (fun e => by rw [e] at ht; simp at ht; omega)]
    exact ih _ _ (by rw [List.length_drop, h, Nat.succ_mul]; omega)
theorem feedF_pos {r : Nat} (s : State × Nat) (m : Bytes) (h : s.2 < r) : (feedF F r s m).2 = (s.2 + m.length) % r := by
  induction m generalizing s with
  | nil => exact (Nat.mod_eq_of_lt h).symm
  | cons b m ih =>
    show (feedF F r (stepF F r s b) m).2 = _
    unfold stepF; split
    · rename_i e; rw [ih _ (by simp; omega)]
      rw [List.length_cons, show s.2 + (m.length + 1) = r + m.length by omega, Nat.add_mod_left]; simp
    · rw [ih _ (by simp; omega)]; simp only [List.length_cons]; congr 1; omega
theorem absorbF_pad {r d : Nat} (hr : 0 < r) (hd : 0 < d ∧ d < 128) (A : State) (M : Bytes) :
    absorbF F r ((pad r d M).length / r) A (pad r d M) = F (close r d (feedF F r (A, 0) M)) := by
  have hm := Nat.mod_lt M.length hr
  have hdm := Nat.div_add_mod M.length r
  have hlen : (pad r d M).length = (M.length / r + 1) * r := by
    rw [Nat.succ_mul, Nat.mul_comm]; rw [Keccak.pad_eq hr hd]; simp only [List.length_append]; split <;> simp <;> omega
  have h1 := feedF_blocks (F := F) hr _ A _ hlen
  rw [hlen, Nat.mul_div_cancel _ hr]
  have hp := feedF_pos (F := F) (r := r) (A, 0) M hr
  simp only [Nat.zero_add] at hp
  have h2 : absorbF F r (M.length / r + 1) A (pad r d M) = (feedF F r (A, 0) (pad r d M)).1 := by rw [h1]
  rw [h2, Keccak.pad_eq hr hd]
  unfold close
  rw [feedF_append]
  generalize feedF F r (A, 0) M = s at hp
  obtain ⟨B, p⟩ := s
  simp only at hp
  subst hp
  split
  · rename_i e
    rw [feedF_fill r B _ _ (by simp; omega) (by simp)]
    rw [show r - 1 = M.length % r by omega, ← xorByte_both _ _ _ hd]; rfl
  · rw [feedF_fill r B _ _ (by simp; omega) (by simp)]
    rw [List.cons_append, xorAt_cons, xorAt_zeros]
    rw [show M.length % r + 1 + (r - M.length % r - 2) = r - 1 by omega]; rfl
theorem feedF_take_succ (r : Nat) (s : State × Nat) (m : Array Nat) {k : Nat} (h : k < m.size) :
    feedF F r s (m.toList.take (k + 1)) = stepF F r (feedF F r s (m.toList.take k)) (Lang.rd m k) := by
  have hk : k < m.toList.length := by simpa using h
  rw [List.take_succ_eq_append_getElem hk, feedF_append]
  have : m.toList[k] = Lang.rd m k := by simp [Lang.rd, Array.getD, h]
  rw [this]; rfl
theorem stepF_full {r p : Nat} (A : State) (b : Nat) (h : p + 1 = r) : stepF F r (A, p) b = (F (xorByte A p b), 0) := if_pos h
theorem stepF_part {r p : Nat} (A : State) (b : Nat) (h : p + 1 ≠ r) : stepF F r (A, p) b = (xorByte A p b, p + 1) := if_neg h
/-- Byte i of the output from the padded state C. -/
def outF (F : State → State) (r : Nat) (C : State) (i : Nat) : Nat := byte (Nat.repeat F (i / r + 1) C) (i % r)
theorem outF_block {r j : Nat} (C : State) (i : Nat) (h : j < r) : outF F r C (r * i + j) = byte (Nat.repeat F (i + 1) C) j := by
  unfold outF
  rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt h, Nat.mul_add_mod, Nat.mod_eq_of_lt h]

variable {π : St → St} (hF : ∀ x, F (lanesOf x) = lanesOf (π x))
include hF
theorem lanes_absorb {r : Nat} (hr : r ≤ 200) (n : Nat) (s : St) (P : Bytes) :
    lanesOf (absorb π r n s P) = absorbF F r n (lanesOf s) P := by
  induction n generalizing s P with
  | zero => rfl
  | succ n ih => rw [absorb, ih, absorbF, ← hF, lanesOf_mix s (by rw [List.length_take]; omega)]
theorem lanes_repeat (n : Nat) (s : St) : lanesOf (Nat.repeat π n s) = Nat.repeat F n (lanesOf s) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.repeat, Nat.repeat, ← hF, ih]
theorem sponge_pad {r d : Nat} (h0 : 0 < r) (hr : r ≤ 200) (hd : 0 < d ∧ d < 128) (M : Bytes) (p : Nat) :
    (Nat.repeat π (p / r) (absorb π r ((pad r d M).length / r) (fun _ => 0) (pad r d M)) (.ofNat 200 (p % r))).val =
      outF F r (close r d (feedF F r (Array.replicate 25 0, 0) M)) p := by
  have m := Nat.mod_lt p h0
  rw [← byte_lanesOf, lanes_repeat hF, lanes_absorb hF hr, lanesOf_zero, absorbF_pad h0 hd, repeat_succ']
  exact congrArg _ (Nat.mod_eq_of_lt (by omega))
theorem sponge_byte {d : Dom} (hπ : d = .cshake → π firstBlock = keccakF firstBlock) (M : Bytes) (j : Nat) (i : Fin 64) :
    (sponge π (d, M, j) i).val =
      outF F (Keccak.rate d) (close (Keccak.rate d) (Keccak.suffix d) (feedF F (Keccak.rate d) (Keccak.start d, 0) M)) (64 * j + i) := by
  rw [sponge_eq]
  cases d
  · exact sponge_pad hF (r := 136) (d := 0x1F) (by decide) (by decide) (by decide) M _
  · exact sponge_pad hF (r := 168) (d := 0x1F) (by decide) (by decide) (by decide) M _
  · have l : Keccak.cshakePrefix.length = 136 := Keccak.prefix_length
    have e : F (xorAt (Array.replicate 25 0) 0 Keccak.cshakePrefix) = Keccak.start .cshake := by
      rw [← lanesOf_first, ← hπ rfl, ← hF, firstBlock, lanesOf_mix _ (by omega), lanesOf_zero]; rfl
    refine (sponge_pad hF (r := 136) (d := 0x04) (by decide) (by decide) (by decide) (Keccak.cshakePrefix ++ M) _).trans ?_
    rw [feedF_append, feedF_fill 136 _ 0 Keccak.cshakePrefix (by omega) (fun z => by rw [z] at l; cases l), e]; rfl
theorem sponge_stream {d : Dom} (hπ : d = .cshake → π firstBlock = keccakF firstBlock) (M : Bytes) (n : Nat) :
    Lang.stream (sponge π) d M n = (List.range n).map
      (outF F (Keccak.rate d) (close (Keccak.rate d) (Keccak.suffix d) (feedF F (Keccak.rate d) (Keccak.start d, 0) M))) := by
  have : ∀ j, Chunk.bytes (sponge π (d, M, j)) = (List.finRange 64).map fun i => outF F (Keccak.rate d)
      (close (Keccak.rate d) (Keccak.suffix d) (feedF F (Keccak.rate d) (Keccak.start d, 0) M)) (64 * j + i.val) := fun j =>
    List.map_congr_left fun i _ => sponge_byte hF hπ M j i
  unfold Lang.stream
  simp only [this, Keccak.chunks_eq, ← List.map_take, List.take_range]
  congr 2; omega
end Threshold.Sponge
