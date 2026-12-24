import Fips.Lanes
import Lang.Trace
/-! The sponge, byte by byte. -/
namespace Threshold.Keccak

/-- One more byte of input; the second component is the position in the block. -/
def step (rate : Nat) (s : State × Nat) (b : Nat) : State × Nat :=
  if s.2 + 1 = rate then (f (xorByte s.1 s.2 b), 0) else (xorByte s.1 s.2 b, s.2 + 1)
def feed (rate : Nat) (s : State × Nat) (m : Bytes) : State × Nat := m.foldl (step rate) s
/-- The padding, before the last permutation of the absorbing phase. -/
def close (rate d : Nat) (s : State × Nat) : State := xorByte (xorByte s.1 s.2 d) (rate - 1) 0x80
def xorAt (A : State) (p : Nat) (P : Bytes) : State := (P.zipIdx p).foldl (fun A (b, p) => xorByte A p b) A

theorem feed_append (rate : Nat) (s : State × Nat) (m m' : Bytes) : feed rate s (m ++ m') = feed rate (feed rate s m) m' :=
  List.foldl_append

theorem xorAt_cons (A : State) (p b : Nat) (P : Bytes) : xorAt A p (b :: P) = xorAt (xorByte A p b) (p + 1) P := by
  simp [xorAt, List.zipIdx_cons]

theorem feed_fill (rate : Nat) (A : State) (p : Nat) (P : Bytes) (h : p + P.length = rate) (h0 : P ≠ []) :
    feed rate (A, p) P = (f (xorAt A p P), 0) := by
  induction P generalizing A p with
  | nil => exact absurd rfl h0
  | cons b P ih =>
    rw [xorAt_cons]
    cases P with
    | nil => simp only [List.length] at h; simp [feed, step, h, xorAt]
    | cons c P =>
      have hp : ¬ p + 1 = rate := by simp only [List.length] at h; omega
      have : feed rate (A, p) (b :: c :: P) = feed rate (xorByte A p b, p + 1) (c :: P) := by simp [feed, step, hp]
      rw [this]; exact ih _ _ (by simp only [List.length] at h ⊢; omega) (by simp)

theorem feed_blocks {rate : Nat} (hr : 0 < rate) (n : Nat) (A : State) (P : Bytes) (h : P.length = n * rate) :
    feed rate (A, 0) P = (absorb rate n A P, 0) := by
  induction n generalizing A P with
  | zero => have : P = [] := List.eq_nil_of_length_eq_zero (by omega); subst this; rfl
  | succ n ih =>
    have hl : rate ≤ P.length := by rw [h, Nat.succ_mul]; omega
    have ht : (P.take rate).length = rate := by rw [List.length_take]; omega
    conv => lhs; rw [← List.take_append_drop rate P]
    rw [feed_append, feed_fill rate A 0 _ (by omega) (fun e => by rw [e] at ht; simp at ht; omega)]
    exact ih _ _ (by rw [List.length_drop, h, Nat.succ_mul]; omega)

theorem feed_pos {rate : Nat} (s : State × Nat) (m : Bytes) (h : s.2 < rate) : (feed rate s m).2 = (s.2 + m.length) % rate := by
  induction m generalizing s with
  | nil => exact (Nat.mod_eq_of_lt h).symm
  | cons b m ih =>
    show (feed rate (step rate s b) m).2 = _
    unfold step; split
    · rename_i e; rw [ih _ (by simp; omega)]
      rw [List.length_cons, show s.2 + (m.length + 1) = rate + m.length by omega, Nat.add_mod_left]; simp
    · rw [ih _ (by simp; omega)]; simp only [List.length_cons]; congr 1; omega

theorem xorByte_zero (A : State) (p : Nat) : xorByte A p 0 = A := by
  apply Array.ext <;> simp [xorByte, Array.getElem_modify]

theorem xorAt_zeros (A : State) (p n : Nat) (P : Bytes) : xorAt A p (List.replicate n 0 ++ P) = xorAt A (p + n) P := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.cons_append, xorAt_cons, xorByte_zero, ih]; congr 1; omega

theorem xorByte_both (A : State) (p d : Nat) (hd : 0 < d ∧ d < 128) :
    xorByte A p (d + 0x80) = xorByte (xorByte A p d) p 0x80 := by
  replace hd := (by decide : ∀ d < 128, (d + 0x80) % 256 = d % 256 ^^^ 0x80 % 256) d hd.2
  apply Array.ext
  · simp [xorByte]
  · intro i h1 h2
    simp only [xorByte, Array.getElem_modify, hd, Nat.shiftLeft_xor_distrib]
    split
    · rw [Nat.xor_assoc]
    · rfl

theorem absorb_pad {rate d : Nat} (hr : 0 < rate) (hd : 0 < d ∧ d < 128) (A : State) (M : Bytes) :
    absorb rate ((pad rate d M).length / rate) A (pad rate d M) = f (close rate d (feed rate (A, 0) M)) := by
  have hm := Nat.mod_lt M.length hr
  have hdm := Nat.div_add_mod M.length rate
  have hlen : (pad rate d M).length = (M.length / rate + 1) * rate := by
    rw [Nat.succ_mul, Nat.mul_comm]; rw [pad_eq hr hd]; simp only [List.length_append]; split <;> simp <;> omega
  have h1 := feed_blocks hr _ A _ hlen
  rw [hlen, Nat.mul_div_cancel _ hr]
  have hp := feed_pos (rate := rate) (A, 0) M hr
  simp only [Nat.zero_add] at hp
  have h2 : absorb rate (M.length / rate + 1) A (pad rate d M) = (feed rate (A, 0) (pad rate d M)).1 := by rw [h1]
  rw [h2, pad_eq hr hd]
  unfold close
  rw [feed_append]
  generalize feed rate (A, 0) M = s at hp
  obtain ⟨B, p⟩ := s
  simp only at hp
  subst hp
  split
  · rename_i e
    rw [feed_fill rate B _ _ (by simp; omega) (by simp)]
    rw [show rate - 1 = M.length % rate by omega, ← xorByte_both _ _ _ hd]; rfl
  · rw [feed_fill rate B _ _ (by simp; omega) (by simp)]
    rw [List.cons_append, xorAt_cons, xorAt_zeros]
    rw [show M.length % rate + 1 + (rate - M.length % rate - 2) = rate - 1 by omega]; rfl

def rate : Dom → Nat | .shake128 => 168 | _ => 136
def suffix : Dom → Nat | .cshake => 0x04 | _ => 0x1F
/-- The state after the fixed first block, if there is one. -/
def start : Dom → State
  | .cshake => f (xorAt (Array.replicate 25 0) 0 cshakePrefix)
  | _ => Array.replicate 25 0

theorem repeat_succ' {α : Type} (g : α → α) (n : Nat) (a : α) : Nat.repeat g n (g a) = Nat.repeat g (n + 1) a := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Nat.repeat] at ih ⊢; rw [ih]

theorem stream_eq (d : Dom) (M : Bytes) (p : Nat) : stream d M p =
    byte (Nat.repeat f (p / rate d + 1) (close (rate d) (suffix d) (feed (rate d) (start d, 0) M))) (p % rate d) := by
  cases d
  · show sponge 136 0x1F M p = _
    unfold sponge; simp only; rw [absorb_pad (by decide) (by decide), repeat_succ']; rfl
  · show sponge 168 0x1F M p = _
    unfold sponge; simp only; rw [absorb_pad (by decide) (by decide), repeat_succ']; rfl
  · show sponge 136 0x04 (cshakePrefix ++ M) p = _
    unfold sponge; simp only; rw [absorb_pad (by decide) (by decide), repeat_succ', feed_append,
      feed_fill 136 _ 0 cshakePrefix (by rw [prefix_length]) (List.ne_nil_of_length_pos (by rw [prefix_length]; decide))]; rfl

theorem stream_lt (d : Dom) (M : Bytes) (p : Nat) : stream d M p < 256 := by
  rw [stream_eq]; exact Nat.mod_lt _ (by decide)

theorem chunks_eq (g : Nat → Nat) (k : Nat) :
    ((List.range k).flatMap fun j => (List.finRange 64).map fun i => g (64 * j + i.val)) = (List.range (64 * k)).map g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, ih, Nat.mul_succ, List.range_add, List.map_append]
    refine congrArg _ ?_
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_map]
    apply List.ext_getElem <;> simp

theorem oracle_stream (d : Dom) (M : Bytes) (n : Nat) : Lang.stream keccakOracle d M n = (List.range n).map (stream d M) := by
  have : ∀ j, (keccakOracle (d, M, j)).bytes = (List.finRange 64).map fun i => stream d M (64 * j + i.val) := fun j => by
    exact List.map_congr_left fun i _ => oracle_val ..
  unfold Lang.stream
  simp only [this, chunks_eq, ← List.map_take, List.take_range]
  congr 2; omega

/-- The streams of the oracle are H and G of FIPS 204. -/
theorem stream_H (M : Bytes) (n : Nat) : Lang.stream keccakOracle .shake256 M n = OnLists.nats (Standards.Fips204.H (OnLists.bytes M) n).toList :=
  (oracle_stream ..).trans (_root_.Keccak.map_H M n)
theorem stream_G (M : Bytes) (n : Nat) : Lang.stream keccakOracle .shake128 M n = OnLists.nats (Standards.Fips204.G (OnLists.bytes M) n).toList :=
  (oracle_stream ..).trans (_root_.Keccak.map_G M n)

end Threshold.Keccak
