import CellCircuit.BlockGateTables
import CellCircuit.RealBlake3World
/-! Soundness: the four plane layers of NL make a block a true call with the block circuit's selector and adder rows. -/
namespace BlockPlanes
open BlakeCompression Bits
variable {z : Nat → BitVec 64} {U : Nat → Nat → Bool}
theorem wd_bit {n a i} (h : i < 32) : (wd z U n a).getLsbD i = wire z U n a i := by rw [wd, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE]; simp [List.getD, h]
theorem step_g {s a b c d m₀ m₁ k} (h : ∀ j < 6, rd (step s a b c d m₀ m₁ k).p j ^^^ rd (step s a b c d m₀ m₁ k).r j ^^^ k j = rd (step s a b c d m₀ m₁ k).p j + rd (step s a b c d m₀ m₁ k).r j)
    (x : k 6 = (step s a b c d m₀ m₁ k).x.rotateRight 7) : (step s a b c d m₀ m₁ k).next = g s a b c d m₀ m₁ := by
  have r0 : ∀ x l, rd (x :: l) 0 = x := fun _ _ => rfl
  have r1 : ∀ x l n, rd (x :: l) (n + 1) = rd l n := fun _ _ _ => rfl
  have h0 := h 0 (by omega); have h1 := h 1 (by omega); have h2 := h 2 (by omega); have h3 := h 3 (by omega); have h4 := h 4 (by omega); have h5 := h 5 (by omega)
  simp only [step, g, r0, r1] at h0 h1 h2 h3 h4 h5 x ⊢
  rw [x, h5, h4, h3, h2, h1, h0]
variable (R : Rows z U)
include R
theorem next_wire {n a i} (hn : n < 56) (ha : a < 7) (hi : i < 32) (e : a = 6 ∨ i < 31) : let h := stp z U n (st z U n)
    wire z U n a ((i + 1) % 32) = if a = 6 then h.x.getLsbD ((i + 8) % 32) else (((rd h.p a).getLsbD i ^^ wire z U n a i) && ((rd h.r a).getLsbD i ^^ wire z U n a i)) ^^ wire z U n a i := by
  have := R.1 n hn a ha i hi
  generalize stp z U n _ = h at this ⊢
  have w : wire z U n a ((i + 1) % 32) = if i % 4 = 3 then w0 z n a ((i / 4 + 1) % 8) else U (i % 4 + 1) (pos n a (i / 4)) := by
    unfold wire; split <;> split <;> first | omega | (congr 2 <;> omega) | (congr 1; omega)
  rw [w]; unfold gate at this; dsimp only at this ⊢
  by_cases b : a = 6
  · rw [if_pos b] at this ⊢; revert this
    by_cases c : i % 4 = 3 <;> simp only [c, ABC.T, if_true, if_false, beq_self_eq_true, bne_self_eq_false, Bool.true_and, Bool.false_and, beq_eq_false_iff_ne.2, bne_iff_ne.2, ne_eq, not_false_eq_true, Bool.xor_false, Bool.false_xor]
    · cases BitVec.getLsbD _ _ <;> cases w0 z n a _ <;> simp
    · exact Eq.symm
  · rw [if_neg b, if_neg (by omega)] at this; rw [if_neg b]; revert this
    by_cases c : i % 4 = 3 <;> simp only [c, ABC.T, if_true, if_false, beq_self_eq_true, bne_self_eq_false, Bool.true_and, Bool.false_and, beq_eq_false_iff_ne.2, bne_iff_ne.2, ne_eq, not_false_eq_true, Bool.xor_false]
    · generalize (_ && _) = x; cases x <;> cases wire z U n a i <;> cases w0 z n a _ <;> simp
    · exact Eq.symm
theorem st_g {n} (hn : n < 56) : st z U (n + 1) = g (st z U n) (ix n 0) (ix n 1) (ix n 2) (ix n 3) (rd (msg z (n / 8)) (2 * (n % 8))) (rd (msg z (n / 8)) (2 * (n % 8) + 1)) := by
  refine step_g (fun j hj => BitVec.eq_of_getLsbD_eq fun i hi => ?_) (BitVec.eq_of_getLsbD_eq fun i hi => ?_)
  · have := (Word.carry_iff _ _ false (wire z U n j) 31).1 ⟨by simp [wire, w0, hj], fun i l => by
      have := next_wire R hn (a := j) (by omega) (i := i) (by omega) (.inr l)
      dsimp only at this; rw [if_neg (by omega), Nat.mod_eq_of_lt (by omega)] at this; rw [this, Bool.xor_comm (_ && _), ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]⟩ i (by omega)
    rw [BitVec.getLsbD_add hi, BitVec.getLsbD_xor, BitVec.getLsbD_xor, wd_bit hi, this, Bool.xor_assoc]; rfl
  · have := next_wire R hn (a := 6) (by omega) (i := (i + 31) % 32) (by omega) (.inl rfl)
    simp only [if_true] at this; rw [show ((i + 31) % 32 + 1) % 32 = i by omega] at this
    rw [wd_bit hi, this, BitVec.getLsbD_rotateRight]
    by_cases c : i < 25 <;> simp only [c, hi, decide_true, decide_false, cond_true, cond_false, Bool.true_and, stp] <;> congr 1 <;> omega
theorem st_rounds : ∀ k r, r + k = 7 → rounds k (st z U (8 * r)) (msg z r) = st z U 56
  | 0, r, h => by rw [show r = 7 from h]; rfl
  | k + 1, r, h => by
    have e : ∀ i < 8, st z U (8 * r + i + 1) = g (st z U (8 * r + i)) (ix i 0) (ix i 1) (ix i 2) (ix i 3) (rd (msg z r) (2 * i)) (rd (msg z r) (2 * i + 1)) := fun i l => by
      have x : ∀ t, ix (8 * r + i) t = ix i t := fun t => by unfold ix; rw [show (8 * r + i) % 8 = i % 8 by omega]; omega
      rw [st_g R (by omega), x, x, x, x, show (8 * r + i) / 8 = r by omega, show (8 * r + i) % 8 = i by omega]
    rw [← st_rounds k (r + 1) (by omega), rounds, show 8 * (r + 1) = 8 * r + 7 + 1 from rfl, e 7, e 6, e 5, e 4, e 3, e 2, e 1, e 0] <;> first | rfl | omega
omit R in
theorem halves8 {q} {f : Nat → W} (h : ∀ i < 8, ∀ b < 32, bt z (q + i / 2) (32 * (i % 2) + b) = (f i).getLsbD b) : halves z (2 * q) 8 = (List.range 8).map f := by
  rw [halves, List.range'_eq_map_range, List.map_map]
  refine List.map_congr_left fun i m => BitVec.eq_of_getLsbD_eq fun b l => ?_
  rw [← h i (List.mem_range.1 m) b l, Function.comp, half, BitVec.getLsbD_extractLsb', show (2 * q + i) / 2 = q + i / 2 by omega, show (2 * q + i) % 2 = i % 2 by omega]; simp [l, bt]
theorem leafBK : Leaf.BK Leaf.RealLg z := by
  have v := st_rounds R 7 0 rfl
  have at' : ∀ c i b, i < 8 → b < 32 → (4 * c + i / 2) % 4 = i / 2 ∧ (32 * (i % 2) + b) % 32 = b ∧ ∀ t, t + 2 * (i / 2) + (32 * (i % 2) + b) / 32 = i + t := fun _ _ _ _ _ => ⟨by omega, by omega, fun _ => by omega⟩
  refine Leaf.rel_bk (.trans (halves8 (q := 184) (f := fun i => rd (st z U 56) i ^^^ rd (st z U 56) (i + 8)) fun i x b y => ?_) (by rw [← v]; rfl)) (fun u x on => BitVec.eq_of_getLsbD_eq fun b y => ?_) ?_ fun on x =>
    .trans (halves8 (q := 180) (f := fun i => rd (st z U 56) (i + 8) ^^^ rd (halves z 352 8) i) fun i l b y => ?_) (by rw [← v]; simp only [st, bt, on, if_true, List.map_id']; rfl)
  · have := R.2 (4 * 5 + i / 2) (by omega) (32 * (i % 2) + b) (by omega)
    simp (disch := omega) only [chk, if_neg, at' 5 i b x y, ABC.T] at this; simpa using this
  · have := R.2 u (by omega) b y
    simp only [chk, x, if_true, ABC.T, bt, on] at this; simpa [Block.inW] using this
  · have c := (Word.carry_iff (z 188) (z 189) (Block.cin z) (fun b => if b < 64 then bt z 190 b else bt z 191 0) 64).1 ⟨by simpa [chk, ABC.T, bt, Block.cin] using R.2 18 (by omega) 1 (by omega), fun b l => by
      have := R.2 16 (by omega) b l; simp only [l, if_true, show b + 1 < 64 ↔ b < 63 by omega]; simpa [chk, ABC.T, bt] using this⟩
    refine ⟨BitVec.eq_of_getLsbD_eq fun b y => ?_, ?_, fun i l => ?_, BitVec.eq_of_getLsbD_eq fun b y => ?_⟩
    · rw [BitVec.getLsbD_add_add_bool y, ← c b (by omega), if_pos y, BitVec.getLsbD_xor, BitVec.getLsbD_xor, Bool.xor_assoc]; rfl
    · simpa [BitVec.carry, bt, Nat.mod_eq_of_lt (z 188).isLt, Nat.mod_eq_of_lt (z 189).isLt] using c 64 (by omega)
    · by_cases y : i < 64
      · have := R.2 18 (by omega) i y; simpa (disch := omega) [chk, ABC.T, bt, if_neg] using this
      · exact BitVec.getLsbD_of_ge _ _ (by omega)
    · have := R.2 17 (by omega) b y; rw [BitVec.getLsbD_and]; simp [chk, ABC.T, bt] at this; exact this.symm
  · have := R.2 (4 * 3 + i / 2) (by omega) (32 * (i % 2) + b) (by omega)
    simp (disch := omega) only [chk, if_neg, if_pos, at' 3 i b l y, ABC.T] at this
    have k : (rd (halves z 352 8) i).getLsbD b = bt z (176 + i / 2) (32 * (i % 2) + b) := by
      rw [halves8 (q := 176) (f := fun i => (z (176 + i / 2)).extractLsb' (32 * (i % 2)) 32) fun _ _ _ l => by simp [l, bt]]; simp [rd, l, y, bt]
    rw [BitVec.getLsbD_xor, k]; rw [show bt z 167 63 = true from x] at this; revert this
    cases bt z (180 + _) _ <;> cases bt z (176 + _) _ <;> simp
end BlockPlanes
#print axioms BlockPlanes.leafBK
