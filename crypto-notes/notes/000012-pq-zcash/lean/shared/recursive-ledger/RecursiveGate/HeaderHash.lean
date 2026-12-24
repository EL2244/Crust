import RecursiveGate.KeyedBlake3Xof
/-! The header hash is the first output half of xof. -/
namespace RecursiveGate
open CompiledCircuits TowerField Leaf FrameRows
variable (c : Cf) (k : Dg) (m : List K)
theorem q4_dg (o) : q4 0 m.length (m.getD · 0) o = dg m o := by
  have g : ∀ i, (if i < m.length then m.getD i 0 else 0) = m.getD i 0 := fun i => by split; rfl; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
  simp only [q4, g, dg]
theorem go_chn (h : 128 < m.length) {a e} (u : a % 16 = 0 ∧ e < 16 ∧ a + e ≤ (m.length - 1) / 8 ∧ (e = 15 ∨ a + e = (m.length - 1) / 8)) : go (fV c) 0 m.length (m.getD · 0) a (e + 1) k = lo c (chn c k m a e).1 := by
  have s : ∀ j r v, j + r = e → fV c ((a + j) / 16) (8 * min 8 (m.length - 8 * (a + j))) (16 + ((a + j) % 16 == 0).toNat + 2 * (r == 0).toNat) v (dg m (8 * (a + j))) (dg m (8 * (a + j) + 4)) = lo c (bk m (a + j) v) := fun j r v y => by
    have p : (lfk (a + j) m.length).1 = 8 * min 8 (m.length - 8 * (a + j)) := by simp only [lfk]; split <;> omega
    have q : (a + j == (m.length - 1) / 8 || (a + j) % 16 == 15) = (r == 0) := by rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, beq_iff_eq]; omega
    simp only [lo, bk, lfK, fV, p]; simp only [lfk, q, show decide ((m.length - 1) / 8 < 16) = false from decide_eq_false (by omega), Bool.and_false, Bool.toNat_false, Nat.mul_zero, Nat.add_zero]
  have : ∀ r j, j + r = e → go (fV c) 0 m.length (m.getD · 0) (a + (j + 1)) r (lo c (chn c k m a j).1) = lo c (chn c k m a e).1 := fun r => by
    induction r with
    | zero => exact fun j y => y ▸ rfl
    | succ r i => intro j y; rw [FrameRows.go, q4_dg, q4_dg, s (j + 1) r _ (by omega)]; exact i (j + 1) (by omega)
  rw [FrameRows.go, q4_dg, q4_dg]; exact (congrArg _ (s 0 e k (by omega))).trans (this e 0 (by omega))
theorem xof_kh (h : 128 < m.length ∧ m.length ≤ 256) : (xof c k m 0).1 = kh (fV c) 0 m.length (m.getD · 0) k := by
  rw [kh, show (m.length + 7) / 8 - 16 = (m.length - 1) / 8 - 16 + 1 by omega, go_chn c k m h.1 (e := 15) (by omega), go_chn c k m h.1 (by omega), xof, top, show (m.length + 127) / 128 = 2 by omega]
  simp only [tr, Nat.reducePow, Nat.reduceLeDiff, Nat.le_refl, if_true, if_false, show min 15 ((m.length - 1) / 8 - 16 * 0) = 15 by omega, show min 15 ((m.length - 1) / 8 - 16 * (0 + 1)) = (m.length - 1) / 8 - 16 by omega]; rfl
#print axioms xof_kh
end RecursiveGate
