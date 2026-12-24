import RecursiveGate.StoredTableRows
import RecursiveGate.FastEvaluators
import RecursiveGate.Interface
/-! The test gives RowsW. -/
set_option linter.deprecated false
namespace RecursiveGate
open TowerProofs TowerField CompiledCircuits RecursiveVerifier RecursiveVerifier.ProductDecider Finset
open LedgerRules.BackendDecider hiding V om el ch add rd sq Out run sum prod
variable {st : ℕ} {t k b : ByteArray}
theorem sl_bit (W o) {s i} (a : s < 64) (c : i < 64) : ∀ n r, (sl W o (.ofNat s) n r).toBitVec.getLsbD i = if i < n then W[o + 256 * i]!.toBitVec.getLsbD s else r.toBitVec.getLsbD (i - n)
  | 0, _ => rfl
  | n + 1, r => by
    rw [sl, sl_bit W o a c n]
    rcases lt_trichotomy i n with h | rfl | h
    · rw [if_pos h, if_pos (by omega)]
    · simp [Nat.mod_eq_of_lt a]
    · rw [if_neg (by omega), if_neg (by omega)]; obtain ⟨j, rfl⟩ : ∃ j, i = n + 1 + j := ⟨i - (n + 1), by omega⟩
      simp [show n + 1 + j - n = j + 1 by omega, show j + 1 < 64 by omega, -BitVec.getLsbD_eq_getElem]
/-- bit p of the three limbs -/
def lb (p : ℕ) (x : F) : Bool := (if p < 64 then x.a else if p < 128 then x.b else x.c).toBitVec.getLsbD (p % 64)
theorem lb_cut (g) {p} (h : p < 192) (y : ℕ) : lb p (cutB st t g)[y]! = Bits.col (RowChecker.blk (asg st t) (192 * g + p)) y := by
  by_cases l : y < 16384; swap
  · rw [getElem!_neg _ y (by simpa [cutB] using l), Bits.col, BitVec.getLsbD_of_ge _ _ (by omega), lb, show (default : F) = ⟨0, 0, 0⟩ from rfl]; simp
  have m := Nat.mod_lt p (show 0 < 64 by omega)
  rw [getElem!_pos _ y (by simpa [cutB]), show lb p _ = (sl ((Array.range 49152).map fun c => wt st t (49152 * g + c)) (16384 * (p / 64) + y % 256) (.ofNat (y / 256)) 64 0).toBitVec.getLsbD (p % 64) by
    simp only [lb, cutB, Array.getElem_map, Array.getElem_range]; split_ifs; exacts [by rw [show p / 64 = 0 by omega], by rw [show p / 64 = 1 by omega], by rw [show p / 64 = 2 by omega]], sl_bit _ _ (by omega) m, if_pos m, getElem!_pos _ _ (by simp; omega), Array.getElem_map, Array.getElem_range, Bits.col, RowChecker.blk, asg]
  congr 3; omega
theorem lb_fold (p) (T : Fs) {z} (h : ∀ y : ℕ, lb p T[y]! = Bits.col z y) : ∀ (l : List ℕ) s, lb p (l.foldl (fun s j => s + T[j]!) s) = (lb p s ^^ Bits.ev z l)
  | [], _ => (Bool.xor_false _).symm
  | y :: l, s => by rw [List.foldl_cons, lb_fold p T h l, Bits.ev, ← h, ← Bool.xor_assoc]; congr 1; unfold lb; split_ifs <;> exact BitVec.getLsbD_xor
attribute [local irreducible] cutB krow ko kl in
theorem blkB_ok {q} (h : blkB st t k q = true) (j) : ∀ r < 16384, let e := fun i => Bits.ev (RowChecker.blk (asg st t) j) (kl k (ko k)[i]! r); (e q && e (q + 1)) = e (q + 2) := fun r l => by
  by_cases c : j / 192 < t.size / 8 / st / 192 + 1
  · simp only [blkB, LedgerRules.BackendDecider.par, Array.all_eq_true_iff_forall_mem, Array.forall_mem_map, Array.mem_range, Task.spawn, id, Nat.all_eq_finRange_all, List.all_eq_true, decide_eq_true_eq] at h
    have z : lb (j % 192) 0 = false := by unfold lb; split_ifs <;> exact BitVec.getLsbD_zero
    have := congrArg (lb (j % 192)) (h _ c ⟨r, l⟩ (List.mem_finRange _))
    rw [show ∀ a b, lb (j % 192) (an a b) = (lb (j % 192) a && lb (j % 192) b) from fun a b => by unfold lb; split_ifs <;> exact BitVec.getLsbD_and] at this
    simpa only [krow_eq, lb_fold _ _ (lb_cut _ (Nat.mod_lt j (by omega))), z, Bool.false_xor, Nat.div_add_mod] using this
  have z : ∀ l, Bits.ev (RowChecker.blk (asg st t) j) l = false := fun l => by
    induction l with | nil => rfl | cons y l i => ?_
    rw [Bits.ev, i, Bits.col, RowChecker.blk, asg, wt]; split; swap; simp
    have := Nat.lt_mul_div_succ (t.size / 8) (show 0 < st by omega); have := Nat.mul_le_mul_left st (show t.size / 8 / st + 1 ≤ (256 * j + y % 256) / 256 by omega)
    rw [wu, if_neg (by omega)]; simp
  simp only [z, Bool.false_and]
theorem lc_eq (r) {q} (l : q < 32) : φ (lcF st t b (offs b) (2 ^ kb b) r q) = iF (lcv (asg st t) (Gm b q r)) := by
  have : ∀ o r y, φ (rowF st t b o r y) = iF (lcv (asg st t) (rowC b o r y)) := fun o r y => by
    rw [rowF, ents_eq, rowC_eq, show φ ⟨0, 0, 0⟩ = 0 from φ_0, zero_add]; simp only [wn_eq, at_, mul_add, ← add_assoc, φ_kf]; generalize cnt b o r = n
    induction n with | zero => exact iF_zero.symm | succ n i => rw [sum_range_succ, List.range_succ, List.map_append, RowChecker.lcv_append, iF_add, i, List.map_singleton, RowChecker.lcv_cons, RowChecker.lcv_nil, RowChecker.fadd_zero, iF_mul, RowChecker.iF_kT]; rfl
  rw [lcF, Gm, if_pos l, matC]; simp only [wn_eq, kb]; split_ifs; exacts [this .., this .., φ_0.trans iF_zero.symm]
attribute [local irreducible] lcF Gm blkB offs in
theorem rowsB_ok (R : Rg) (i) {x} (h : rowsB st t (R.C i) R.k (R.sh i).isRight (R.s i).nb x = true) : RowsW (R.s i) (R.kl i) (Gm (R.C i)) x (asg st t) := by
  simp only [rowsB, glueB, LedgerRules.BackendDecider.par, Array.all_eq_true_iff_forall_mem, Array.forall_mem_map, Array.mem_range, Task.spawn, id, Nat.all_eq_finRange_all, List.all_eq_true, decide_eq_true_eq, Bool.and_eq_true, fm_eq] at h
  refine ⟨fun j l => h.1.1 ⟨j, l⟩ (List.mem_finRange _), fun j _ r l => ?_, fun r l => ?_⟩
  · have := blkB_ok h.2 j r l; unfold Rg.kl; generalize R.sh i = s at this; cases s
    · simpa [kr, ProductDecider.pm, l] using this
    by_cases c : r / 128 % 8 < 6
    · simpa [kw_eq, l, c] using this
    · simp [RecursiveVerifier.kw, c, Bits.ev]
  obtain ⟨u, v, w⟩ := h.1.2 (r % 4) (Nat.mod_lt _ (by omega)) ⟨r / 4, by rw [pow_add] at l; omega⟩ (List.mem_finRange _)
  rw [Nat.div_add_mod] at u v w
  refine ⟨iF_inj (by rw [iF_mul, ← lc_eq _ (by omega), ← lc_eq _ (by omega), ← lc_eq _ (by omega), ← u, φ_mul]), (iF_eq_zero _).1 (by rw [← lc_eq _ (by omega), v, φ_0]), iF_inj ?_⟩
  rw [iF_dotv, ← lc_eq _ (by omega), ← w, ProductDecider.φ_sum, List.map_map, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  exact sum_congr rfl fun j m => by have := mem_range.1 m; rw [φ_mul, lc_eq _ (by omega), lc_eq _ (by omega)]; rfl
#print axioms rowsB_ok
end RecursiveGate
