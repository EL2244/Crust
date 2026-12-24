import Faest.Proof.CtxOK
import Faest.Proof.Bits
/-! Index arithmetic for the parameters and the challenge blocks. -/
namespace Faest
namespace Params
variable {P : Params} (hP : Ctx.ParamsOK P)

theorem N_pos (P : Params) (i : Nat) : 0 < P.N i := Nat.two_pow_pos _

include hP

theorem tau_pos : 0 < P.tau := by have := hP.tau_ge; omega
theorem tau1_lt : P.tau1 < P.tau := Nat.mod_lt _ (tau_pos hP)
theorem k_ge : 2 ≤ P.k := by
  have : 0 < P.nD / P.tau := Nat.div_pos hP.tau_le (tau_pos hP)
  unfold k; omega
theorem d_pos (i : Nat) : 1 ≤ P.d i := by have := k_ge hP; unfold d; split <;> omega
theorem nD_add_w : P.nD + P.w = P.lam := by have := hP.w_lt; unfold nD; omega
theorem nD_lt : P.nD < P.lam := by have := hP.w_lt; have := hP.w_pos; unfold nD; omega

omit hP in
theorem d_le_d0 (P : Params) (i : Nat) : P.d i ≤ P.d 0 := by unfold d; split <;> split <;> omega
omit hP in
theorem lo_zero (P : Params) : P.lo 0 = 0 := by
  unfold lo; split
  · simp
  · have : P.tau1 = 0 := by omega
    simp [this]

theorem lo_succ (i : Nat) : P.lo (i + 1) = P.lo i + P.d i := by
  have := k_ge hP
  unfold lo d
  by_cases h1 : i + 1 < P.tau1
  · rw [ite_eq_left h1, ite_eq_left (by omega), ite_eq_left (by omega), Nat.succ_mul]
  · by_cases h2 : i < P.tau1
    · have : P.tau1 = i + 1 := by omega
      rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left h2, this, Nat.succ_mul]; simp
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h2, show i + 1 - P.tau1 = (i - P.tau1) + 1 by omega,
        Nat.succ_mul]; omega

theorem nD_eq : P.nD = P.tau1 * P.k + (P.tau - P.tau1) * (P.k - 1) := by
  have h1 := Nat.div_add_mod P.nD P.tau
  have h2 := tau1_lt hP
  have h3 : P.k - 1 = P.nD / P.tau := by unfold k; exact Nat.add_sub_cancel _ _
  have h4 : P.tau1 * P.k = P.tau1 * (P.nD / P.tau) + P.tau1 := by unfold k; rw [Nat.mul_succ]
  have h5 : P.tau1 * (P.nD / P.tau) + (P.tau - P.tau1) * (P.nD / P.tau) = P.tau * (P.nD / P.tau) := by
    rw [← Nat.add_mul]; congr 1; omega
  rw [h3, h4]; unfold tau1 at *; omega

theorem lo_tau : P.lo P.tau = P.nD := by
  have := tau1_lt hP
  rw [nD_eq hP]; unfold lo; rw [ite_eq_right (by omega)]

theorem lo_add_le {i j : Nat} (h : i < j) : P.lo i + P.d i ≤ P.lo j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [lo_succ hP]
    by_cases hj : i = j
    · subst hj; omega
    · have := ih (by omega); omega

theorem lo_mono {i j : Nat} (h : i ≤ j) : P.lo i ≤ P.lo j := by
  by_cases hj : i = j
  · subst hj; omega
  · have := lo_add_le hP (show i < j by omega); omega

theorem lo_add_d_le {i : Nat} (h : i < P.tau) : P.lo i + P.d i ≤ P.nD := by
  rw [← lo_tau hP]; exact lo_add_le hP h

theorem blk_spec (j : Nat) : P.lo (P.blk j) ≤ j ∧ j < P.lo (P.blk j) + P.d (P.blk j) := by
  have hk := k_ge hP
  unfold blk
  split
  · next h =>
    have hlt : j / P.k < P.tau1 := (Nat.div_lt_iff_lt_mul (by omega)).2 h
    unfold lo d; rw [ite_eq_left hlt, ite_eq_left hlt]
    have := Nat.div_add_mod j P.k
    have := Nat.mod_lt j (show 0 < P.k by omega)
    rw [Nat.mul_comm]; omega
  · next h =>
    unfold lo d; rw [ite_eq_right (Nat.not_lt.2 (Nat.le_add_right _ _)), ite_eq_right (Nat.not_lt.2 (Nat.le_add_right _ _)),
      Nat.add_sub_cancel_left]
    have := Nat.div_add_mod (j - P.tau1 * P.k) (P.k - 1)
    have := Nat.mod_lt (j - P.tau1 * P.k) (show 0 < P.k - 1 by omega)
    rw [Nat.mul_comm ((j - P.tau1 * P.k) / (P.k - 1))]; omega

theorem lo_blk_le (j : Nat) : P.lo (P.blk j) ≤ j := (blk_spec hP j).1
theorem sub_lo_blk_lt (j : Nat) : j - P.lo (P.blk j) < P.d (P.blk j) := by
  have := blk_spec hP j; omega

theorem blk_eq {i j : Nat} (h1 : P.lo i ≤ j) (h2 : j < P.lo i + P.d i) : P.blk j = i := by
  have hb := blk_spec hP j
  rcases Nat.lt_trichotomy (P.blk j) i with h | h | h
  · have := lo_add_le hP h; omega
  · exact h
  · have := lo_add_le hP h; omega

theorem blk_lo_add {i b : Nat} (hb : b < P.d i) : P.blk (P.lo i + b) = i :=
  blk_eq hP (by omega) (by omega)

theorem blk_lt {j : Nat} (h : j < P.nD) : P.blk j < P.tau := by
  apply Nat.lt_of_not_le; intro hle
  have := lo_mono hP hle
  have := lo_blk_le hP j
  rw [lo_tau hP] at *; omega

theorem lo_add_lt {i b : Nat} (hi : i < P.tau) (hb : b < P.d i) : P.lo i + b < P.nD := by
  have := lo_add_d_le hP hi; omega

theorem two_pow_k : 2 ^ P.k = 2 * 2 ^ (P.k - 1) := by
  have := k_ge hP
  rw [show P.k = (P.k - 1) + 1 by omega, Nat.pow_succ]; simp; omega

theorem L_eq : P.L = P.tau * 2 ^ (P.k - 1) + P.tau1 * 2 ^ (P.k - 1) := by
  have := tau1_lt hP
  have h : P.tau1 * 2 ^ (P.k - 1) + (P.tau - P.tau1) * 2 ^ (P.k - 1) = P.tau * 2 ^ (P.k - 1) := by
    rw [← Nat.add_mul]; congr 1; omega
  unfold L; rw [two_pow_k hP, Nat.mul_left_comm]; omega

theorem L_ge : 2 * P.tau ≤ P.L := by
  have hk := k_ge hP
  have : 2 ^ 1 ≤ 2 ^ (P.k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have := Nat.mul_le_mul_left P.tau this
  rw [L_eq hP]; omega

theorem sum_N_aux (n : Nat) : ((List.range n).map P.N).sum =
    n * 2 ^ (P.k - 1) + min n P.tau1 * 2 ^ (P.k - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Nat.succ_mul]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, N, d]
    split
    · rw [show min (n + 1) P.tau1 = min n P.tau1 + 1 by omega, Nat.succ_mul, two_pow_k hP]; omega
    · rw [show min (n + 1) P.tau1 = min n P.tau1 by omega]; omega

theorem sum_N : ((List.range P.tau).map P.N).sum = P.L := by
  have := tau1_lt hP
  rw [sum_N_aux hP, L_eq hP, show min P.tau P.tau1 = P.tau1 by omega]

theorem N_cases {i j : Nat} (hj : j < P.N i) (h : ¬ j < 2 ^ (P.k - 1)) :
    i < P.tau1 ∧ j = 2 ^ (P.k - 1) + j % 2 ^ (P.k - 1) := by
  unfold N d at hj
  split at hj
  · next hi =>
    refine ⟨hi, ?_⟩
    rw [two_pow_k hP] at hj
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  · omega

omit hP in
private theorem mul_add_lt {t j H i : Nat} (hj : j < H) (hi : i < t) : t * j + i < t * H := by
  have := Nat.mul_le_mul_left t (show j + 1 ≤ H by omega)
  rw [Nat.mul_succ] at this; omega

omit hP in
private theorem mul_add_inj {t j j' i i' : Nat} (hi : i < t) (hi' : i' < t)
    (h : t * j + i = t * j' + i') : i = i' ∧ j = j' := by
  have h1 := congrArg (· % t) h
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hi'] at h1
  subst h1
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (show 0 < t by omega) (Nat.add_right_cancel h)⟩

omit hP in
theorem pos_ge (P : Params) (i j : Nat) : P.L - 1 ≤ P.pos i j := by unfold pos; split <;> omega

theorem pos_lt {i j : Nat} (hi : i < P.tau) (hj : j < P.N i) : P.pos i j < 2 * P.L - 1 := by
  have hL := L_eq hP
  have := L_ge hP
  have := hP.tau_ge
  unfold pos; split
  · next h => have := mul_add_lt h hi; omega
  · next h =>
    have := mul_add_lt (Nat.mod_lt j (Nat.two_pow_pos (P.k - 1))) (N_cases hP hj h).1
    omega

theorem pos_inj {i j i' j' : Nat} (hi : i < P.tau) (hj : j < P.N i) (hi' : i' < P.tau)
    (hj' : j' < P.N i') (h : P.pos i j = P.pos i' j') : i = i' ∧ j = j' := by
  unfold pos at h
  split at h <;> split at h
  · exact mul_add_inj hi hi' (by omega)
  · next h1 _ => have := mul_add_lt h1 hi; omega
  · next _ h1 => have := mul_add_lt h1 hi'; omega
  · next h1 h2 =>
    have a := N_cases hP hj h1
    have b := N_cases hP hj' h2
    have := mul_add_inj (j := j % 2 ^ (P.k - 1)) (j' := j' % 2 ^ (P.k - 1)) a.1 b.1 (by omega)
    omega

end Params

namespace Ctx
variable {C : Ctx}

theorem idx_lt (δ : C.Chal) (i : Nat) : C.idx δ i < C.P.N i := BitVec.isLt _

theorem testBit_idx (δ : C.Chal) (i b : Nat) :
    (C.idx δ i).testBit b = (decide (b < C.P.d i) && δ.getLsbD (C.P.lo i + b)) := by
  unfold idx; rw [← BitVec.getLsbD, BitVec.getLsbD_extractLsb']

theorem getLsbD_lo_add (δ : C.Chal) {i b : Nat} (hb : b < C.P.d i) :
    δ.getLsbD (C.P.lo i + b) = (C.idx δ i).testBit b := by simp [testBit_idx, hb]

theorem idx_xor (a b : C.Chal) (i : Nat) : C.idx (a ^^^ b) i = C.idx a i ^^^ C.idx b i := by
  apply Nat.eq_of_testBit_eq; intro t
  simp only [testBit_idx, Nat.testBit_xor, BitVec.getLsbD_xor]
  cases decide (t < C.P.d i) <;> simp

@[simp] theorem idx_zero (i : Nat) : C.idx 0 i = 0 := by
  apply Nat.eq_of_testBit_eq; intro t; simp [testBit_idx]

theorem getLsbD_concatBlocks (f : Nat → Nat) (j : Nat) : (C.concatBlocks f).getLsbD j =
    (decide (j < C.P.nD) && (f (C.P.blk j)).testBit (j - C.P.lo (C.P.blk j))) := by
  unfold concatBlocks; rw [getLsbD_bvOfFn]

theorem concatBlocks_xor (f g : Nat → Nat) :
    C.concatBlocks (fun i => f i ^^^ g i) = C.concatBlocks f ^^^ C.concatBlocks g := by
  unfold concatBlocks; rw [← bvOfFn_xor]; simp only [Nat.testBit_xor]

variable (hP : ParamsOK C.P)
include hP

theorem getLsbD_eq_idx (δ : C.Chal) (j : Nat) :
    δ.getLsbD j = (C.idx δ (C.P.blk j)).testBit (j - C.P.lo (C.P.blk j)) := by
  have := Params.lo_blk_le hP j
  rw [← getLsbD_lo_add δ (Params.sub_lo_blk_lt hP j)]; congr 1; omega

theorem chal_ext {a b : C.Chal} (h : ∀ i, i < C.P.tau → C.idx a i = C.idx b i) : a = b :=
  bv_ext fun j hj => by rw [getLsbD_eq_idx hP a, getLsbD_eq_idx hP b, h _ (Params.blk_lt hP hj)]

theorem concatBlocks_congr {f g : Nat → Nat} (h : ∀ i, i < C.P.tau → f i = g i) :
    C.concatBlocks f = C.concatBlocks g :=
  bvOfFn_congr fun j hj => by rw [h _ (Params.blk_lt hP hj)]

theorem getLsbD_concatBlocks_lo (f : Nat → Nat) {i b : Nat} (hi : i < C.P.tau) (hb : b < C.P.d i) :
    (C.concatBlocks f).getLsbD (C.P.lo i + b) = (f i).testBit b := by
  rw [getLsbD_concatBlocks, Params.blk_lo_add hP hb]; simp [Params.lo_add_lt hP hi hb]

theorem idx_concatBlocks (f : Nat → Nat) {i : Nat} (hi : i < C.P.tau) :
    C.idx (C.concatBlocks f) i = f i % C.P.N i := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [testBit_idx, Params.N, Nat.testBit_mod_two_pow]
  by_cases ht : t < C.P.d i
  · rw [getLsbD_concatBlocks_lo hP f hi ht]
  · simp [ht]

theorem idx_concatBlocks_of_lt {f : Nat → Nat} {i : Nat} (hi : i < C.P.tau) (h : f i < C.P.N i) :
    C.idx (C.concatBlocks f) i = f i := by rw [idx_concatBlocks hP f hi, Nat.mod_eq_of_lt h]

theorem concatBlocks_idx (δ : C.Chal) : C.concatBlocks (C.idx δ) = δ :=
  chal_ext hP fun i hi => idx_concatBlocks_of_lt hP hi (idx_lt δ i)

theorem grindOk_iff (ch3 : C.Key) :
    C.grindOk ch3 = true ↔ ∀ j, C.P.nD ≤ j → ch3.getLsbD j = false := by
  have hw := Params.nD_add_w hP
  unfold grindOk; rw [beq_iff_eq]
  constructor
  · intro h j hj
    by_cases hl : j < C.P.lam
    · have := congrArg (·.getLsbD (j - C.P.nD)) h
      simp only [BitVec.getLsbD_extractLsb'] at this
      rw [show C.P.nD + (j - C.P.nD) = j by omega] at this
      simpa [show j - C.P.nD < C.P.w by omega] using this
    · exact BitVec.getLsbD_of_ge _ _ (by omega)
  · intro h
    apply bv_ext; intro i _
    rw [BitVec.getLsbD_extractLsb', h _ (by omega)]; simp

theorem eq_setWidth_of_grindOk {ch3 : C.Key} (h : C.grindOk ch3 = true) :
    ch3 = (ch3.setWidth C.P.nD).setWidth C.P.lam := by
  apply bv_ext; intro j hj
  simp only [BitVec.getLsbD_setWidth, hj, decide_true, Bool.true_and]
  by_cases h2 : j < C.P.nD
  · simp [h2]
  · rw [(grindOk_iff hP ch3).1 h j (by omega)]; simp

theorem grindOk_inj {a b : C.Key} (ha : C.grindOk a = true) (hb : C.grindOk b = true)
    (h : a.setWidth C.P.nD = b.setWidth C.P.nD) : a = b := by
  rw [eq_setWidth_of_grindOk hP ha, h, ← eq_setWidth_of_grindOk hP hb]

theorem grindOk_setWidth (δ : C.Chal) : C.grindOk (δ.setWidth C.P.lam) = true :=
  (grindOk_iff hP _).2 fun j hj => by
    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_of_ge δ _ hj]; simp

theorem setWidth_setWidth_chal (δ : C.Chal) : (δ.setWidth C.P.lam).setWidth C.P.nD = δ := by
  have := Params.nD_lt hP
  apply bv_ext; intro j hj
  simp [hj, show j < C.P.lam by omega]

end Ctx
end Faest
