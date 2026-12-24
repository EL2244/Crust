import Faest.Proof.SufDefs
import Faest.Proof.TreeLeaves
/-! The walk down a revealed subtree. -/
namespace Faest
open Prog hiding pure bind
namespace Ctx
variable {C : Ctx}

theorem suf_getLsbD_joinBlocks (m : Nat) (blk : Nat → BitVec 128) {i : Nat} (hi : i < m) :
    (joinBlocks m blk).getLsbD i = (blk (i / 128)).getLsbD (i % 128) := by
  rw [joinBlocks, BitVec.getLsbD_ofNat, testBit_xorNat,
    parity_single (k := i / 128) (by omega) fun j _ hj => ?_]
  · simp only [hi, decide_true, Bool.true_and, Nat.testBit_shiftLeft]
    rw [show i - 128 * (i / 128) = i % 128 by omega, BitVec.testBit_toNat]
    simp; omega
  · rw [Nat.testBit_shiftLeft]
    by_cases h : i ≥ 128 * j
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (blk j).isLt
        (Nat.pow_le_pow_right (by omega) (by omega)))]; simp
    · simp [h]

theorem suf_prg_prefix {m m' : Nat} (h : m ≤ m') {r r' : C.Key} {iv t}
    (e : ∀ i, i < m → (C.prg r iv t m').getLsbD i = (C.prg r' iv t m').getLsbD i) :
    C.prg r iv t m = C.prg r' iv t m := bv_ext fun i hi => by
  have := e i hi
  unfold prg at this ⊢
  rw [suf_getLsbD_joinBlocks _ _ (by omega), suf_getLsbD_joinBlocks _ _ (by omega)] at this
  rw [suf_getLsbD_joinBlocks _ _ hi, suf_getLsbD_joinBlocks _ _ hi, this]

theorem suf_pos_surj (hP : ParamsOK C.P) {β : Nat} (h1 : C.P.L - 1 ≤ β) (h2 : β < 2 * C.P.L - 1) :
    ∃ i j, i < C.P.tau ∧ j < C.P.N i ∧ β = C.P.pos i j := by
  have hL := Params.L_eq hP
  have hτ := Params.tau_pos hP
  have h2k := Params.two_pow_k hP
  have hLge := Params.L_ge hP
  have hτ1 := Params.tau1_lt hP
  generalize hH : 2 ^ (C.P.k - 1) = H at *
  obtain ⟨t, rfl⟩ : ∃ t, β = C.P.L - 1 + t := ⟨β - (C.P.L - 1), by omega⟩
  by_cases ht : t < C.P.tau * H
  · have hj : t / C.P.tau < H := (Nat.div_lt_iff_lt_mul hτ).2 (by rw [Nat.mul_comm]; exact ht)
    refine ⟨t % C.P.tau, t / C.P.tau, Nat.mod_lt _ hτ, ?_, ?_⟩
    · unfold Params.N Params.d; split
      · omega
      · omega
    · unfold Params.pos; rw [hH, ite_eq_left hj]; have := Nat.div_add_mod t C.P.tau; omega
  · obtain ⟨s, rfl⟩ : ∃ s, t = C.P.tau * H + s := ⟨t - C.P.tau * H, by omega⟩
    have hs : s < C.P.tau1 * H := by omega
    have h1 : 0 < C.P.tau1 := Nat.pos_of_ne_zero fun e => by rw [e] at hs; omega
    have hj : s / C.P.tau1 < H := (Nat.div_lt_iff_lt_mul h1).2 (by rw [Nat.mul_comm]; exact hs)
    have hi := Nat.mod_lt s h1
    refine ⟨s % C.P.tau1, H + s / C.P.tau1, by omega, ?_, ?_⟩
    · unfold Params.N Params.d; rw [ite_eq_left hi]; omega
    · unfold Params.pos
      rw [hH, ite_eq_right (Nat.not_lt.2 (Nat.le_add_right _ _)), Nat.add_mod_left, Nat.mod_eq_of_lt hj]
      have := Nat.div_add_mod s C.P.tau1; omega

/-- Equal leaf commitments with equal seeds have equal PRG prefixes. -/
theorem suf_leaf_prg {uh iv i} {r r' : C.Key}
    (h2 : (C.leafCommit uh iv i r).2 = (C.leafCommit uh iv i r').2)
    (h1 : C.P.em = false → (C.leafCommit uh iv i r).1 = (C.leafCommit uh iv i r').1) :
    C.prg r iv (i + C.P.L - 1) (2 * C.P.lam) = C.prg r' iv (i + C.P.L - 1) (2 * C.P.lam) := by
  cases hem : C.P.em with
  | true =>
    simp only [leafCommit, hem, ite_true] at h2
    have hn : C.P.ncom = 2 * C.P.lam := by simp [Params.ncom, hem]
    exact suf_prg_prefix (m' := C.P.ncom) (by omega) fun j _ => by rw [h2]
  | false =>
    have h1 := h1 hem
    simp only [leafCommit, hem, Bool.false_eq_true, ite_false] at h1 h2
    have hn : C.P.ncom = 3 * C.P.lam := by simp [Params.ncom, hem]
    refine suf_prg_prefix (m' := 4 * C.P.lam) (by omega) fun j hj => ?_
    by_cases hl : j < C.P.lam
    · have := congrArg (·.getLsbD j) h1
      simpa [BitVec.getLsbD_extractLsb', hl] using this
    · rw [h1] at h2
      have := congrArg (·.getLsbD (j - C.P.lam)) h2
      have a1 : j - C.P.lam < C.P.ncom := by omega
      have a2 : j - C.P.lam < 3 * C.P.lam := by omega
      have a3 : C.P.lam + (j - C.P.lam) = j := by omega
      simp only [leafHash, BitVec.getLsbD_setWidth, a1, decide_true, Bool.true_and] at this
      change (_ ^^^ _ : BitVec _).getLsbD _ = (_ ^^^ _ : BitVec _).getLsbD _ at this
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_extractLsb', a2, a3, decide_true, Bool.true_and] at this
      exact Bool.xor_right_inj.1 this

theorem walk (hP : ParamsOK C.P) {iv uh} {δ : C.Chal} {n n' : List C.Key}
    (ho : C.openingOk δ n = true) (ho' : C.openingOk δ n' = true) (hl : n.length = n'.length)
    (hne : n ≠ n')
    (hc : ∀ i j, i < C.P.tau → j < C.P.N i → j ≠ C.idx δ i →
      (C.leafAt uh iv (C.openedKeys iv δ n) i j).2 = (C.leafAt uh iv (C.openedKeys iv δ n') i j).2) :
    (∃ t ∈ C.tweaked, C.secondPreimage iv δ (C.openedKeys iv δ n') t
        ((C.openedKeys iv δ n).getD t.1 0) = true) ∨
    (C.P.em = false ∧ ∃ i, i < C.P.tau ∧ ∃ r r' : C.Key,
      (C.leafCommit uh iv i r').2 = (C.leafCommit uh iv i r).2 ∧
        (C.leafCommit uh iv i r').1 ≠ (C.leafCommit uh iv i r).1) := by
  apply Classical.byContradiction
  intro hno
  have hA := fun h => hno (.inl h)
  have hB := fun h => hno (.inr h)
  have key : ∀ t ∈ C.tweaked, C.hidden δ t.1 = false →
      C.prg ((C.openedKeys iv δ n).getD t.1 0) iv t.2 (2 * C.P.lam) =
        C.prg ((C.openedKeys iv δ n').getD t.1 0) iv t.2 (2 * C.P.lam) →
      (C.openedKeys iv δ n).getD t.1 0 = (C.openedKeys iv δ n').getD t.1 0 := fun t ht hh e =>
    Classical.byContradiction fun hk => hA ⟨t, ht, by simp only [secondPreimage, hh, e]; simpa using hk⟩
  have all : ∀ s β, β + s = 2 * C.P.L - 1 → 0 < s → C.hidden δ β = false →
      (C.openedKeys iv δ n).getD β 0 = (C.openedKeys iv δ n').getD β 0 := by
    intro s
    induction s using Nat.strongRecOn with
    | _ s ih =>
    intro β hs h0 hh
    by_cases hβ : β < C.P.L - 1
    · have hi := hidden_internal δ hβ
      rw [hh] at hi
      have hi := Bool.or_eq_false_iff.1 hi.symm
      have c1 := ih (s - (β + 1)) (by omega) (2 * β + 1) (by omega) (by omega) hi.1
      have c2 := ih (s - (β + 2)) (by omega) (2 * β + 2) (by omega) (by omega) hi.2
      have p1 : (2 * β + 1 - 1) / 2 = β := by omega
      have p2 : (2 * β + 2 - 1) / 2 = β := by omega
      rw [openedKeys_child iv δ n (by omega) (by omega) (by rw [p1]; exact hh),
        openedKeys_child iv δ n' (by omega) (by omega) (by rw [p1]; exact hh)] at c1
      rw [openedKeys_child iv δ n (by omega) (by omega) (by rw [p2]; exact hh),
        openedKeys_child iv δ n' (by omega) (by omega) (by rw [p2]; exact hh)] at c2
      unfold childKey at c1 c2
      rw [p1, ite_eq_left (by omega)] at c1
      rw [p2, ite_eq_right (by omega)] at c2
      refine key (β, β) (List.mem_append_left _ (List.mem_map.2 ⟨β, List.mem_range.2 hβ, rfl⟩)) hh
        (bv_ext fun j hj => ?_)
      by_cases hjl : j < C.P.lam
      · simpa [BitVec.getLsbD_extractLsb', hjl] using congrArg (·.getLsbD j) c1
      · have := congrArg (·.getLsbD (j - C.P.lam)) c2
        have a2 : j - C.P.lam < C.P.lam := by omega
        have a3 : C.P.lam + (j - C.P.lam) = j := by omega
        simpa only [BitVec.getLsbD_extractLsb', a2, a3, decide_true, Bool.true_and] using this
    · obtain ⟨i, j, hi, hj, rfl⟩ := suf_pos_surj hP (β := β) (by omega) (by omega)
      have hne : j ≠ C.idx δ i := fun e => by
        rw [(hidden_pos_iff hP δ hi hj).2 e] at hh; cases hh
      have hcc := hc i j hi hj hne
      refine key (C.P.pos i j, i + C.P.L - 1) (List.mem_append_right _ (List.mem_flatMap.2
        ⟨i, List.mem_range.2 hi, List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩⟩)) hh
        (suf_leaf_prg hcc fun hem => Classical.byContradiction fun hx => hB ⟨hem, i, hi, _, _, hcc, hx⟩)
  apply hne
  have hn : (C.revealed δ).length ≤ n.length := by
    simp only [openingOk, Bool.and_eq_true, decide_eq_true_eq] at ho; exact ho.1
  refine openingOk_ext δ ho ho' hl (List.ext_getElem (by simp [hl]) fun t h1 h2 => ?_)
  have ht : t < (C.revealed δ).length := by simp at h1; omega
  have hm := (mem_revealed δ _).1 (List.getElem_mem ht)
  have := all (2 * C.P.L - 1 - (C.revealed δ)[t]) _ (by omega) (by omega) hm.2.2.1
  rw [openedKeys_revealed iv δ n ht (by omega), openedKeys_revealed iv δ n' ht (by omega)] at this
  simpa using this

end Ctx
end Faest
