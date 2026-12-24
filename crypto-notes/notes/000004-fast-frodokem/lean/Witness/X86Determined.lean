import Proof.Frodo.Contracts
import Spec.X86Statements
import Witness.Determined

/-!
# The memory that the x86-64 postconditions fix

Each postcondition holds of some memory, by
`Witness/X86Runs.lean`. Of the regions that a call may write, these are left free: the stack
frames, the scratch of the products with AES, the bytes after the blocks of each row of
`shake_rows`, and the first state of `sponge2` when nothing is absorbed.
-/

namespace FrodoAsm.Witness.X86Determined

open FrodoAsm.X86 Spec.X86 Keccak Frodo Isa.Core Determined

variable {mc : List (BitVec 8)} {Left : (Loc → BitVec 64) → Prop}
  {pc sp ra out s rows x table seed rc st input rk xout scratch : BitVec 64}
  {S A B X T D P K : List (BitVec 8)} {W : List (BitVec 64)} {m m' : Memory}
  {len n stride count first L k blocks rin rout rate : Nat}

theorem sample_fixes (h : sample_correct mc) : ∀ c sep,
    fixes (post_of (h x table len X T pc sp ra c sep)) [(x, len)] := fun c _ _ _ _ hp =>
  (same_iff (len / 2) (by omega) (fun _ _ hx hy hl i hi =>
    have hi : i < X.length / 2 := by have := hx.1; omega
    (hx.2 i hi).trans (hy.2 i hi).symm) hp).trans List.forall_mem_singleton.symm

theorem rows_as_fixes (h : rows_as_correct mc Left) : ∀ c sep,
    fixes (post_of (h out s rows n stride count S A pc sp ra c sep)) [(out, 16 * count)] :=
  fun _ _ _ _ _ hp =>
    ((and_iff_right hp.1).trans (is_as_same hp.2)).trans List.forall_mem_singleton.symm

theorem rows_sa_fixes (h : rows_sa_correct mc count Left) : ∀ c sep,
    fixes (post_of (h out s rows first n stride S A B pc sp ra c sep)) [(out, 16 * n)] :=
  fun c _ _ _ _ hp =>
    ((and_iff_right hp.1).trans (same_iff (8 * n) (by omega) (fun _ _ hx hy _ i hi => by
      obtain ⟨k, j, hk, hj, rfl⟩ := place_onto (tiled := false) c.1 i hi
      exact (hx k j hk hj).trans (hy k j hk hj).symm) hp.2)).trans List.forall_mem_singleton.symm

theorem shake_rows_fixes (h : shake_rows_correct mc L k Left) : ∀ c sep,
    fixes (post_of (h out seed rc first blocks stride D pc sp ra c sep))
      ((List.range L).map fun r => (out + .ofNat 64 (r * stride), 168 * blocks)) := by
  intro c _ z m m' hp
  refine (and_iff_right hp.1).trans ?_
  simp only [List.forall_mem_map, List.mem_range]
  refine forall_congr' fun r => imp_congr_right fun hr => ?_
  have hin : r * stride + 168 * blocks ≤ L * stride := by
    have := Nat.mul_le_mul_right stride (Nat.succ_le_of_lt hr)
    rw [Nat.succ_mul] at this
    omega
  have := hp.2 r hr
  rw [bytes_eq_load, subrange_load_list _ _ hin] at this ⊢
  exact eq_iff this

theorem sponge2_fixes (h : sponge2_correct mc) : ∀ c sep,
    fixes (post_of (h st table input out blocks rin rout W P pc sp ra c sep))
      ((if rin = 0 then [] else [(st, 200)]) ++ [(out, blocks * rout), (st + 200#64, 200)]) := by
  intro _ _ z m m' ⟨hz, h0, h1, h2⟩
  refine (and_iff_right hz).trans ?_
  rw [group_memory_words _ _ (by decide)] at h0 h2
  rw [group_memory_words _ _ (by decide), group_memory_words _ _ (by decide),
    List.forall_mem_append, List.forall_mem_cons, List.forall_mem_singleton]
  refine and_congr ?_ (and_congr ?_ ((eq_iff h2).trans same_words))
  · split
    · simp [*]
    · rename_i hr
      rw [List.forall_mem_singleton, imp_iff_right hr, eq_iff (h0 hr), BitVec.add_zero]
      exact same_words
  · by_cases hr : rout = 0
    · subst hr
      exact ⟨fun _ => rfl, fun _ h => absurd rfl h⟩
    · exact (imp_iff_right hr).trans (eq_iff (h1 hr))

theorem aes_as_fixes (h : aes_correct mc aes_as_product Left) : ∀ c sep,
    fixes (post_of (h out s rk xout scratch n blocks rate S K T pc sp ra c sep))
      [(out, 16 * n), (xout, blocks * rate)] := by
  intro _ _ z m m' ⟨hz, h0, h1⟩
  rw [List.forall_mem_cons, List.forall_mem_singleton]
  exact (and_iff_right hz).trans (and_congr (is_as_same h0) (eq_iff h1))

theorem aes_sa_fixes (h : aes_correct mc aes_sa_product Left) : ∀ c sep,
    fixes (post_of (h out s rk xout scratch n blocks rate S K T pc sp ra c sep))
      [(out, 16 * n), (xout, blocks * rate)] := by
  intro c _ z m m' ⟨hz, h0, h1⟩
  rw [List.forall_mem_cons, List.forall_mem_singleton]
  refine (and_iff_right hz).trans (and_congr (same_iff (8 * n) (by omega) ?_ h0) (eq_iff h1))
  intro _ _ hx hy _ i hi
  obtain ⟨k, j, hk, hj, rfl⟩ := place_onto (tiled := false) c.1 i hi
  exact (hx k j hk hj).trans (hy k j hk hj).symm

theorem keccak_fixes (h : keccak_correct mc) : ∀ sep,
    fixes (post_of (h st rc W pc sp ra sep)) [(st, 200)] := fun _ _ _ _ hp =>
  ((eq_iff hp).trans same_words).trans List.forall_mem_singleton.symm

attribute [local irreducible] memory_words in
theorem keccak_pair_fixes (h : keccak_pair_correct mc) : ∀ sep,
    fixes (post_of (h st rc table W pc sp ra sep)) [(st, 400)] := by
  intro _ z m m' hp
  rw [List.forall_mem_singleton, ← same_words (k := 50)]
  refine ⟨fun hq => ?_, fun e => show permuted _ _ from e ▸ hp⟩
  have hW : W.length / 25 = 2 := by rw [← hp.1, memory_words_length]
  have part (u : Nat) (hu : u < 2) := (hq.2 u (hW ▸ hu)).trans (hp.2 u (hW ▸ hu)).symm
  refine ext_nth (by simp only [memory_words_length]) fun i hi => ?_
  rw [memory_words_length] at hi
  have := congrArg (nth (i % 25)) (part (i / 25) (by omega))
  rwa [group, group, nth_subrange _ (by omega), nth_subrange _ (by omega), Nat.div_add_mod] at this

theorem keccak_vector_fixes (h : keccak_vector_correct mc) : ∀ sep,
    fixes (post_of (h st rc W pc sp ra sep)) [(st, 200)] := fun _ _ _ _ hp =>
  (((and_iff_right hp.1).trans (eq_iff hp.2)).trans same_words).trans List.forall_mem_singleton.symm

end FrodoAsm.Witness.X86Determined
