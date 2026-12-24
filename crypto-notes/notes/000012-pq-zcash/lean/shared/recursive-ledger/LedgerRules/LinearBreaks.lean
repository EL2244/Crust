import LedgerRules.SafeSize
import LedgerRules.ClosedInstance
/-! The breaks of the end statements lie in lists of linear length. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List Fam
section
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} (F : Fam o P Hs) (ch : List (Blk W × List (Mt W)))
def Bad.In (D : List (Call W)) : Bad W → Prop | .coll a b => a ∈ D ∧ b ∈ D | .pre a => a ∈ D
theorem OrBreak.short {U β G enc H z B B' us f Q} (h : OrBreak (W := W) (U := U) (β := β) G enc H z B us f Q) (s : B ⊆ B') :
    Q ∨ ∃ J ⊆ us, J.length ≤ 2 ∧ ∃ b : Bad W, b.In (B' ++ J.flatMap f) ∧ b.Enc G enc z := h.imp_right fun ⟨J, a, l, b, e, v⟩ =>
  have t : B ++ J.flatMap f ⊆ B' ++ J.flatMap f := fun _ m => mem_append.2 ((mem_append.1 m).imp_left (s ·))
  ⟨J, a, l, b, by have := find_mem e; cases b; exact ⟨t this.1, t this.2⟩; exact t this, v⟩
def lin1 : List (Call W) := ancsL o P (archS o P Hs F.sch (ch.map (mb o))).ancs ++ treesC o P (leavesM (ch.map (mb o))) ++
  (bodies (ch.map (·.1))).flatMap (hdC o ·.toHd) ++ (mints ch).flatMap fun m => [cmC o m.2.1 (mintPsi o m.1) m.2.2, (DomainTagNumber.mt, [o.num m.1])]
theorem clear1_lin : clear1 F ch ⊆ lin1 F ch := fun _ m => by
  simp only [clear1, clear, lin1, mem_append, mem_eraseDups, flatMap_eq_nil_iff.2 fun _ _ => rfl, not_mem_nil, or_false] at m ⊢
  exact m.imp_left (.imp_left (.imp_left (ancs_sub _ ·)))
variable {F ch} in
theorem lin1_len {s} (h : ChainS o P Hs F.sch (ch.map (mb o)) s) (sh : ∀ b ∈ bodies (ch.map (·.1)), b.short = true) :
    (lin1 F ch).length ≤ (ch.length + 1) * (P.lgE + 3 + P.dI + P.dH) + (leavesM (ch.map (mb o))).flatten.length +
      ((bodies (ch.map (·.1))).map fun b => b.As.length + b.memo.length).sum + (bodies (ch.map (·.1))).length * 40 + (mints ch).length * 2 := by
  have a := ancsL_len (o := o) (P := P) (archS o P Hs F.sch (ch.map (mb o))).ancs
  have b := treesC_len (o := o) (P := P) (leavesM (ch.map (mb o)))
  have c := len_flat (g := fun b : Body W => b.As.length + b.memo.length) fun b m => hdC_len (o := o) b.toHd (sh b m)
  have d := len_flat0 (l := mints ch) (k := 2) (f := fun m => [cmC o m.2.1 (mintPsi o m.1) m.2.2, (DomainTagNumber.mt, [o.num m.1])]) fun _ _ => Nat.le_refl _
  rw [(h.spec F.sch_ok P Hs).anc.len] at a
  simp only [lin1, length_append, length_flatten, viewsM, length_map, length_reverse, show (leavesM (ch.map (mb o))).length = ch.length by simp [leavesM],
    Nat.mul_add, Nat.add_mul] at a b ⊢
  omega
theorem treeCQuad_len (ks : List W) : (treeCQuad o ks).length ≤ ks.length + 1 := by
  have a := len_flat (l := range (depQuad ks + 1)) (g := fun l => ks.length / 3 / 4 ^ l) (k := 1) (f := fun l =>
      ((range (ks.length / 3 + 1)).filter fun p => p * 4 ^ l ≤ ks.length / 3).map fun p => (tagQuad l, blkQuad o ks l p)) fun l _ => by
    simpa using (subperm_of_subset (nodup_range.filter _) (l₂ := range (ks.length / 3 / 4 ^ l + 1)) fun p m =>
      mem_range.2 (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).2 (of_decide_eq_true (mem_filter.1 m).2)))).length_le
  have b : ∀ n k, ((range k).map fun l => n / 4 ^ l).sum + 2 * (n / 4 ^ k) ≤ 2 * n := fun n k => by
    induction k with
    | zero => simp
    | succ k ih => rw [range_succ, map_append, sum_append, Nat.pow_succ, ← Nat.div_div_eq_div_mul]; simp; omega
  have b := b (ks.length / 3) (depQuad ks + 1)
  have c := Nat.log2_le_self (ks.length / 3)
  simp only [treeCQuad, length_range, depQuad] at a b ⊢; omega
theorem filesCQuad_len (two files n) : (filesCQuad o two files n).length ≤ ((range n).map fun w => (files w).length).sum + n * 2 := by
  refine Nat.le_trans (len_flat (g := fun w => (files w).length) (k := 2) fun w _ => ?_) (by simp)
  exact Nat.succ_le_succ ((sortW_perm o (files w)).length_eq ▸ treeCQuad_len (o := o) _)
theorem rowsC_len (d) (rs : Rows W) : (rowsC o d rs).length ≤ rs.length * (d + 2) := len_flat0 fun _ _ => by simp [rowCQuad]
end
theorem clear2_lin {net chid pk Kp P a v} (k : DialOk P v) (ch) : let vs := viewsM (opsQuadK net chid pk Kp) P (ch.map (mb (opsQuadK net chid pk Kp)))
    clear2 (famQ net chid pk Kp a k) ch ⊆ filesCQuad (opsQuadK net chid pk Kp) false (setOf P false vs) (P.x vs.length) :=
  fun _ m => let ⟨_, _, q⟩ := mem_flatMap.1 (mem_eraseDups.1 m); q
end LedgerRules.Safe
#print axioms LedgerRules.Safe.lin1_len
#print axioms LedgerRules.Safe.filesCQuad_len
