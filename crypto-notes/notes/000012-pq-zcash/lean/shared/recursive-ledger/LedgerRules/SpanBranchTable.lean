import LedgerRules.SpanUpgradeEnd
import LedgerRules.SpanLaneNet
/-! One test on a branch table with its images; the node takes the last row whose first height is reached, and the lane takes that row's branch. -/
set_option maxRecDepth 20000
namespace CompiledCircuits.Cfg
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Safe.Fam List TowerProofs.SliceQuantum TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes LedgerRules.ChainCircuits.TransparentLane
variable {σ τ ρ : Type}
variable (σ τ ρ) in
/-- first height, row, advice -/
abbrev Ln3 := ℕ × Rw τ ρ × ListProofImage.Ad σ × (ℕ → AdF)
variable (b : Ln3 σ τ ρ) (l : List (Ln3 σ τ ρ))
def idx (t : ℕ) : ℕ := l.countP (·.1 ≤ t)
def rw (r : ℕ) : Rw τ ρ := ((b :: l).getD r b).2.1
def cfg (t : ℕ) : Cfg := (rw b l (idx l t)).c
/-- all but the tests: rows follow one another (BranchTable), can start, name a tree signer each (its number never falls), and have their own pins -/
def tabOk : Bool := (b.1 = 0 && ((b :: l).map fun x => (x.1, x.2.1.c)).Pairwise (follows · ·) && (((b :: l).map (·.2.1.pin)).Nodup ∧ ((b :: l).map (·.2.1.c.sc)).Pairwise (· ≤ ·))) &&
  (b :: l).all fun x => b.2.1.c.next x.2.1.c && x.2.1.c.sc ∈ [2, 3] && LedgerRules.ChainCircuits.start x.2.1.c.P x.2.1.c.Hs && x.2.1.c.P.cells x.2.1.c.maxN ≤ x.2.1.cap
def spanOk : Bool := tabOk b l && ((b :: l).map fun x => Task.spawn (prio := .dedicated) fun _ => x.2.1.ok fun _ => x.2.2).all (·.get)
theorem row_mem (r) : (b :: l).getD r b ∈ b :: l := by rw [getD_eq_getElem?_getD]; cases e : (b :: l)[r]?; exacts [.head _, mem_of_getElem? e]
variable {b l}
theorem cfg0 (o : tabOk b l = true) : cfg b l 0 = b.2.1.c := by
  simp only [tabOk, Bool.and_eq_true, decide_eq_true_eq, map_cons, pairwise_cons, forall_mem_map, follows] at o
  rw [cfg, idx, countP_eq_zero.2 fun x m => by have := (o.1.1.2.1 x m).1.1.1.1.1.2; simp only [decide_eq_true_eq]; omega]; rfl
theorem tab_el (o : tabOk b l = true) (t) : (cfg b l 0).next (cfg b l t) = true := by
  have := all_eq_true.1 (Bool.and_eq_true_iff.1 o).2 _ (row_mem b l (idx l t)); simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  rw [cfg0 o]; exact this.1.1.1
variable (b l) in
/-- The lane: sections of height y (the block on a chain of length y - 1) carry the branch of that block's row -/
def laneC (ln v0 sub : ℕ) (must : List (_root_.Lane.Out ℕ)) : TransparentLane.Cf W4 LedgerRules.Bytes := cfBr (primL ln v0) sub must fun y => (cfg b l (y - 1)).branch
attribute [local irreducible] Nest SafeS RareSteps imageGraded DownM ckM tabOk in
/-- adv = any advice function that gives each row's image the advice that was tested (one exists). For an arbitrary lane, Fresh is a hypothesis. For the built lane (laneNet) it is proved, unless the listed calls show a SHA-256 collision or a preimage of zero. -/
theorem span_all (o : spanOk b l = true) : ∃ k : tabOk b l = true, let Tie := fun adv : ByteArray → ListProofImage.Ad σ × (ℕ → AdF) => ∀ x ∈ b :: l, adv x.2.1.m = x.2.2; (∃ adv, Tie adv) ∧ ∀ adv, Tie adv →
    let h := (tab_el k); let cs := cfg b l; let R := rw b l; let I := I0 h; let P := (cs 0).P
    (∀ x Q, TowerProofs.GSeal.ideal.Rare (¬ DownM τ ρ adv x ·) ∅ Q (Q * (1 / 2 ^ (128 + x)) + Q ^ 2 / 2 ^ 257)) ∧ ∃ (n : ∀ r, (R r).c.ts = 1) (i : ℕ → (famA τ ρ adv).ι),
    (∀ r, TowerProofs.GSeal.ImagePinning.fdOf TowerProofs.GSeal.ImagePinning.gB (R r).m = (R r).pin ∧ (i r).1 = (R r).m ∧ (R r).c.RareSteps (n r) (i r) (R r).d) ∧
    ∀ ptr pa bl L, let Ck := fun t => ckM ptr pa bl (R (idx l t)).cap (R (idx l t)).m
      let End := fun Fr ch (A : List (ℕ × Ask)) => Nest ptr pa bl n i (fun r => (A.filter (idx l ·.1 = r)).map (·.2)) (fun Y => SafeS h Fr ch (Y ∘ idx l)) (range (l.length + 1)) fun _ => []
      (∀ Lb ls ch s A, AccS I P (H0 cs) (schC cs) L Lb Ck ls ch s A → End (Fresh ch) ch A) ∧
      ∀ ln v0 sub must, let q := laneC b l ln v0 sub must
        ∀ ls ch s A, AccS I P (H0 cs) (schC cs) L (laneNet (primL ln v0) I.o q) Ck ls ch s A → ∀ Sh Bx, Sm Bx → let lz := ls.map fun x => (cutG x).1; let BL := laneB I.o q Sh Bx (lblks I.o P lz ch)
          OrBreak shaW (shaIn ln) (shaH ln) (zero I.o) (BL.map toW) ([] : List Unit) (fun _ => []) (LaneSafe I.o P q (q.lim BL) Sh lz ch s.2.1 ∧ End True ch A) := by
  obtain ⟨k, a⟩ := Bool.and_eq_true_iff.1 o
  have nd : ((b :: l).map (·.2.1.pin)).Nodup := by unfold tabOk at k; exact (of_decide_eq_true (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 k).1).2).1
  replace a := forall_mem_map.1 (all_eq_true.1 a)
  refine ⟨k, ?_, fun adv e => ?_⟩
  · have : Nonempty {x // x ∈ b :: l} := ⟨⟨b, .head _⟩⟩
    exact (span_adv (R := fun x : {x // x ∈ b :: l} => x.1.2.1) (·.1.2.2) (fun x => a _ x.2) fun r s e => congrArg (·.2.2) (inj_on_of_nodup_map nd r.2 s.2 e)).imp fun _ e x m => e ⟨x, m⟩
  obtain ⟨x, n, i, y, z⟩ := span_end (adv := adv) (R := rw b l) (fun r => by unfold Rw.ok rw; rw [e _ (row_mem b l r)]; exact a _ (row_mem b l r)) (idx l) (tab_el k)
  have m : ∀ t, idx l t ∈ range (l.length + 1) := fun _ => mem_range.2 (Nat.lt_succ_of_le countP_le_length)
  exact ⟨x, n, i, y, fun _ _ _ _ => ⟨fun _ _ _ _ _ u => (z _ _ _ _ _ _ _ _ _ u).2 _ id _ fun _ _ => m _, fun _ _ _ _ _ _ _ _ u Sh Bx s => have z := z _ _ _ _ _ _ _ _ _ u
    (span_lane (tab_el k) br_ok (net_run _ _ _ z.1) Sh Bx s).imp fun v => ⟨v.2, z.2 _ (fun _ => v.1) _ fun _ _ => m _⟩⟩⟩
#print axioms span_all
end CompiledCircuits.Cfg
