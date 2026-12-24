import LedgerRules.WholeCircuitCheck
import LedgerRules.StampDerivationSound
import LedgerRules.RelationSound
import LedgerRules.LoadedFileRows
/-! The recursive back end, rows to step: an assignment that meets the circuit's matrices (block rows as premise bk) gives a node of the recursive design on the words at the ports. -/
namespace CompiledCircuits
open TowerField RowChecker Leaf LedgerRules.ChainCircuits LedgerRules.RecursiveRows
variable {ν W : Type} [DecidableEq W] {R : Rel ν} {o : LedgerRules.Ops W} {cv : Nat → Dg} {dec : Dg → W} {enc : W → Dg} {Lg : Calls} {c : Cf}
  (hL : ∀ t lf k p q lo hi, Lg t lf k p q lo hi → c t lf k p q = (lo, hi)) (h : RealOn o c cv dec enc) {b : ByteArray} {cap : Nat} {pc : List Nat} {p : Prog} {L : Lay}
  {w : Nat → TowerField.K} (one : w 168 = 1#64) (bk : ∀ i < cap, BK Lg (blk w i)) (sat : (glueC b).Sat w)
include sat in
theorem tableC_holds : ∀ r ∈ tableC b, r.Holds w := by
  simp only [tableC, List.mem_toArray, List.forall_mem_cons, List.forall_mem_flatMap, parts_iff, rowsG_iff]; exact ⟨rfl, sat⟩
theorem moved_nat {R : Rel Ck} (hN : R.Natural) (j s) : (R.moved j s).Natural := fun f v => let ⟨a, b, c⟩ := hN f v
  ⟨by simp only [Rel.moved, a, b, List.map_append, List.map_cons, List.map_nil, Chk.map, f.tt]; rfl, rfl, congrArg₂ List.cons (by cases s; exacts [rfl, by simp only [ite_true, f.H, List.map_cons, List.map_nil, f.z]; rfl]) c⟩
include hL h one bk sat
theorem relC_sound (hN : R.Natural) (k : R.checkC cv b cap pc p L = true) : R.Holds o (wit L dec w) (dec (d4 w 169)) ((grp (pc.map w)).map dec) := by
  simp only [Rel.checkC, Bool.and_eq_true, beq_iff_eq] at k
  have s := k.1 ▸ check_sat hL (extH o dec enc) one bk k.2 (tableC_holds sat)
  exact wit_eq L w c _ ▸ (stm_iff (ρ := L.env w c _) hN h rfl (by simpa using (congrArg List.length s.2.2).symm)).1 s
theorem mg_rows {P} (k : (mgR P).checkC cv b cap pc p L = true) : let x := mgW P (wit L dec w)
    ∃ rs, (grp (pc.map w)).map dec = (Step.n mg rs x).root o :: rs ∧ x.ok o P mg rs := mg_ok (relC_sound hL h one bk sat (mg_nat P) k)
theorem mv_rows {P n} (k : (mvR P (n + 1)).checkC cv b cap pc p L = true) : let x := mvW P (wit L dec w) (n + 1)
    ∃ rs, (grp (pc.map w)).map dec = (Step.n (mv (n + 1) true) rs x).root o :: rs ∧ x.ok o P (mv (n + 1) true) rs := mv_ok (relC_sound hL h one bk sat (mv_nat P _) k)
/-- a leaf: the relation holds on item y, the first port is the root, and the verifiers Gs pass on the other ports -/
theorem leaf_rows {R : Rel Ck} (hN : R.Natural) {Gs j s gs} (k : R.checkCL cv Gs b cap j s p L gs = true) : ∃ y q, R.Holds o (wit L dec w) y q ∧
    (grp ((p.port.map (·.2)).map w)).map dec = (if s then o.H DomainTagNumber.it [y, zero o] else y) :: q ∧ Mets c Gs (q.flatMap fun y => (enc y).l) (gs.map fun g i => ev w (g.2.var i)) := by
  have k := Bool.and_eq_true_iff.1 k
  have r := relC_sound hL h one bk sat (moved_nat hN j s) k.1
  have e := List.forall_mem_append.1 r.1
  exact ⟨_, _, ⟨e.1, (eq_of_beq (a := (wit L dec w).w (j + 1)) (e.2 _ (.head _))).symm, rfl⟩, r.2.2.symm, by
    have s := (check_sat hL (extH o dec enc) one bk (Bool.and_eq_true_iff.1 k.1).2 (tableC_holds sat)).2.2
    have t := parts_sound hL one bk (tableC_holds sat) _ _ _ k.2; have u := r.2.2
    rw [List.map_drop, ← s] at t; rw [← s] at u; simp only [Rel.stm, grp_flat] at t u
    rw [show R.port _ _ = _ from (List.cons.inj u).2]; simp only [List.flatMap_map, h.ed, List.map_flatMap] at t ⊢; exact t⟩
#print axioms mg_rows
#print axioms mv_rows
#print axioms leaf_rows
end CompiledCircuits
