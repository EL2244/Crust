import LedgerRules.DigestSolvency
/-! Every accepted transaction is one Run over its cells' registered circuits (so the balance, quorum and tile results for Run apply), and a nullifier fixes (alg, t, kr); else there is a collision (CR) or a preimage of zero (the simulation trapdoor). -/
set_option linter.deprecated false
namespace Link
open TowerField Leaf
variable {C : CEnv} {l : List Qy}
theorem acc_ok {s} (r : CReach C s l) : ∀ a ∈ s.acc, a.2.2.cells ≠ [] ∧ a.2.2.cells.length ≤ 2048 ∧ a.2.2.Cells C a.2.1 0 a.2.2.cells ∧ ∀ y ∈ a.2.2.cellsQ C a.2.1 0 a.2.2.cells, y ∈ l := by
  induction r with
  | init => simp
  | @step s _ e _ c _ ih =>
    have u := fun a m => (fun ⟨p, q, r, t⟩ => And.intro p (And.intro q (And.intro r fun y h => List.mem_append_left (evQ C s e) (t y h)))) (ih a m)
    cases e with
    | tx t => exact List.forall_mem_append.2 ⟨u, List.forall_mem_singleton.2 ⟨c.1, c.2.2.2.2.1.1, c.2.2.2.2.2, fun y h => List.mem_append_right _ (List.mem_append_left _ h)⟩⟩
    | _ => exact u
section
variable (J : Inj C.G l)
include J
theorem cells_rel (ok : C.ok) {t : CTx} {k} : ∀ cs i, t.Cells C k i cs → (∀ y ∈ t.cellsQ C k i cs, y ∈ l) → ∀ j c, cs[j]? = some c →
    Cell.PerCellCircuits.Rel2 (C.par c.alg.1 c.id) (C.par c.alg.2 c.id) (C.Vf c.alg.1 c.id) (C.Vf c.alg.2 c.id) (t.stmt C k (i + j) c) c.u ∧ (∀ y ∈ cellQ (C.par c.alg.1 c.id) (C.par c.alg.2 c.id) (t.stmt C k (i + j) c) c.u, y ∈ l) ∧ ∀ c', cs[j + 1]? = some c' → c.lkOut = c'.lkIn
  | [], _, _, _, _, _, h => by simp at h
  | c0 :: cs, i, ⟨⟨_, a2, a3⟩, b, c'⟩, q, j, c, h => by
    simp only [CTx.cellsQ, List.forall_mem_append, List.forall_mem_cons] at q
    cases j with
    | zero => cases h; exact ⟨acc_rel' J ok a2 a3 q.1.1.1 q.1.1.2.1 q.1.1.2.2.1, q.1.2, fun x m => b x (by rw [List.head?_eq_getElem?]; exact m)⟩
    | succ j => have := cells_rel ok cs (i + 1) c' q.2 j c h; rwa [show i + 1 + j = i + (j + 1) by omega] at this
theorem nf_pol {o o' : Op} (h : Opens C l o.1 o.2) (h' : Opens C l o'.1 o'.2) (e : nfO C o = nfO C o') : n64 o.1.1 = n64 o'.1.1 ∧ o.2.t = o'.2.t ∧ o.2.kr = o'.2.kr := by
  have e := (nullifier_names_leaf J h h').2 e
  simp only [Opens, openQ, List.forall_mem_append, List.forall_mem_cons] at h h'
  have b := com2 J h.2 h'.2 (Cell.l_inj (inj2 J h.1.1.1.2.1 h'.1.1.1.2.1 e)).1
  simp only [Cell.Act.cmIn, List.cons_append, List.nil_append, List.cons.injEq, List.append_assoc, true_and] at b
  have c := Cell.l_inj (com2 J h.1.2 h'.1.2 (Cell.l_inj1 (Cell.l_inj (Cell.l_inj b.2).2).2))
  have d := inj2 J h.1.1.1.1 h'.1.1.1.1 (Cell.l_inj1 (Cell.l_inj (com2 J h.1.1.2 h'.1.1.2 c.1)).2)
  simp only [Cell.Act.polIn, List.cons_append, List.nil_append, List.cons.injEq] at d
  exact ⟨d.1, d.2.1, Cell.l_inj1 d.2.2⟩
end
def TxRun (C : CEnv) (k : Dg × Nat) (t : CTx) (f : Nat → CC) : Prop := Cell.PerCellCircuits.Run (Cell.two (fun i => C.par (f i).alg.1 (f i).id) fun i => C.par (f i).alg.2 (f i).id)
  (Cell.two (fun i => C.Vf (f i).alg.1 (f i).id) fun i => C.Vf (f i).alg.2 (f i).id) (2 * t.cells.length) (t.stmt C k 0 (f 0))
  (Cell.two (fun i => (f i).nf0) fun i => (f i).nf1) (Cell.two (fun i => (f i).cm0) fun i => (f i).cm1) (Cell.actOf fun i => (f i).u) (Cell.stOf fun i => (f i).u)
theorem auth_cr (ok : C.ok) {s} (r : CReach C s l) (x : List Qy) (wx : ∀ q ∈ x, q.2.length ≤ 40) :
    CR C.G (l ++ x) ∨ (∃ u, tdQ u ∈ l ++ x ∧ ev C.G (tdQ u) = Z) ∨
    ((∀ a ∈ s.acc, ∀ f, (∀ j < a.2.2.cells.length, a.2.2.cells[j]? = some (f j)) → TxRun C a.2.1 a.2.2 f) ∧
     ∀ o o' : Op, Opens C (l ++ x) o.1 o.2 → Opens C (l ++ x) o'.1 o'.2 → nfO C o = nfO C o' → n64 o.1.1 = n64 o'.1.1 ∧ o.2.t = o'.2.t ∧ o.2.kr = o'.2.kr) := by
  refine or_iff_not_imp_left.2 fun a => or_iff_not_imp_left.2 fun b => ?_
  have w := List.forall_mem_append.2 ⟨short_reach r, wx⟩
  have J : Inj C.G (l ++ x) := ⟨fun m m' e => Decidable.byContradiction fun ne => a ⟨_, _, _, m, m', w _ m, w _ m', ne, e⟩, fun m e => b ⟨_, m, e⟩⟩
  refine ⟨fun ⟨_, k, t⟩ m f hf => ?_, fun _ _ => nf_pol J⟩
  obtain ⟨c1, c2, c3, c4⟩ := acc_ok r _ m
  dsimp only at c1 c2 c3 c4 hf ⊢
  have R := fun j h => cells_rel J ok _ 0 c3 (fun y h => List.mem_append_left x (c4 y h)) j (f j) (hf j h)
  simp only [Nat.zero_add] at R
  have ei : ∀ j c, j ≤ 2048 → (t.stmt C k j c).i.toNat = j := fun j c h => nn (by omega)
  have em : ∀ j c, (t.stmt C k j c).m.toNat = t.cells.length := fun _ _ => nn (by omega)
  refine (Cell.PerCellCircuits.cells_run (P := fun j => C.par (f j).alg.1 (f j).id) (Vf := fun j => C.Vf (f j).alg.1 (f j).id) C.G (fun _ => by funext a b; simp only [Cell.link, Com_par, H_par]) t.cells.length (List.length_pos_iff.2 c1) (fun j => t.stmt C k j (f j)) (fun j => (f j).u)
    (fun j h => ⟨(R j h).1, ei _ _ (by omega), em _ _, rfl, rfl, rfl, rfl⟩) fun j h => (R j (by omega)).2.2 _ (hf _ h)).resolve_right ?_
  rintro ⟨j, h, z⟩
  have p := (R j (by omega)).2.1; have q := (R (j + 1) h).2.1
  simp only [cellQ, List.forall_mem_append] at p q
  have p := p.2; have q := q.1.2
  rw [ei _ _ (by omega), em, if_neg (by omega)] at p
  rw [if_neg fun e => by have := (ei (j + 1) _ (by omega)).symm.trans (congrArg BitVec.toNat e); simp at this] at q
  rw [comQ_par] at p q; simp only [comQ, List.forall_mem_cons] at p q
  exact z.elim (fun z => z.1 (J.inj p.1 q.1 z.2)) fun z => z.1 (J.inj p.2.1 q.2.1 z.2)
end Link
#print axioms Link.auth_cr
