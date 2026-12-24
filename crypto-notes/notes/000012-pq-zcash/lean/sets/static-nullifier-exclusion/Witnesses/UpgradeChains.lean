import Witnesses.StampChain
import DigestLedgerStamps.PrunedUpgrades
/-! Chains of the pruned validator and of the validator on stamps across an upgrade from depth 48 to depth 57 of the note tree,
checked by the kernel on BLAKE3. -/
set_option linter.deprecated false
set_option Elab.async false
set_option maxRecDepth 100000
namespace Link.Witness
open TowerField Leaf ClearedLeafRows
theorem up_same (A b t) : Same C (Up A b t) := ⟨rfl, rfl⟩

/-! The pruned chain, with an upgrade at height 256 between its item and its last transaction. -/
def rootAt (t : Nat) : Dg := tree C (Up 256 0 t).depth (((N.take 256).map leafOf).getD · (ev C.G emptyQ)) 0
def AtU (ctx : List (Dg × Nat)) (x : Shd) : Prop := ∃ s q l B, QUReach (Up 256 0) 5 s q l B ∧ ¬ B ∧ q s0 = x ∧ s.ctx = ctx ∧
  s.filed = N.take 256 ∧ s.leaves = (N.take 256).map leafOf ∧ s.fees = 0
theorem atU_close : ∀ n ctx x, 0 < ctx.length → ctx.length + n < 1000 → AtU ctx x →
    AtU (ctx ++ (List.range' ctx.length n).map fun t => (rootAt t, 0)) (closeN n ctx.length x)
  | 0, _, _, _, _, a => by simpa [closeN] using a
  | n+1, _, _, _, h, ⟨s, q, l, B, r, nb, ex, ec, e1, e2, e3⟩ => by
    subst ex ec
    have k := QUReach.close [] 0 s.leaves 0 0 r ⟨by omega, by simp, by simp, Nat.le_refl _, by simp, by rw [e3]; simp [Up, env],
      by rw [e2, List.length_map]; exact (List.length_take_le _ _).trans (by simp only [Up, env]; split <;> decide),
      fun _ m => .inl (List.mem_append_left _ m), fun _ m => by simpa [CLed.mints, mintQ] using m⟩
    have := atU_close n (s.ctx ++ [(rootAt s.ctx.length, 0)]) _ (by simp) (by simp; omega)
      ⟨_, _, _, _, k, nb, rfl, by simp only [capply, e2]; rw [← (up_same ..).eTree, ← (up_same ..).eEv]; rfl, e1,
        by simpa [capply, CLed.mints, mintQ] using e2, rfl⟩
    rwa [List.length_append, List.append_assoc] at this
def ctxU : List (Dg × Nat) := List.replicate 11 (rootOf [], 0) ++ List.replicate 192 (R1, 0) ++ (List.range' 203 67).map fun t => (rootAt t, 0)
theorem prunedU : AtU ctxU late := by
  obtain ⟨s, q, l, B, r, e⟩ := inserted
  have t : s.ctx.length = 203 := by simp [e.2.2.1]
  have := atU_close 67 _ _ (by simp) (by simp) ⟨s, q, l, B, .of r fun t h => by rw [Up, if_pos (by omega)]; rfl, e⟩
  rw [List.length_append, List.length_replicate, List.length_replicate] at this
  exact late_eq ▸ this
def C57 : CEnv := env 57 0
def R57 : Dg := pad C (tree C 4 (subroots.getD · Z) 0) 8 49
theorem R57_eq : rootAt 256 = R57 := by
  refine (tree_pad C (d := 8) (fun i h => by rw [List.getD, List.getElem?_eq_none (by simp; omega)]; rfl) 49).trans ?_
  refine congrArg (pad C · 8 49) ((tree_split C (d := 4) 4 0).trans (tree_congr C 4 0 0 fun i h => ?_))
  rw [Nat.zero_add]; have h : i < 16 := h
  interval_cases i; exacts [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15]
def last57 : Spec := { sp 128 256 R57 with d := 57 }
fast_copies last57
theorem facts57 : last57.a0.nf (par 57) = key 256 ∧ (dummy 57 last57.r1).nf (par 57) = key 257 ∧
    Cell.H C57.G "st" last57.x.l ≠ Cell.H C57.G "st" (clM 5 (Cell.H C57.G "st" last57.x.l) (key 256) (rs 16) (key 257) Z) ∧
    ev C57.G (tdQ last57.u) ≠ Z ∧ R57 ≠ R1' := by fast_hash; decide +kernel
theorem paths57 : X C57.G 5 17 (rs 16) (key 256) u0 ∧ X C57.G 5 80 (rs 16) (key 257) u1 ∧ ¬ CollL C57.G 5 (key 256) (N.take 16) u0 ∧
    ¬ CollL C57.G 5 (key 257) (N.take 16) u1 := by unfold X PathOk CollL Clash; fast_hash; decide +kernel
/-- 256 nullifiers are filed at height 11 under depth 48, and 16 of them leave the window. Two more are filed at height 270 under depth 57,
against the root that the item made before the upgrade. The note tree has the same leaves and different roots at heights 255 and 256. -/
theorem pruned_upgrade_chain : ∃ s q l B, QUReach (Up 256 0) 5 s q l B ∧ ¬ B ∧ s.filed.length = 258 ∧ (q s0).base = 16 ∧
    (q s0).win.map (·.2) = List.replicate 240 11 ++ [270, 270] ∧ s.c 255 ≠ s.c 256 := by
  obtain ⟨s, q, l, B, r, nb, e0, ec, e1, -, -⟩ := prunedU
  have len : s.ctx.length = 270 := by simp [ec, ctxU]
  have c : s.c last57.tx.h = (R57, 0) := by rw [CLed.c, ec, ← R57_eq]; rfl
  have c' : s.c 255 = (R1', 0) := by rw [CLed.c, ec, ← R1_eq]; rfl
  have e : Up 256 0 s.ctx.length = C57 := by rw [len]; rfl
  have o : last57.Ok := ⟨by decide, le_rfl, facts57.1, facts57.2.1, nofun⟩
  have st : last57.tx.stmt C57 (R57, 0) 0 last57.cell = last57.x := Spec.stmt_eq (s := last57) 0 rfl
  have y : last57.cell.Y = Cell.Hstmt C57.G last57.x.l := (Spec.cell_Y (s := last57)).trans (congrFun (Hstmt_par C57 1 1) _)
  let ev57 : CE := ⟨some clr, rs 16, rs 16, 16, 16, .node last57.cell clr, .raw u1⟩
  have ok : ClrOK C57 5 (Cell.Hstmt C57.G last57.x.l) last57.cell ev57 last57.cell clr :=
    ⟨o.acc 0, by decide, .inr ⟨by rw [y]; rfl, fun _ => paths57.1, fun z => absurd rfl z⟩⟩
  have esc : ¬ ClrEsc C57 5 (Cell.Hstmt C57.G last57.x.l) last57.cell ev57 last57.cell clr := by
    rintro (z | z | z)
    · exact facts57.2.2.1 z.2
    · exact facts57.2.2.2.1 z
    · exact z.1 (by rw [y]; rfl)
  have g : (shd 5 (key 256) = s0 ∧ shd 5 (key 257) = s0) ∧ [key 256, key 257].Nodup ∧
      ∀ x ∈ [key 256, key 257], x ≠ Z ∧ shd 5 x = s0 ∧ x ∉ late.win.map (·.1) := by decide +kernel
  have lg : (logOf 5 s0 (N.take 256)).take 16 = N.take 16 := by
    rw [show logOf 5 s0 (N.take 256) = N.take 256 from
      List.filter_eq_self.2 fun y m => decide_eq_true (N_good.2.2 y (List.mem_of_mem_take m)).2, List.take_take]; rfl
  have kp : (rs 16, 16, 256) ∈ (q s0).kept := by rw [e0]; exact .tail _ (.head _)
  have k := QUReach.tx last57.tx (fun _ => ev57) r (by rw [len]; rfl) (by
    rw [e]; refine ⟨⟨nofun, rfl, by rw [len]; decide, by rw [len]; decide, ?_⟩, g.2.1, fun x m => ⟨(g.2.2 x m).1, by rw [(g.2.2 x m).2.1, e0]; exact (g.2.2 x m).2.2⟩⟩
    rw [c]; refine ⟨⟨of_decide_eq_true rfl, of_decide_eq_true rfl, of_decide_eq_true rfl, of_decide_eq_true rfl⟩, ?_⟩
    show QCells C57 5 _ last57.tx _ _ 0 [last57.cell]
    unfold QCells; rw [st, show shd 5 last57.cell.nf0 = s0 from g.1.1, show shd 5 last57.cell.nf1 = s0 from g.1.2]
    exact ⟨⟨⟨.head _, .head _⟩, ok⟩, fun _ h => (nomatch h), ⟨kp, ok, rfl⟩, ⟨kp, paths57.2.1⟩, trivial⟩)
  refine ⟨_, _, _, _, k, not_or.2 ⟨nb, ?_⟩, ?_, by rw [e0]; rfl, ?_, fun z => facts57.2.2.2.2 (Prod.mk.inj (c.symm.trans (z.symm.trans c'))).1⟩
  · rw [e, c, e1]
    show ¬ QEsc C57 5 _ last57.tx _ _ 0 [last57.cell]
    unfold QEsc; rw [st, show shd 5 last57.cell.nf0 = s0 from g.1.1, show shd 5 last57.cell.nf1 = s0 from g.1.2]
    rintro (⟨_, ⟨⟩, z⟩ | z | ⟨⟨⟩⟩ | z | z | ⟨⟨⟩⟩)
    · exact esc z
    · exact esc z
    · exact paths57.2.2.1 (lg ▸ z)
    · exact paths57.2.2.2 (lg ▸ z)
  · have := N_good.1
    simp only [capply, e1, List.length_append, List.length_take, this]; rfl
  · have : logOf 5 s0 last57.tx.nfs = [key 256, key 257] :=
      List.filter_eq_self.2 (List.forall_mem_cons.2 ⟨decide_eq_true g.1.1, List.forall_mem_singleton.2 (decide_eq_true g.1.2)⟩)
    simp only [this, e0, len]; decide +kernel

/-! One cell under a stamp of its own, after an upgrade at height 64. -/
def emptyRoot (t : Nat) : Dg := tree (Up 64 0 t) (Up 64 0 t).depth (([] : List Dg).getD · (ev (Up 64 0 t).G emptyQ)) 0
theorem empty_blocksU : ∀ n < 1000, ∃ s q l, PUReach (Up 64 0) 8 s q l (zl = Z) False ∧ s.ctx = (List.range n).map (emptyRoot ·, 0) ∧ s.filed = [] ∧
    s.leaves = [] ∧ s.fees = 0 ∧ s.acc = [] ∧ ∀ a, NoItems C n (q a) []
  | 0, _ => ⟨_, _, _, .init, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨⟨rfl, rfl, rfl⟩, rfl, fun _ _ h => by cases h⟩⟩
  | n+1, h => by
    obtain ⟨s, q, l, r, e0, e1, e2, e3, e5, e4⟩ := empty_blocksU n (by omega)
    have len : s.ctx.length = n := by simp [e0]
    have k := PUReach.close [] 0 [] 0 0 r ⟨by omega, by simp, by simp, Nat.le_refl _, by simp, by rw [e3]; simp [Up, env], Nat.zero_le _,
      by simp, by simp [e2, CLed.mints, mintQ]⟩
    exact ⟨_, _, _, k, by simp only [capply, len, List.range_succ, List.map_append, ← e0]; rfl, e1, by simp [capply, e2, CLed.mints, mintQ], rfl, e5,
      fun a => by rw [len]; exact (e4 a).close⟩
/-- The one transaction is accepted at height 75, under anchor 64. -/
theorem stamp_upgrade_chain : ∃ s q l B M, PUReach (Up 64 0) 8 s q l B M ∧ ¬ B ∧ ¬ M ∧ s.acc.map (fun a => (a.1, a.2.2.h)) = [(75, 64)] ∧
    s.filed.length = 2 := by
  obtain ⟨s, q, l, r, e0, e1, -, -, e5, e4⟩ := empty_blocksU 75 (by omega)
  have len : s.ctx.length = 75 := by simp [e0]
  let p : Spec := { last57 with h := 64, root := emptyRoot 64 }
  have c : s.c p.tx.h = (emptyRoot 64, 0) := by rw [CLed.c, e0]; rfl
  have e : Up 64 0 s.ctx.length = C57 := by rw [len]; rfl
  have o : p.Ok := ⟨by decide, le_rfl, (nf_with _ (dummy 57 _) ..).trans ((nf_with _ (dummy 57 _) ..).symm.trans facts57.1), facts57.2.1, nofun⟩
  have nf : key 256 ≠ Z ∧ key 257 ≠ Z ∧ key 256 ≠ key 257 := by decide +kernel
  have z : Zl C.G = Zl C57.G := Same.eZl ⟨rfl, rfl⟩
  have x : ∀ y, y ≠ Z → X C57.G 8 (85 - 8) (Zl C57.G) y u00 := fun y h => ⟨Nat.zero_le _, rfl, h.symm, h.symm, h.symm⟩
  have kp : ∀ a, (Zl C57.G, 0, p.tx.h) ∈ (q a).kept := fun a => z ▸ (e4 a).kept 64 rfl (by omega) (by omega)
  have w : ∀ a y, y ∉ (q a).win.map (·.1) := fun a y => by rw [(e4 a).win]; exact List.not_mem_nil
  have a := cells_q (C := C57) (c := 8) kp _ _ (o.cells 0 rfl)
  obtain ⟨o1, o2, o3⟩ := one_cell (C := C57) (c := 8) (q := q) (u0 := u00) (u1 := u00) (Spec.stmt_eq (s := p) 0 rfl).symm
    ⟨a.1, a.2.1, ⟨kp _, x _ nf.1⟩, ⟨kp _, x _ nf.2.1⟩, trivial⟩
  have k := PUReach.tx p.tx _ _ _ r (by rw [len]; rfl) (e ▸ o1)
    ⟨nofun, show 64 % 8 = 0 from rfl, len.trans_le (show 75 ≤ 64 + 64 by omega), len.ge,
      by rw [e, c]; exact ⟨of_decide_eq_true rfl, of_decide_eq_true rfl, of_decide_eq_true rfl, of_decide_eq_true rfl⟩, by rw [e, c]; exact o2⟩
    ⟨List.nodup_cons.2 ⟨fun m => nf.2.2 (List.mem_singleton.1 m), List.nodup_singleton _⟩,
      List.forall_mem_cons.2 ⟨⟨nf.1, w _ _⟩, List.forall_mem_singleton.2 ⟨nf.2.1, w _ _⟩⟩⟩
  refine ⟨_, _, _, _, _, k, not_or.2 ⟨zl_ne, ?_⟩, not_or.2 ⟨id, fun z => facts57.2.2.2.1 (o3 (e ▸ z))⟩, by simp only [capply, e5, len]; rfl, by simp only [capply, e1]; rfl⟩
  rw [e1]
  rintro (⟨_, ⟨⟩, -⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | z | z | ⟨⟨⟩⟩) <;> exact no_coll_up (by simp) _ z
end Link.Witness
#print axioms Link.Witness.pruned_upgrade_chain
#print axioms Link.Witness.stamp_upgrade_chain
