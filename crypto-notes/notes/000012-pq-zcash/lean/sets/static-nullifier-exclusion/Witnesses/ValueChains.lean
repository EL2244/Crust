import Witnesses.Actions
/-! Two chains with value, checked by the kernel on BLAKE3: a mint in block 0 and its spend, in a note tree of depth 48 (the
standard mode at the small scale), and the same across an upgrade to depth 57. No bad event occurs on either. -/
set_option linter.deprecated false
set_option Elab.async false
set_option maxRecDepth 100000
namespace Link.Witness
open TowerField Leaf
def C0 := env 48 8
def cm0 : Dg := Cell.cmOf (par 48) 0 (k 3) (k 4) zm ((dummy 48 3).pk (par 48))
def mintLeaf : Qy := leafQ cm0 1 (n64 1000) (n64 0) (n64 0)
def lam : Dg := ev C0.G mintLeaf
def root (d : Nat) : Dg := pad C0 lam 0 d
/-- the inputs that the blocks hash: the two leaves, the nodes above the mint, and the nodes of empty subtrees -/
def blockQ (D : Nat) : List Qy := emptyQ :: mintLeaf :: ((List.range D).map (fun i => ("nt", (root i).l ++ (Zt C0 i).l)) ++
  (List.range D).map fun i => ("nt", (Zt C0 i).l ++ (Zt C0 i).l))
fast_copies blockQ

theorem treeQ_empty {f} : ∀ j o, (∀ i, o ≤ i → f i = ev C0.G emptyQ) → ∀ q ∈ treeQ C0 j f o, ∃ i < j, q = ("nt", (Zt C0 i).l ++ (Zt C0 i).l)
  | 0, _, _ => by simp [treeQ]
  | j+1, o, h => by
    have h' := fun i (hi : o + 2 ^ j ≤ i) => h i (Nat.le_trans (Nat.le_add_right _ _) hi)
    simp only [treeQ, List.forall_mem_cons, List.forall_mem_append, tree_Z C0 j o h, tree_Z C0 j _ h']
    exact ⟨⟨j, by omega, rfl⟩, fun q m => (treeQ_empty j o h q m).imp fun _ a => ⟨by omega, a.2⟩,
      fun q m => (treeQ_empty j _ h' q m).imp fun _ a => ⟨by omega, a.2⟩⟩
def lay (i : Nat) : Dg := [lam].getD i (ev C0.G emptyQ)
theorem lay_empty (i) (h : 2 ^ 0 ≤ i) : lay i = ev C0.G emptyQ := by obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' h; rfl
theorem tree_root (j) : tree C0 j lay 0 = root j := by have := tree_pad C0 lay_empty j; rwa [Nat.zero_add] at this
theorem treeQ_cover {D} : ∀ j ≤ D, ∀ q ∈ treeQ C0 j lay 0, q ∈ blockQ D
  | 0, _ => by simp [treeQ]
  | j+1, h => by
    have e := fun i (hi : 0 + 2 ^ j ≤ i) => lay_empty i (by have := Nat.two_pow_pos j; omega)
    simp only [treeQ, List.forall_mem_cons, List.forall_mem_append, tree_root, tree_Z C0 j _ e]
    refine ⟨.tail _ (.tail _ (List.mem_append_left _ (List.mem_map.2 ⟨j, List.mem_range.2 h, rfl⟩))), treeQ_cover j (by omega), fun q m => ?_⟩
    obtain ⟨i, a, rfl⟩ := treeQ_empty j _ e q m
    exact .tail _ (.tail _ (List.mem_append_right _ (List.mem_map.2 ⟨i, List.mem_range.2 (by omega), rfl⟩)))

variable (dep : Nat → Nat)
def Cs (t : Nat) : CEnv := env (dep t) 8
theorem same (t) : Same C0 (Cs dep t) := ⟨rfl, rfl⟩
/-- the ledger after n ≥ 1 blocks -/
def St (n : Nat) : CLed := { ctx := (List.range n).map fun t => (root (dep t), 8), leaves := [lam], pool := 1000, issued := 1000 }
theorem closeQ {D} (hD : ∀ t, dep t ≤ D) (t) : tree (Cs dep t) (dep t) ([lam].getD · (ev (Cs dep t).G emptyQ)) 0 = root (dep t) ∧
    ∀ q ∈ treeQ (Cs dep t) (dep t) ([lam].getD · (ev (Cs dep t).G emptyQ)) 0, q ∈ blockQ D := by
  rw [← (same dep t).eTree, ← (same dep t).eTreeQ, ← (same dep t).eEv]; exact ⟨tree_root _, treeQ_cover _ (hD t)⟩
theorem blocks {D} (hD : ∀ t, dep t ≤ D) : ∀ n < 1000, ∃ l, UReach (Cs dep) (St dep (n + 1)) l ∧ ∀ q ∈ l, q ∈ blockQ D
  | 0, _ => by
    have m : ({} : CLed).mints (Cs dep 0) [(1000, cm0)] = [lam] := by rw [CLed.mints, ← (same dep 0).eEv]; rfl
    have r := UReach.step (Cs := Cs dep) (.close [(1000, cm0)] 0 [lam] 8 0) .init
      ⟨by decide, by decide, by simp, le_rfl, by decide, rfl, Nat.two_pow_pos _, fun x h => .inl (m ▸ h), fun x h => m ▸ h⟩ trivial nofun
    have e : capply (Cs dep 0) {} (.close [(1000, cm0)] 0 [lam] 8 0) = St dep 1 := by
      simp only [capply, m]; rw [show (Cs dep 0).depth = dep 0 from rfl, (closeQ dep hD 0).1]; rfl
    exact ⟨_, e ▸ r, List.forall_mem_cons.2 ⟨.head _, List.forall_mem_cons.2 ⟨.tail _ (.head _), (closeQ dep hD 0).2⟩⟩⟩
  | n+1, h => by
    obtain ⟨l, r, q⟩ := blocks hD n (by omega)
    have len : (St dep (n + 1)).ctx.length = n + 1 := by simp [St]
    have r := UReach.step (.close [] 0 [lam] 8 0) r
      ⟨by omega, by decide, by simp, le_rfl, by simp [St], by rw [len]; rfl, Nat.two_pow_pos _, fun x h => .inl h, fun x h => h⟩ trivial nofun
    have e : capply (Cs dep (n + 1)) (St dep (n + 1)) (.close [] 0 [lam] 8 0) = St dep (n + 2) := by
      simp only [capply, len]; rw [show (Cs dep (n + 1)).depth = dep (n + 1) from rfl, (closeQ dep hD _).1]
      simp [St, List.range_succ, CLed.mints, mintQ, Cs, env]
    rw [len] at r
    exact ⟨_, e ▸ r, List.forall_mem_append.2 ⟨q, List.forall_mem_cons.2 ⟨.head _, (closeQ dep hD _).2⟩⟩⟩

/-- the spend of the mint under anchor h, in a tree of depth d -/
def spec (d h : Nat) : Spec := let p : Cell.Path2 := fun l => (false, Zt C0 l)
  ⟨d, 3, 9, h, 16, true, p, root d, (first d 3 h 16 true p).nf (par d), (dummy d 9).nf (par d)⟩
def spendQ (d h : Nat) : List Qy := (spec d h).tx.cellsQ (env d 8) (root d, 8) 0 (spec d h).tx.cells ++ outQ 16 (spec d h).tx.cms
/-- no output is zero, and equal outputs have equal inputs -/
def Clean (T : List Qy) : Prop := ∀ q ∈ T.map (fun q => (q, ev C0.G q)), q.2 ≠ Z ∧ ∀ r ∈ T.map (fun q => (q, ev C0.G q)), q.2 = r.2 → q.1 = r.1
fast_copies spec spendQ
/-- k l, with the entries of l evaluated first -/
noncomputable def forceAll {α} : List Nat → (List Nat → α) → α
  | [], k => k []
  | x :: l, k => KernelBlake3.force x fun x => forceAll l fun l => k (x :: l)
theorem forceAll_eq {α} : ∀ (l : List Nat) (k : List Nat → α), forceAll l k = k l
  | [], _ => rfl
  | _ :: l, _ => by rw [forceAll, KernelBlake3.force_eq, forceAll_eq l]
/-- the same test, with each output computed once as a number -/
noncomputable def cleanB (T : List Qy) : Bool := forceAll (T.map fun q => (ev C0.G q).nat) fun ns =>
  (T.zip ns).all fun q => !q.2.beq 0 && (T.zip ns).all fun r => !q.2.beq r.2 || decide (q.1 = r.1)
theorem clean_of {T} (h : cleanB T = true) : Clean T := by
  rw [cleanB, forceAll_eq, ← List.map_id T, List.map_map, List.zip_map'] at h
  simp only [List.all_eq_true, List.forall_mem_map, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, Function.comp, id,
    Clean] at h ⊢
  refine fun q m => ⟨fun z => ?_, fun r n z => ((h q m).2 r n).resolve_left ?_⟩
  · have := (h q m).1; rw [z] at this; cases this
  · rw [z, Nat.beq_refl]; nofun
fast_copies cleanB
theorem spend {D h n} (hD : ∀ t, dep t ≤ D) (hn : n < 900) (c2 : h % 8 = 0 ∧ n + 1 ≤ h + 64 ∧ h + 11 ≤ n + 1) (hd : dep h = dep (n + 1))
    (mem : Cell.node (par (dep h)) ((spec (dep h) h).a0.lam (par (dep h))) (spec (dep h) h).path (dep h) = root (dep h))
    (nf : (spec (dep h) h).nf0 ≠ (spec (dep h) h).nf1 ∧ (spec (dep h) h).nf0 ≠ Z ∧ (spec (dep h) h).nf1 ≠ Z)
    (cl : Clean (blockQ D ++ spendQ (dep h) h)) :
    ∃ s l, UReach (Cs dep) s l ∧ ¬ CR C0.G l ∧ (¬ ∃ u, tdQ u ∈ l ∧ ev C0.G (tdQ u) = Z) ∧ s.filed.length = 2 ∧ s.pool = 984 ∧
      s.c 0 = (root (dep 0), 8) ∧ s.acc = [(n + 1, (root (dep h), 8), (spec (dep h) h).tx)] := by
  obtain ⟨l, r, q⟩ := blocks dep hD n (by omega)
  have len : (St dep (n + 1)).ctx.length = n + 1 := by simp [St]
  have c : (St dep (n + 1)).c (spec (dep h) h).tx.h = (root (dep h), 8) := by
    show (St dep (n + 1)).c h = _; simp [CLed.c, St, List.getD, show h < n + 1 by omega]
  have e : Cs dep (St dep (n + 1)).ctx.length = env (dep h) 8 := by rw [len, hd]; rfl
  have o : (spec (dep h) h).Ok := ⟨by show h < 1000; omega, by show 16 ≤ 1000; omega, rfl, rfl, fun _ => mem⟩
  have r := UReach.step (.tx (spec (dep h) h).tx) r
    (by rw [e]; refine ⟨nofun, c2.1, len.trans_le c2.2.1, c2.2.2.trans_eq len.symm, ?_⟩; rw [c]
        exact ⟨⟨of_decide_eq_true rfl, by show h < _; omega, of_decide_eq_true rfl, of_decide_eq_true rfl⟩, o.cells 8 rfl⟩)
    ⟨List.nodup_cons.2 ⟨fun m => nf.1 (List.mem_singleton.1 m), List.nodup_singleton _⟩,
      List.forall_mem_cons.2 ⟨⟨nf.2.1, nofun⟩, List.forall_mem_singleton.2 ⟨nf.2.2, nofun⟩⟩⟩
    (by rintro _ ⟨⟩; rw [len]; exact hd)
  rw [e] at r
  have sub : ∀ y ∈ l ++ evQ (env (dep h) 8) (St dep (n + 1)) (.tx (spec (dep h) h).tx), (y, ev C0.G y) ∈ (blockQ D ++ spendQ (dep h) h).map fun q => (q, ev C0.G q) :=
    fun y m => List.mem_map_of_mem ((List.mem_append.1 m).elim (fun m => List.mem_append_left _ (q y m)) fun m =>
      List.mem_append_right _ (by simp only [evQ, c] at m; exact m))
  refine ⟨_, _, r, ?_, fun ⟨u, m, z⟩ => (cl _ (sub _ m)).1 z, rfl, ?_, ?_, ?_⟩
  · rintro ⟨d, a, b, m, m', -, -, ne, z⟩
    exact ne (Prod.mk.inj ((cl _ (sub _ m)).2 _ (sub _ m') z)).2
  · simp only [capply, c]; rfl
  · have c0 : (St dep (n + 1)).c 0 = (root (dep 0), 8) := by simp [CLed.c, St, List.getD]
    simp only [CLed.c, capply] at c0 ⊢; exact c0
  · simp only [capply, c, len]; rfl

theorem mem48 : Cell.node (par 48) ((spec 48 0).a0.lam (par 48)) (spec 48 0).path 48 = root 48 := by fast_hash; decide +kernel
theorem nf48 : (spec 48 0).nf0 ≠ (spec 48 0).nf1 ∧ (spec 48 0).nf0 ≠ Z ∧ (spec 48 0).nf1 ≠ Z := by fast_hash; decide +kernel
theorem clean48 : Clean (blockQ 48 ++ spendQ 48 0) := clean_of (by fast_hash; decide +kernel)
theorem mem57 : Cell.node (par 57) ((spec 57 64).a0.lam (par 57)) (spec 57 64).path 57 = root 57 := by fast_hash; decide +kernel
theorem nf57 : (spec 57 64).nf0 ≠ (spec 57 64).nf1 ∧ (spec 57 64).nf0 ≠ Z ∧ (spec 57 64).nf1 ≠ Z := by fast_hash; decide +kernel
theorem clean57 : Clean (blockQ 57 ++ spendQ 57 64) := clean_of (by fast_hash; decide +kernel)

theorem one_branch {C s l} (r : UReach (fun _ => C) s l) : CReach C s l := by
  induction r with
  | init => exact .init
  | step e _ c f _ ih => exact .step e ih c f
/-- A mint and its spend at depth 48. Neither exception of `exact_cr` occurs, so its conclusion holds. Block 0's tree
holds the mint alone, and the one accepted transaction is its spend, at height 11. -/
theorem value_chain : ∃ s l, CReach C0 s l ∧ ¬ CR C0.G l ∧ (¬ ∃ u, tdQ u ∈ l ∧ ev C0.G (tdQ u) = Z) ∧ Exact C0 s l ∧
    s.filed.length = 2 ∧ s.pool = 984 ∧
    s.c 0 = (root 48, 8) ∧ s.acc = [(11, (root 48, 8), (spec 48 0).tx)] := by
  obtain ⟨s, l, r, a, b, c⟩ := spend (fun _ => 48) (h := 0) (n := 10) (fun _ => le_rfl) (by omega) (by omega) rfl mem48 nf48 clean48
  have := exact_cr (env_ok 48 8) (one_branch r) [] nofun
  rw [List.append_nil] at this
  exact ⟨s, l, one_branch r, a, b, (this.resolve_left a).resolve_left b, c⟩
/-- The same across an upgrade at height 64 from depth 48 to depth 57, with the spend at height 75, anchored at height 64. -/
theorem upgrade_chain : ∃ s l, UReach (fun t => env (if t < 64 then 48 else 57) 8) s l ∧ ¬ CR C0.G l ∧
    (¬ ∃ u, tdQ u ∈ l ∧ ev C0.G (tdQ u) = Z) ∧ Exact C0 s l ∧ s.filed.length = 2 ∧ s.pool = 984 ∧
    s.c 0 = (root 48, 8) ∧ s.acc = [(75, (root 57, 8), (spec 57 64).tx)] := by
  obtain ⟨s, l, r, a, b, c⟩ := spend (fun t => if t < 64 then 48 else 57) (h := 64) (n := 74) (D := 57) (fun _ => by split <;> omega)
    (by omega) (by omega) rfl mem57 nf57 clean57
  have := upgrades (same _) (fun _ => env_ok _ 8) r [] nofun
  rw [List.append_nil] at this
  exact ⟨s, l, r, a, b, (this.resolve_left a).resolve_left b, c⟩
end Link.Witness
#print axioms Link.Witness.value_chain
#print axioms Link.Witness.upgrade_chain
