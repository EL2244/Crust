import AuthorizationDebts.CheckedNodes
/-! A toy link leaf: three BLAKE3 calls, the rows that its program asks for, and an assignment on real BLAKE3 values. It is Checked. -/
namespace CompiledCircuits.FrameRows.LinkLeaf
open TowerField RowChecker Leaf LedgerRules.ChainCircuits LedgerRules.RecursiveRows
def real : Calls := fun t lf k p q lo hi => realC t lf k p q = (lo, hi)
def ka : Dg := ⟨1, 2, 3, 4⟩
def cv : Dg := cvK 1 .z 1054
/-- registers 0-9 the header, 10-17 the two linked words, 18-27 constants, 28 the link call, 33 and 38 the header calls -/
def prog : Prog := let o := fun r => (List.range 4).map (Op.out · r)
  ⟨((List.range 10 ++ List.range' 20 8).map (fun i => Op.app (.var i) []) ++ (0 :: cv.l ++ ka.l ++ [14]).map (fun c => Op.app (.cst c) []) ++
      Op.app (.call 64 10 false) (List.range' 18 5 ++ List.range' 10 8) :: o 28 ++ Op.app (.call 64 17 false) (18 :: List.range' 23 4 ++ List.range 8) :: o 33 ++
      Op.app (.call 16 26 false) (18 :: List.range' 34 4 ++ [8, 9] ++ .replicate 6 18) :: o 38 ++ Op.app .xor [0, 27] :: (List.range 4).map fun i => Op.app .xor [6 + i, 29 + i]).toArray,
    .range' 43 5, [39, 40, 41, 42, 0, 1, 18], (List.range 8).map fun i => (10 + i, 424 + i)⟩
/-- each variable is the message word of the call that reads it -/
def lay : Lay := ⟨fun i => vr (if i < 8 then 680 + i else if i < 10 then 928 + i else 404 + i), fun r => (r - 23) / 5, fun _ _ => []⟩
/-- the rows that a program asks for under a layout -/
def asked (p : Prog) (L : Lay) (cap : Nat) : Sy (List Rq) := p.run L cap (fun s q => s ++ [q]) []
theorem run_eq {σ} (p : Prog) (L cap) (e : σ → Rq → σ) (s) : p.run L cap e s = let z := asked p L cap; ⟨z.regs, z.ok, z.s.foldl e s⟩ := by
  have t : ∀ l : List Rq, (l.map fun x => [x]).flatten = l := fun l => by induction l <;> simp [*]
  have h : ∀ (l : List Op) (z : Sy (List Rq)), l.foldl (step L cap e) ⟨z.regs, z.ok, z.s.foldl e s⟩ =
      let y := l.foldl (step L cap fun s q => s ++ [q]) z; ⟨y.regs, y.ok, y.s.foldl e s⟩ := fun l => by
    induction l with
    | nil => exact fun _ => rfl
    | cons o l ih => intro z; rw [List.foldl_cons, List.foldl_cons, ← ih]; cases o <;> simp [step, t]
  have := h p.ops.toList ⟨#[], true, []⟩
  simp only [List.foldl_nil] at this
  simp [asked, Prog.run, ← Array.foldl_toList, this, t]
/-- a file that holds exactly these rows passes the check -/
theorem check_asked {p L cap s} (a : (asked p L cap).ok = true) (b : same s.tm (p.stm (asked p L cap).regs).tm = true) :
    let l := (asked p L cap).s.map toRow; CompiledCircuits.check l.toArray cap s l.idxOf p L = true := by
  intro l
  have h : ∀ m : List Rq, (∀ q ∈ m, toRow q ∈ l) → m.foldl (fun s q => s && decide (l.toArray[l.idxOf (toRow q)]? = some (toRow q))) true = true := fun m => by
    induction m with
    | nil => exact fun _ => rfl
    | cons q m ih => intro u; rw [List.foldl_cons, decide_eq_true (by simpa using List.getElem?_idxOf (u q (.head _)))]; exact ih fun x y => u x (.tail _ y)
  simp only [CompiledCircuits.check, run_eq, a, b, Bool.true_and, Bool.and_true]
  exact h _ fun _ => List.mem_map_of_mem
def rows : Array RowChecker.Row := ((asked prog lay 4).s.map toRow).toArray
def f : Dg := ⟨11, 12, 13, 14⟩
def kw : Dg := ⟨21, 22, 23, 24⟩
def root : Dg := fV realC 0 64 10 cv f kw
def mid1 : Dg := fV realC 0 64 17 ka ⟨14, 0, 5, 6⟩ ⟨7, 8, root.a, root.b⟩
def dig : Dg := fV realC 0 16 26 mid1 ⟨root.c, root.d, 0, 0⟩ ⟨0, 0, 0, 0⟩
/-- words 166 to 187 of a call -/
def call (n fl : Nat) (k : Dg) (m : List K) (y : Dg) : List K := [0, .ofNat 64 (n + fl * 2 ^ 32 + 2 ^ 56)] ++ m ++ k.l ++ [0, 0, 0, 0] ++ y.l
def w (c : Nat) : K := if c % 256 < 166 then 0 else (([[0, 0, 1] ++ dig.l ++ [14], call 64 10 cv (f.l ++ kw.l) root, call 64 17 ka [14, 0, 5, 6, 7, 8, root.a, root.b] mid1,
  call 16 26 mid1 [root.c, root.d, 0, 0, 0, 0, 0, 0] dig].getD (c / 256) []).getD (c % 256 - 166) 0)
def leaf : Ob := (⟨.empty, 4, ⟨10, [], false, false, 14, 0, 0, ka, ka, ka, ka⟩, prog, lay, fun _ => [], true⟩, w)
instance (z r) : Decidable (RowChecker.Row.Holds z r) := by unfold RowChecker.Row.Holds; infer_instance
theorem rows_iff {z} : (∀ r ∈ rows, r.Holds z) ↔ ∀ q ∈ (asked prog lay 4).s, RowChecker.Row.Holds z ⟨q.1.map fun p => (toL p.1, toL p.2), toL q.2⟩ := by
  simp only [rows, List.mem_toArray, List.forall_mem_map, toRow, holds_norm]
theorem sat : SatT real rows leaf := by
  have a : ∀ i < 4, let z := blk w i; ((z 167).getLsbD 56 = true → (realC (z 166) (z 167 &&& 0xff000000ff) (d4 z 176) (d4 z 168) (d4 z 172)).1 = d4 z 184) ∧ (z 167).getLsbD 63 = false ∧
      (∀ u < 12, (z 167).getLsbD (57 + u / 2) = false) ∧ ∀ j < 5, z (188 + j) = 0 := by decide +kernel
  refine ⟨by decide +kernel, fun i l => ?_, rows_iff.2 (by decide +kernel)⟩
  obtain ⟨p, q, s, t⟩ := a i l
  refine ⟨fun h => ⟨_, Prod.ext (p h) rfl, fun h => absurd (q ▸ h) nofun⟩, fun u l h => absurd (s u l ▸ h) nofun, ?_⟩
  show Block.AluRel (blk w i)
  simp [Block.AluRel, Block.cin, show blk w i 188 = 0 from t 0 (by omega), show blk w i 189 = 0 from t 1 (by omega), show blk w i 190 = 0 from t 2 (by omega),
    show blk w i 191 = 0 from t 3 (by omega), show blk w i 192 = 0 from t 4 (by omega)]
/-- the leaf links f to kw, under a link relation that holds on this pair alone -/
theorem checked (P Hs d alg sg rr tf fr ns) : Checked real (instB 1 .z) P Hs d alg ⟨sg, fun a b => a = decW f ∧ b = decW kw, rr, tf, fr⟩ (fun i => if i = 14 then 1 else 0) ka leaf ns :=
  .lk sat rfl rfl (by decide +kernel) rfl (check_asked (by decide +kernel) (by decide +kernel)) fun a b h => by
    rw [show grp (leaf.1.F.map leaf.2) = [f, kw] by decide +kernel] at h
    cases h; simp
/-- the other premises of Checked.good hold with it, at the default parameters -/
theorem good (Hs d alg sg rr tf fr ns) : ∃ r, GoodRank (instB 1 .z) {} Hs d alg ⟨sg, fun a b => a = decW f ∧ b = decW kw, rr, tf, fr⟩ (fun i => if i = 14 then 1 else 0) ka (leaf, ns, r) :=
  (checked ..).good (fun _ _ _ _ _ _ _ => id) (fun _ => rfl) rfl
/-- the rows refuse the assignment once a word of the root is changed -/
theorem changed : ¬ ∀ r ∈ rows, r.Holds fun c => if c = 686 then w c + 1 else w c := mt rows_iff.1 (by decide +kernel)
end CompiledCircuits.FrameRows.LinkLeaf
#print axioms CompiledCircuits.FrameRows.LinkLeaf.checked
#print axioms CompiledCircuits.FrameRows.LinkLeaf.good
