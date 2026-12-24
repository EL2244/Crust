import Witnesses.PrunedValue
import LedgerRules.AcceptedRunAuth
/-! A cell whose two actions use different signature algorithms, after an upgrade that lists a second one. -/
set_option linter.deprecated false
set_option Elab.async false
set_option maxRecDepth 100000
namespace Link.Witness
open TowerField Leaf ClearedLeafRows
def par2 : Cell.Par := ⟨"test", 7, 2, 57, 1, av⟩
/-- action 1: a zero-value note under algorithm 2, which starts a run and carries its signature -/
def second : CAct := { blank with kr := blank.knode par2 4, rho := k 9, sw := true, act := true, msg := Cell.H par2 "msg" ((k 20).l ++ (scp 64 16).l) }
/-- the spend of the mint at depth 57, with the nullifier of `second` -/
def mix : Spec := { spec 57 64 with nf1 := second.nf par2 }
def mixU : Cell.Wit := { mix.u with a1 := second }
def mixCell : CC := { mix.cell with alg := (1, 2), u := mixU }
def mixTx : CTx := { mix.tx with cells := [mixCell] }
def mixQ : List Qy := mixTx.cellsQ (env 57 8) (root 57, 8) 0 mixTx.cells ++ outQ 16 mixTx.cms
fast_copies second mix mixTx mixQ
theorem mix_nf : mix.nf0 ≠ mix.nf1 ∧ mix.nf0 ≠ Z ∧ mix.nf1 ≠ Z := by fast_hash; decide +kernel
theorem mix_other : mix.a0.nf par2 ≠ mix.nf0 ∧ second.nf (par 57) ≠ mix.nf1 := by fast_hash; decide +kernel
theorem mix_clean : Clean (blockQ 57 ++ mixQ) := clean_of (by fast_hash; decide +kernel)
theorem mix_mem : Cell.node (par 57) (mix.a0.lam (par 57)) mix.path 57 = mix.root := by fast_hash; decide +kernel
theorem acc_second {s : Spec} (e : s.d = 57 ∧ s.h = 64 ∧ s.phi = 16 ∧ s.mint = true) (o3 : s.a0.nf (par 57) = s.nf0) (o4 : second.nf par2 = s.nf1)
    (o5 : Cell.Member (par 57) 57 (s.a0.lam (par 57)) s.path s.root) : (env 57 8).Acc (1, 2) 1 s.cell.y s.x { s.u with a1 := second } := by
  obtain ⟨d, r0, r1, h, phi, mint, p, rt, n0, n1⟩ := s
  obtain ⟨rfl, rfl, rfl, rfl⟩ : d = 57 ∧ h = 64 ∧ phi = 16 ∧ mint = true := e
  have kn : second.knode par2 4 = second.kr :=
    Spec.knode_congr (A := second) (B := blank) (.refl (k 7)) (.refl (k 8)) (.refl fun _ => false) (.refl fun l => k (10 + l)) 4
  have cm : outCm 57 0 n1 = Cell.cmOf par2 0 n1 (k 5) zm (k 6) := by
    rw [show par2 = (env 57 8).par 2 1 from rfl, outCm, show par 57 = (env 57 8).par 1 1 from rfl]; simp only [Cell.cmOf, H_par, Com_par]
  have c1 : ((2 ^ 62 : Nat) : Int) = 2 ^ 62 - BitVec.toInt (0 : K) := by decide
  have c2 : 2 ^ 62 < 2 ^ 63 := by decide
  exact ⟨⟨⟨rfl, of_decide_eq_true rfl, of_decide_eq_true rfl, of_decide_eq_true rfl, of_decide_eq_true rfl, of_decide_eq_true rfl⟩, ⟨rfl, c1, rfl⟩,
    ⟨⟨of_decide_eq_true rfl, of_decide_eq_true rfl, o3, of_decide_eq_true rfl, of_decide_eq_true rfl, of_decide_eq_true rfl⟩, .inr o5, ⟨rfl, of_decide_eq_true rfl⟩, ⟨fun _ => ⟨⟨of_decide_eq_true rfl, of_decide_eq_true rfl, of_decide_eq_true rfl, of_decide_eq_true rfl⟩, rfl, rfl⟩, of_decide_eq_true rfl, of_decide_eq_true rfl, of_decide_eq_true rfl, fun _ => ⟨of_decide_eq_true rfl, of_decide_eq_true rfl⟩⟩,
      rfl, ⟨trivial, fun _ => ⟨of_decide_eq_true rfl, rfl, Spec.first_knode 57 r0 64 16 _ p, of_decide_eq_true rfl⟩⟩, rfl, ⟨rfl, c2⟩⟩,
    ⟨⟨of_decide_eq_true rfl, of_decide_eq_true rfl, o4, of_decide_eq_true rfl, of_decide_eq_true rfl, of_decide_eq_true rfl⟩, .inl rfl, ⟨cm, of_decide_eq_true rfl⟩, ⟨nofun, of_decide_eq_true rfl, of_decide_eq_true rfl, of_decide_eq_true rfl, nofun⟩, rfl, ⟨trivial, fun _ => ⟨of_decide_eq_true rfl, rfl, kn, of_decide_eq_true rfl⟩⟩,
      ⟨rfl, rfl⟩, ⟨.refl (2 ^ 62 + 0), c2⟩⟩, ⟨rfl, rfl, rfl⟩⟩, .inl (Spec.words _), rfl, rfl, rfl⟩
theorem mix_cells : mixTx.Cells (env 57 8) (root 57, 8) 0 mixTx.cells := by
  show mixTx.Cells (env 57 8) (root 57, 8) 0 [mixCell]
  unfold CTx.Cells
  rw [show mixTx.stmt (env 57 8) (root 57, 8) 0 mixCell = mix.x by unfold CTx.stmt; rfl]
  exact ⟨⟨⟨.head _, .tail _ (.head _)⟩, acc_second ⟨rfl, rfl, rfl, rfl⟩ rfl rfl mix_mem, Spec.cell_Y (s := mix)⟩, fun _ h => (nomatch h), trivial⟩
theorem mix_chain (dep : Nat → Nat) (hD : ∀ t, dep t ≤ 57) (d0 : dep 64 = 57) (d1 : dep 75 = 57) : ∃ s l, UReach (Cs dep) s l ∧ ¬ CR C0.G l ∧ (¬ ∃ u, tdQ u ∈ l ∧ ev C0.G (tdQ u) = Z) ∧
    s.c 0 = (root (dep 0), 8) ∧ s.acc = [(75, (root 57, 8), mixTx)] := by
  obtain ⟨l, r, q⟩ := blocks dep hD 74 (by omega)
  generalize hS : St dep (74 + 1) = S at r
  have len : S.ctx.length = 75 := by simp [← hS, St]
  have c : S.c mixTx.h = (root 57, 8) := by show S.c 64 = _; simp [← hS, CLed.c, St, List.getD, d0]
  have c0 : S.c 0 = (root (dep 0), 8) := by simp [← hS, CLed.c, St, List.getD]
  have fl : S.filed = [] ∧ S.acc = [] := by rw [← hS]; exact ⟨rfl, rfl⟩
  have e : Cs dep S.ctx.length = env 57 8 := by rw [len, Cs, d1]
  have r := UReach.step (.tx mixTx) r
    (by rw [e]; refine ⟨nofun, rfl, by rw [len]; decide, by rw [len]; decide, ?_⟩; rw [c]
        exact ⟨⟨of_decide_eq_true rfl, of_decide_eq_true rfl, of_decide_eq_true rfl, of_decide_eq_true rfl⟩, mix_cells⟩)
    ⟨List.nodup_cons.2 ⟨fun m => mix_nf.1 (List.mem_singleton.1 m), List.nodup_singleton _⟩,
      List.forall_mem_cons.2 ⟨⟨mix_nf.2.1, by rw [fl.1]; nofun⟩, List.forall_mem_singleton.2 ⟨mix_nf.2.2, by rw [fl.1]; nofun⟩⟩⟩
    (by rintro _ ⟨⟩; rw [len]; exact d0.trans d1.symm)
  rw [e] at r
  have sub : ∀ y ∈ l ++ evQ (env 57 8) S (.tx mixTx), (y, ev C0.G y) ∈ (blockQ 57 ++ mixQ).map fun q => (q, ev C0.G q) :=
    fun y m => List.mem_map_of_mem ((List.mem_append.1 m).elim (fun m => List.mem_append_left _ (q y m)) fun m =>
      List.mem_append_right _ (by simp only [evQ, c] at m; exact m))
  refine ⟨_, _, r, ?_, fun ⟨u, m, z⟩ => (mix_clean _ (sub _ m)).1 z, ?_, ?_⟩
  · rintro ⟨d, a, b, m, m', -, -, ne, z⟩
    exact ne (Prod.mk.inj ((mix_clean _ (sub _ m)).2 _ (sub _ m') z)).2
  · simp only [CLed.c, capply] at c0 ⊢; exact c0
  · simp only [capply, c, len, fl.2]; rfl
/-- A mint under algorithm 1 at depth 48, where the circuit lists no other. After the upgrade it lists 1 and 2, and one cell spends the mint and a
note under algorithm 2. No exception of spent_once_upgrades occurs, for c = 5 and c = 8. The cell meets the relation for neither algorithm alone. -/
theorem two_algorithms_chain {c} (hc : c ∈ [5, 8]) : ∃ s q l B, QUReach (Up 64 8) c s q l B ∧ ¬ B ∧ ¬ CR C0.G l ∧ (¬ ∃ u, tdQ u ∈ l ∧ ev C0.G (tdQ u) = Z) ∧
    ((Up 64 8 0).reg = [(1, 1)] ∧ (Up 64 8 75).reg = [(1, 1), (2, 1)]) ∧ s.c 0 = (root 48, 8) ∧ s.acc = [(75, (root 57, 8), mixTx)] ∧ s.acts.map (·.1) = [(1, 1), (2, 1)] ∧
    (∃ o ∈ s.acts, o.2.val = 1000 ∧ lamO C0 o ∈ s.leaves) ∧ ∀ g ∈ [1, 2], ∀ V, ¬ Cell.Rel ((Up 64 8 75).par g 1) V mixCell.x' mixCell.u := by
  obtain ⟨s, l, r, a, b, e0, e1⟩ := mix_chain (fun t => if t < 64 then 48 else 57) (fun _ => by split <;> omega) rfl rfl
  obtain ⟨q, B, r, n, -⟩ := native_upgrades (C := C0) (Cs := Up 64 8) (c := c) (fun _ => ⟨rfl, rfl⟩) r
  have n : ¬ B := fun z => (n z).elim (Zl_main ..).2 fun ⟨_, _, z⟩ => no_coll_up hc _ z
  have m : ((1, 1), mix.a0) ∈ s.acts := by rw [CLed.acts, e1]; exact .head _
  have k := spent_once_upgrades (C := C0) (Cs := Up 64 8) (c := c) (fun _ => ⟨rfl, rfl⟩) (fun _ => env_ok _ 8) (by simp at hc; omega) r
  refine ⟨s, q, l, B, r, n, a, b, ⟨rfl, rfl⟩, e0, e1, by rw [CLed.acts, e1]; rfl,
    ⟨_, m, rfl, ((((k.resolve_left n).resolve_left a).resolve_left b).2 _ m).resolve_left (by decide)⟩, ?_⟩
  exact List.forall_mem_cons.2 ⟨fun _ z => mix_other.2 z.act1.S1.2.2.1, List.forall_mem_singleton.2 fun _ z => mix_other.1 z.act0.S1.2.2.1⟩
/-- The same cell on a chain of one branch, at depth 57: no exception of auth_cr occurs, and the cell is a run. -/
theorem two_algorithms_run : ∃ s l, CReach (env 57 8) s l ∧ ¬ CR (env 57 8).G l ∧ (¬ ∃ u, tdQ u ∈ l ∧ ev (env 57 8).G (tdQ u) = Z) ∧
    s.acc = [(75, (root 57, 8), mixTx)] ∧ TxRun (env 57 8) (root 57, 8) mixTx fun _ => mixCell := by
  obtain ⟨s, l, r, a, b, -, e1⟩ := mix_chain (fun _ => 57) (fun _ => le_rfl) rfl rfl
  have h : Same C0 (env 57 8) := ⟨rfl, rfl⟩
  rw [h.eEv] at b
  have a : ¬ CR (env 57 8).G l := by simp only [CR, Cell.Col, ← h.eH] at a ⊢; exact a
  have k := auth_cr (env_ok 57 8) (one_branch r) [] nofun
  rw [List.append_nil] at k
  refine ⟨s, l, one_branch r, a, b, e1, ((k.resolve_left a).resolve_left b).1 (75, (root 57, 8), mixTx) (by rw [e1]; exact .head _) _ fun j hj => ?_⟩
  obtain rfl : j = 0 := Nat.lt_one_iff.1 hj
  rfl
end Link.Witness
#print axioms Link.Witness.two_algorithms_chain
#print axioms Link.Witness.two_algorithms_run
