import LedgerRules.BytesEndExample
import LedgerRules.DesignLaws
/-! Witnesses of the fact V: one cell with a spend at the standard settings, and the cells of a mined payment at toy settings. -/
namespace LedgerRules.Safe.Demo
open LedgerRules.ChainCircuits List
section
variable {W : Type} [DecidableEq W] (o : Ops W) (K : Nat)
def cellPos (sp : Bool) (v : U) (i : Int) : Po W := ⟨sp, sp, false, v, o.num i, o.num (i + 1), o.num (i + 2), o.num (i + 3), o.num (i + 4),
  replicate 57 (false, zero o), ⟨[], [], [], []⟩⟩
/-- a read of the history that no position selects -/
def idleRow : Row W U Bool := ⟨[zero o, zero o, zero o], [], replicate 6 false,
  replicate (Par.stdLag.dF + (Par.stdLag.dH - Par.stdLag.lgE)) (false, zero o)⟩
theorem idle_rows (hr : W) (a b c : W × U) : ∀ (n : Nat) (l : Cks W U Bool), Par.stdLag.ok l = true →
    let r := (replicate n (idleRow o)).foldl (fun a r => let y := gapRow .stdLag false (val o) hr a.1 r; (y.1, a.2 ++ y.2)) ([a, b, c], l)
    r.1 = [a, b, c] ∧ Par.stdLag.ok r.2 = true
  | 0, _, h => ⟨rfl, h⟩
  | n + 1, l, h => idle_rows hr a b c n _ (all_append.trans (by rw [show l.all _ = true from h]; rfl))
/-- at index 0, a spend of 100 that clears rho, an output of 90, an unused position, 10 in the fee slot, and K idle reads -/
def cellWit : VWit W U Bool := let s := cellPos o true 100 10; let cm := s.cm (val o) .stdLag (zero o)
  { e := 0, rt := AppendTrees.climb (nd o DomainTagNumber.nd) cm s.path, hr := zero o, sp := zero o, al := o.num 1, tr := o.num 2, gr := cm
    rho := o.H DomainTagNumber.r [o.num 2, cm], nw := true, cu := false, x1 := 0, pos := [s, cellPos o false 90 20, cellPos o false 0 30]
    prev := ⟨zero o, zero o, zero o, 0, 0, false⟩, kF := o.num 3, w := 10, cap := 8, hist := replicate K (idleRow o) }
def cellPub : VPub W U Bool := let w := cellWit o K; let Hs := hGap .stdLag false K
  let g (p : Po W) := (true, p.g0 (val o) .stdLag Hs w.rho 0, p.g1 (val o) .stdLag Hs w.rho 0)
  let x : VPub W U Bool := ⟨ancOf (val o) .stdLag 0 w.rt w.hr w.sp, true, true, false, w.prev.cell (val o) .stdLag, zero o, zero o,
    [g (cellPos o true 100 10), g (cellPos o false 90 20), (false, zero o, zero o)], 0, 5, zero o, 0⟩
  let A := (w.link (val o) .stdLag x).cell (val o) .stdLag
  { x with A, cmF := cmOf (val o) w.kF A (10 - 5) }
/-- For every hash and every number K of pooled reads the cell opens, has the shape of the standard settings, and balances. -/
theorem spend_cell : VOk o .stdLag (hGap .stdLag false K) (cellPub o K) (cellWit o K) ∧
    (cellWit o K).shape .stdLag (hGap .stdLag false K) = true ∧
    ((cellWit o K).link (val o) .stdLag (cellPub o K)).s = 0 ∧ ((cellWit o K).link (val o) .stdLag (cellPub o K)).owed = false := by
  refine ⟨⟨rfl, rfl, fun _ => rfl, fun _ => rfl, nofun, fun _ => rfl, nofun, rfl, (by decide : (0 : U) ≤ 0),
    (by decide : (5 : U) ≤ 8 ∧ (8 : U) ≤ 10 ∧ 10 ≤ Par.stdLag.MAX), fun _ => rfl, fun q m e => ?_, ?_⟩, ?_,
    (by decide : (0 : U) - 0 + 100 - 90 - 10 = 0), rfl⟩
  rotate_left
  · obtain ⟨a, b⟩ := idle_rows o (zero o) _ _ _ K [] rfl
    refine all_append.trans (Bool.and_eq_true_iff.2 ⟨b, ?_⟩)
    erw [a]; rfl
  · exact Bool.and_eq_true_iff.2 ⟨rfl, beq_iff_eq.2 map_replicate⟩
  rcases m with _ | ⟨_, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩
  · exact ⟨rfl, rfl, fun _ => rfl, fun _ _ => rfl, (by decide : 100 ≤ Par.stdLag.MAX), nofun⟩
  · exact ⟨rfl, rfl, nofun, nofun, (by decide : 90 ≤ Par.stdLag.MAX), nofun⟩
  · cases e
end
/-- At the toy settings and hash of bytes_up, the payment of four actions in its chain has witnesses for both of its cells, whose calls lie in a list without collisions. -/
theorem mined_cells : ∃ (z : WB W4) (D : List (Call W4)), z.b.n = 4 ∧ z.c = 2 ∧ NC kit4.o.H (zero kit4.o) D ∧ ∀ k < 2,
    let P := (FB kit4).at' z.t; VOk kit4.o P (upH H0 ((FB kit4).h z.t)) (z.x kit4.o P k) (z.vw k) ∧
      callsV ((FB kit4).N z.t).sc (z.x kit4.o P k) (z.vw k) ⊆ D := by
  obtain ⟨c, Z, e, ok, -⟩ := bytes_up.2.1
  have h := up_ok
  simp only [upOk, Bool.and_eq_true, beq_iff_eq] at h
  have m : (2, 4, 2) ∈ (Z.map (·.b)).map fun b => (b.As.length, b.n, b.branch) := by rw [e, h.2]; decide
  obtain ⟨b, mb, eb⟩ := mem_map.1 m
  obtain ⟨z, mz, rfl⟩ := mem_map.1 mb
  have l : z.c = 2 := congrArg (·.1) eb
  exact ⟨z, _, congrArg (·.2.1) eb, l, c.1, fun k lt => let v := (ok.body z mz).1.v k (l ▸ lt); ⟨v.1, v.2.2.1⟩⟩
end LedgerRules.Safe.Demo
#print axioms LedgerRules.Safe.Demo.spend_cell
#print axioms LedgerRules.Safe.Demo.mined_cells
