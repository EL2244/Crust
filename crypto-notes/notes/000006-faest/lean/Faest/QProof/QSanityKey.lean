import Faest.QProof.Concrete
/-! Key search in the quantum game. -/
namespace Faest
open Prog Ctx

theorem lift_noTree {C : Ctx} {d} {B : QProg C.TreeSig C.P.M d Bool} (h : B.AtMost C.isTree (fun _ => false) 0) :
    B.lift C.treeReal = B.lift C.treeIdeal := by
  induction B with
  | pure a => rfl
  | unif n k ih => exact congrArg _ (funext fun i => ih i (h i))
  | query q k ih =>
    cases q with
    | ro q => exact congrArg _ (funext fun r => ih r (h r))
    | tree mu δ => exact absurd h.1 (by decide)
  | gate U hU k ih => exact congrArg _ (ih h)
  | measure b k ih => exact congrArg _ (funext fun i => ih i (h i))
  | qquery x put hk k ih => exact congrArg _ (ih (((QProg.atMost_qquery.1 h).2).mono (by split <;> decide)))

theorem gap_self {p : Rat} (h : 0 ≤ p) : max 0 (p - (1 + 1 / 2 ^ 10) * p) = 0 := by grind

/-- The bound of `QEufCma` without signatures, for advantage zero against the tree and `2^-14` against A1 and A3. -/
def keyOmega (C : Ctx) : Rat :=
  ccOmega C rtUp (fun _ => 2 ^ 32) 0 .tree (1 / 2 ^ 10) 1 0 (1 / 2 ^ 14)
    (ccE false C (fun _ => 2 ^ 32) 0 + if C.P.em then (1 / 2 ^ 14 : Rat) else C.qEpsAmb rtUp (fun _ => 2 ^ 32) 0)

theorem key_num (s T b) : let C := faest s T b
    C.qEpsColl rtUp (fun _ => 2 ^ 32) 0 +
      (keyOmega C + 2 * ((2 ^ 32 : Nat) : Rat) * rtUp ((0 : Nat) / 2 ^ C.P.lam) * 1) ^ 2 ≤ 9 / 10 := by
  show let C := faest s (tab0 _) false
    C.qEpsColl rtUp (fun _ => 2 ^ 32) 0 +
      (keyOmega C + 2 * ((2 ^ 32 : Nat) : Rat) * rtUp ((0 : Nat) / 2 ^ C.P.lam) * 1) ^ 2 ≤ 9 / 10
  clear T; cases s <;> decide +kernel

theorem qKeySearch : QKeySearch := fun s T b hT => by
  obtain ⟨A, q, hA, hq, hw, _⟩ := winnable s T b false hT
  have e := qExtends (faest s T b) A q 0
  have f := (signFails s T b).2.1
  have num := key_num s T b
  have hC := faest_OK s T b hT
  have h0 : (0 : Rat) ≤ 1 / 2 ^ 10 := by decide +kernel
  have hρ := qRho_lt s T b h0 (by decide +kernel)
  generalize faest s T b = C at *
  generalize (⟨1, fun pk => .ofProg (A pk)⟩ : C.QForger) = B at e
  have hB : C.QBounded B (fun _ => 2 ^ 32) 0 := fun pk => ⟨fun t => ((e.2.2 hA pk).1 t).mono (hq t), (e.2.2 hA pk).2⟩
  have win : 9 / 10 < C.advQEUF B := by
    have : ((1 : Rat) / 2) ^ 4096 < 1 / 10 := by decide +kernel
    rw [e.1]
    generalize ((1 : Rat) / 2) ^ 4096 = x at *
    generalize (1 - C.pAdm) ^ 2 ^ 32 = y at *
    grind
  have hF := qbnd_famRand hB
  have tree : C.advQTree (1 / 2 ^ 10) (C.qTreeAdv (C.famRand B) C.finEuf) = 0 := by
    unfold advQTree
    rw [lift_noTree (qTreeAdv_trees hF)]
    exact gap_self (probQROM_nonneg _)
  refine ⟨B, hB, win, tree, Classical.byContradiction fun h => ?_⟩
  have w := cc_omega (mode := .tree) (a₂ := 0) hC hF rtUp_root h0 hρ (qHypotheses.2 C).1 (nomatch ·)
    ⟨by show _ ≤ _; rw [tree]; exact Rat.le_refl, Rat.not_lt.1 fun x => h (.inl x)⟩
    (cc_epsEuf hC hF fun em => Rat.not_lt.1 fun x => h (.inr ⟨em, x⟩))
  have t := EK_tri (C := C) (e := C.qEpsColl rtUp (fun _ => 2 ^ 32) 0)
    (f := fun k pk => probQROM (C.qEufWith (bits _) B k pk)) fun k pk =>
      ⟨_, hop_coll hC hB rtUp_root (bits _) (fun _ => trivial) k pk,
        hop_h3 hC (hB.bnd pk) rtUp_root (qrepeats_of_bounded hB pk) (noH3_finEuf pk) (setFin_finEuf pk) k pk⟩
  have r := t.finish (y := 1) (EK_nn _) w.1 w.2 (zeta_nn rtUp_root _ Rat.natCast_nonneg _) (by decide)
    (Rat.le_trans (expect_le _ fun _ => (qProbRange _ _ _).2) (by decide +kernel))
  have e' : C.advQEUF B = EK C fun k pk => probQROM (C.qEufWith (bits _) B k pk) := hk_keyGen _
  rw [e'] at win
  exact Rat.not_le.2 win (Rat.le_trans (Rat.sub_right_le_iff_le_add.1 r) (by rw [Rat.add_comm]; exact num))

end Faest
