import Model.QM.Alg
namespace Skel.Q
open Skel Skel.Dist Skel.Prog
set_option linter.unusedSectionVars false
variable {Msg X Y W1 J I O KQ B F σ : Type} [DecidableEq X] [DecidableEq Y] [DecidableEq Msg] [DecidableEq J] {R : Reg X Y}
variable (P : Pubs Msg X Y W1 I B F)

def getH (ov τ : Table X Y) (x : X) : Dist (Y × Table X Y) :=
  match look ov x with
  | some y => .pure (y, τ)
  | none => lazy P.uY τ x
def implOut (t : Pubs.Top Msg X Y × Table X Y) :
    AQ Msg X J I O KQ → Prog (Pubs.LQ J I O KQ) (B × Y) ((Y ⊕ B) × (Pubs.Top Msg X Y × Table X Y))
  | .hash x => .coin (getH P t.1.1 t.2 x) fun r => .ret (.inl r.1, (t.1, r.2))
  | .kg q => .ask (.inl q) fun b => .ret (.inr b.1, t)
  | .oth i o => .ask (.inr (i, .oth o)) fun b => .ret (.inr b.1, t)
  | .opn i j m inp => .coin (getH P t.1.1 t.2 (P.muPt m)) fun r =>
      (P.implOpen t.1.1 t.1.2 i j m inp r.1).map fun z => (z.1, (z.2, r.2))

theorem E_askH' {γ : Type} (ov τ : Table X Y) (x : X) (k : Y → Prog X Y γ) (G : γ × Table X Y → Rat) :
    ((Pubs.askH ov x k).run (lazy P.uY) τ).E G = (getH P ov τ x).E fun r => ((k r.1).run (lazy P.uY) r.2).E G := by
  unfold Pubs.askH getH
  cases look ov x with
  | some y => simp only [E_pure]
  | none => simp only [Prog.run, E_bind]

theorem step_out (S : Sys (Pubs.LQ J I O KQ) (B × Y)) (t : Pubs.Top Msg X Y) (ls : S.σ) (τ : Table X Y) (q : AQ Msg X J I O KQ)
    (Φ : (Y ⊕ B) → Pubs.Top Msg X Y → S.σ → Table X Y → Rat) :
    ((P.implKO S (t, ls) q).run (lazy P.uY) τ).E (fun r => Φ r.1.1 r.1.2.1 r.1.2.2 r.2) =
      ((implOut P (t, τ) q).run S.step ls).E fun r => Φ r.1.1 r.1.2.1 r.2 r.1.2.2 := by
  cases q with
  | hash x => simp only [implOut, Pubs.implKO, E_askH', Prog.run, E_bind, E_pure]
  | kg q => simp only [implOut, Pubs.implKO, Prog.run, E_bind, E_pure]
  | oth i o => simp only [implOut, Pubs.implKO, Prog.run, E_bind, E_pure]
  | opn i j m inp => simp only [implOut, Pubs.implKO, E_askH', Prog.run, E_bind, E_pure, E_run_map]

theorem born_out (S : Sys (Pubs.LQ J I O KQ) (B × Y)) (h : X → Y) (T : FA R Msg J I O KQ B F) (v : R.V) (t : Pubs.Top Msg X Y)
    (ls : S.σ) (τ : Table X Y) (G : F → Pubs.Top Msg X Y → S.σ → Table X Y → Rat) :
    (((T.via (P.implKO S) (fun t => t.1.1) (t, ls)).born h v).run (lazy P.uY) τ).E (fun r => G r.1.1 r.1.2.1 r.1.2.2 r.2) =
      (((T.via (implOut P) (fun t => t.1.1) (t, τ)).born h v).run S.step ls).E fun r => G r.1.1 r.1.2.1 r.2 r.1.2.2 := by
  induction T generalizing v t ls τ with
  | ret x => simp only [QP.via, QP.born, Prog.run, E_pure]
  | ask q k ih =>
    simp only [QP.via, QP.born_ofProg_bind, E_run_bind]
    rw [← step_out P S t ls τ q fun a t' ls' τ' =>
      ((((k a).via (implOut P) (fun t => t.1.1) (t', τ')).born h v).run S.step ls').E fun r => G r.1.1 r.1.2.1 r.2 r.1.2.2]
    exact E_congr _ fun r => ih r.1.1 v r.1.2.1 r.1.2.2 r.2
  | coin d k ih => simp only [QP.via, QP.born, Prog.run, E_bind]; exact E_congr _ fun b => ih b v t ls τ
  | meas M k ih => simp only [QP.via, QP.born, Prog.run, E_bind]; exact E_congr _ fun b => ih b _ t ls τ
  | qry u k ih => simp only [QP.via, QP.born]; exact ih _ t ls τ

noncomputable def outerP (τ : Table X Y) (T : FA R Msg J I O KQ B F) :
    Prog (Pubs.LQ J I O KQ) (B × Y) (F × (Pubs.Top Msg X Y × Table X Y)) :=
  .coin ((readAll R.y0 R.pts).run (lazy P.uY) τ) fun r => (T.via (implOut P) (fun t => t.1.1) (([], []), r.2)).born r.1 R.v0
def outWin (fin : F × Pubs.Top Msg X Y → Prog X Y Bool) (z : F × (Pubs.Top Msg X Y × Table X Y)) : Rat :=
  ((fin (z.1, z.2.1)).run (lazy P.uY) z.2.2).Pr (·.1)
theorem outWin_test (fin : F × Pubs.Top Msg X Y → Prog X Y Bool) : Test (outWin P fin) := fun _ =>
  ⟨E_test_nonneg _ (test_ind _), E_test_le_one _ (test_ind _)⟩

theorem outer_at (fin : F × Pubs.Top Msg X Y → Prog X Y Bool) (τ : Table X Y) (T : FA R Msg J I O KQ B F)
    (S : Sys (Pubs.LQ J I O KQ) (B × Y)) (ls : S.σ) :
    val P.uY τ ((runK P S T ls).bind fun r => .ofProg (fin (r.1, r.2.1))) =
      ((outerP P τ T).run S.step ls).E fun r => outWin P fin r.1 := by
  unfold val Pr
  rw [QP.den_bind_ofProg]
  simp only [QP.den, id, outerP, runK, E_run_bind, Prog.run, E_bind]
  exact E_congr _ fun r => born_out P S r.1 T R.v0 ([], []) ls r.2 fun f t _ τ' => outWin P fin (f, (t, τ'))
theorem outer_eq (fin : F × Pubs.Top Msg X Y → Prog X Y Bool) (τ : Table X Y) (T : FA R Msg J I O KQ B F)
    (S : Sys (Pubs.LQ J I O KQ) (B × Y)) :
    S.init.E (fun ls => val P.uY τ ((runK P S T ls).bind fun r => .ofProg (fin (r.1, r.2.1)))) =
      ((outerP P τ T).out S).E (outWin P fin) := by
  simp only [Prog.out, E_map, E_bind]
  exact E_congr _ fun ls => outer_at P fin τ T S ls
def finP (z : F × Pubs.Top Msg X Y) : Prog X Y Bool := if P.msg z.1 ∈ z.2.2 then .ret false else verP P z.2.1 z.1
theorem progG_eq (S : Sys (Pubs.LQ J I O KQ) (B × Y)) (T : FA R Msg J I O KQ B F) (ls : S.σ) :
    progG P S T ls = (runK P S T ls).bind fun r => .ofProg (finP P (r.1, r.2.1)) := by
  unfold progG finP
  refine congrArg _ (funext fun r => ?_)
  split <;> rfl
theorem prog_out (τ : Table X Y) (T : FA R Msg J I O KQ B F) (S : Sys (Pubs.LQ J I O KQ) (B × Y)) :
    S.init.E (fun ls => val P.uY τ (progG P S T ls)) = ((outerP P τ T).out S).E (outWin P (finP P)) := by
  simp only [progG_eq]; exact outer_eq P _ τ T S
theorem verP_nil (τ : Table X Y) (f : F) : ((verP P [] f).run (lazy P.uY) τ).E (fun r => ind r.1) = P.verify τ f := by
  simp only [verP, Pubs.askH, look, Pubs.verify, Prog.run, E_bind, E_pure]
theorem run_real {α : Type} (KR : Sys KQ B) (Bk : Block J I O Y B σ) (A : Prog (AQ Msg X J I O KQ) (Y ⊕ B) α)
    (s : PS Msg Y J σ KR.σ) (τ : Table X Y) (G) :
    ((A.via (P.realImpl KR.step Bk) s).run (lazy P.uY) τ).E (fun r => G (r.1.1, ((r.2, r.1.2.1), r.1.2.2))) =
      (A.run (P.realStep KR Bk) ((τ, s.1), s.2)).E G := by
  induction A generalizing s τ with
  | ret x => simp only [Prog.via, Prog.run, E_pure]
  | ask q k ih =>
    simp only [Prog.via, Prog.run, E_run_bind, E_bind]
    rw [← P.realImpl_eq KR.init KR.step Bk s τ q fun r => ((k r.1).run (P.realStep KR Bk) r.2).E G]
    exact E_congr _ fun r => ih r.1.1 r.1.2 r.2
  | coin d k ih => simp only [Prog.via, Prog.run, E_bind]; exact E_congr _ fun b => ih b s τ
theorem realWin_den (KR : Sys KQ B) (Bk : Block J I O Y B σ) (n : Nat) (T : FA R Msg J I O KQ B F) :
    P.realWin KR Bk n (T.den liftH) = (par KR (vec (P.told Bk) n)).init.E fun ls => val P.uY P.tbl0 (realG P KR Bk T ls) := by
  unfold Pubs.realWin
  refine E_congr _ fun ls => ?_
  have e : realG P KR Bk T ls = (T.via (P.realImpl KR.step Bk) (fun _ => []) ([], ls)).bind fun r =>
      .ofProg (if P.msg r.1 ∈ r.2.1 then .ret false else verP P [] r.1) := by
    unfold realG
    refine congrArg _ (funext fun r => ?_)
    split <;> rfl
  unfold val Pr
  rw [e, QP.den_bind_ofProg]
  simp only [QP.den, id, E_run_bind, E_liftH, QP.born_via]
  refine E_congr _ fun r => ?_
  rw [← run_real P KR Bk (T.born r.1 R.v0) ([], ls) r.2]
  refine E_congr _ fun z => ?_
  split
  · simp only [Prog.run, E_pure, ind_false]
  · exact (verP_nil P _ _).symm

end Skel.Q
