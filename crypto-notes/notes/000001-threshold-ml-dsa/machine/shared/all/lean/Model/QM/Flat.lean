import Model.QM.Bridge
import Model.QM.Outer
import Model.PF2.Gen
/-! Closed games compared under each table, and an algorithm that reads its register classically. -/
namespace Skel.Q
open Skel Skel.Dist Skel.Prog
set_option linter.unusedSectionVars false
variable {X Y α β : Type} [DecidableEq X] {R : Reg X Y} {uY : List Y}

theorem pv_under (h : X → Y) (g : α → Rat) (P : Prog X Y α) : pv h g P = (U.under h P).E g := by
  induction P with
  | ret x => exact (U.under_ret ..).symm
  | ask x k ih => rw [U.under_ask]; exact ih _
  | coin d k ih => rw [U.under_coin]; exact E_congr _ ih
theorem pv_fail (h : X → Y) (g : α → Rat) : pv h g (Prog.fail : Prog X Y α) = 0 := by rw [pv_under, U.under_fail]
theorem ev_start (h : X → Y) (g : α → Rat) (G : QP R X Y α) : ev h g G R.v0 = pv h g (G.born h R.v0) := by
  rw [ev_born, Reg.nrm_v0, Rat.one_mul]
theorem both_cov (hY : Full uY) (G : QP R X Y Bool) (P : Prog X Y Bool) (τ : Table X Y) : ∃ d : Dist (X → Y),
    val uY τ G = d.E (fun h => pv (over τ h) ind (G.born (over τ h) R.v0)) ∧
      (P.run (lazy uY) τ).E (fun r => ind r.1) = d.E fun h => pv (over τ h) ind P := by
  obtain ⟨z1, -, -, -, c1⟩ := exists_cov hY (.ofProg P : QP R X Y Bool) []
  obtain ⟨zs, hn, hp, m, c⟩ := exists_cov hY G z1
  have pc := Br.pcov_born (fun _ => R.y0) _ (c1.mono m) R.v0
  rw [QP.born_ofProg] at pc
  refine ⟨tabs uY R.y0 zs, ?_, Br.run_pv hY R.y0 hn ind P pc τ⟩
  rw [val_eq hY hn hp G c]
  exact E_congr _ fun h => ev_start ..
theorem run_le_val (hY : Full uY) (P : Prog X Y Bool) (G : QP R X Y Bool) (τ : Table X Y)
    (h : ∀ O, pv O ind P ≤ pv O ind (G.born O R.v0)) : (P.run (lazy uY) τ).E (fun r => ind r.1) ≤ val uY τ G := by
  obtain ⟨d, a, b⟩ := both_cov hY G P τ
  rw [a, b]; exact E_mono _ fun _ => h _
theorem val_le_run (hY : Full uY) (G : QP R X Y Bool) (P : Prog X Y Bool) (τ : Table X Y)
    (h : ∀ O, pv O ind (G.born O R.v0) ≤ pv O ind P) : val uY τ G ≤ (P.run (lazy uY) τ).E (fun r => ind r.1) := by
  obtain ⟨d, a, b⟩ := both_cov hY G P τ
  rw [a, b]; exact E_mono _ fun _ => h _

theorem prog_via_bind {Q A Q' A' τ : Type} (i : τ → Q → Prog Q' A' (A × τ)) (T : Prog Q A α) (f : α → Prog Q A β) (t : τ) :
    (T.bind f).via i t = (T.via i t).bind fun r => (f r.1).via i r.2 := by
  induction T generalizing t with
  | ret x => rfl
  | ask q k ih => simp only [Prog.bind, Prog.via, prog_bind_assoc]; exact congrArg _ (funext fun r => ih r.1 r.2)
  | coin d k ih => exact congrArg (Prog.coin d) (funext fun b => ih b t)

section
variable {Q A Q' A' τ σ : Type}
/-- Each call in superposition is made on the table that the program L reads. -/
noncomputable def flat (L : Prog Q A (X → Y)) : QP R Q A α → R.V → Prog Q A α
  | .ret x, _ => .ret x
  | .ask q k, v => .ask q fun a => flat L (k a) v
  | .coin d k, v => .coin d fun b => flat L (k b) v
  | .meas I k, v => .coin (I.law v) fun o => flat L (k o) (R.app (I.M o) v)
  | .qry u k, v => L.bind fun h => flat L k (R.orc (over u h) v)
theorem flat_two (L : Prog Q A (X → Y)) (i : τ → Q → Prog Q' A' (A × τ)) (ov : τ → Table X Y) (j : σ → Q' → Prog X Y (A' × σ))
    (ow : σ → Table X Y) (O : X → Y)
    (hL : ∀ t s G, pv O G ((L.via i t).via j s) = G ((Br.rd R.y0 (over (ov t ++ ow s) O) R.pts, t), s))
    (T : QP R Q A α) (v : R.V) (t : τ) (s : σ) (G : (α × τ) × σ → Rat) :
    pv O G (((flat L T v).via i t).via j s) = pv O G (((T.via i ov t).via j ow s).born O v) := by
  induction T generalizing v t s with
  | ret x => rfl
  | ask q k ih =>
    simp only [flat, Prog.via, QP.via, prog_via_bind, QP.via_bind, QP.via_ofProg, QP.born_ofProg_bind, pv_bind]
    exact congrArg (fun F => pv O F _) (funext fun r => ih _ _ _ _)
  | coin d k ih => exact E_congr _ fun b => ih b v t s
  | meas I k ih => exact E_congr _ fun o => ih o _ t s
  | qry u k ih =>
    have e : R.orc (over u (Br.rd R.y0 (over (ov t ++ ow s) O) R.pts)) v = R.orc (over (u ++ ov t ++ ow s) O) v := funext fun b => by
      have m : R.pt b ∈ R.pts := List.mem_map.2 ⟨b, R.all b, rfl⟩
      have : over u (Br.rd R.y0 (over (ov t ++ ow s) O) R.pts) (R.pt b) = over (u ++ ov t ++ ow s) O (R.pt b) := by
        rw [List.append_assoc, over_append u]
        show (look u _).getD _ = (look u _).getD _
        rw [Br.rd_mem _ _ m]
      simp only [Reg.orc, this]
    simp only [flat, QP.via, QP.born, prog_via_bind, pv_bind]
    rw [hL, e]
    exact ih _ t s
end

section
variable {Msg W1 J I O KQ B F σ : Type} [DecidableEq Y] [DecidableEq Msg] [DecidableEq J] (P : Pubs Msg X Y W1 I B F)
def finR {κ : Type} (r : F × PS Msg Y J σ κ) : Prog X Y Bool := if P.msg r.1 ∈ r.2.1 then .ret false else verP P [] r.1
theorem realWin_run (KR : Sys KQ B) (Bk : Block J I O Y B σ) (n : Nat) (A : Prog (AQ Msg X J I O KQ) (Y ⊕ B) F) :
    P.realWin KR Bk n A = (par KR (vec (P.told Bk) n)).init.E fun ls =>
      (((A.via (P.realImpl KR.step Bk) ([], ls)).bind (finR P)).run (lazy P.uY) P.tbl0).E fun r => ind r.1 := by
  unfold Pubs.realWin
  refine E_congr _ fun ls => ?_
  rw [E_run_bind, ← run_real P KR Bk A ([], ls) P.tbl0]
  refine E_congr _ fun z => ?_
  unfold finR
  split
  · simp only [Prog.run, E_pure, ind_false]
  · exact (verP_nil P _ _).symm
theorem realG_eq (KR : Sys KQ B) (Bk : Block J I O Y B σ) (T : FA R Msg J I O KQ B F) (ls) :
    realG P KR Bk T ls = (T.via (P.realImpl KR.step Bk) (fun _ => []) ([], ls)).bind fun r => .ofProg (finR P r) := by
  unfold realG finR
  refine congrArg _ (funext fun r => ?_)
  split <;> rfl
end

theorem Budget_le {Q A : Type} {c c' : Q → Nat} {cq cq' : Nat} (hc : ∀ q, c q ≤ c' q) (hq : cq ≤ cq') {T : QP R Q A α} {n : Nat}
    (h : T.Budget c' cq' n) : T.Budget c cq n := by
  induction T generalizing n with
  | ret x => trivial
  | ask q k ih => exact ⟨Nat.le_trans (hc q) h.1, fun a => (ih a (h.2 a)).mono (by have := hc q; omega)⟩
  | coin d k ih => exact fun b hb => ih b (h b hb)
  | meas I k ih => exact fun o => ih o (h o)
  | qry u k ih => exact ⟨Nat.le_trans hq h.1, (ih h.2).mono (by omega)⟩
theorem budget_zero {Q A : Type} (P : Prog Q A α) : Prog.Budget (fun _ => 0) P 0 := by
  induction P with
  | ret x => trivial
  | ask q k ih => exact ⟨Nat.le_refl 0, ih⟩
  | coin d k ih => exact fun x _ => ih x

end Skel.Q
