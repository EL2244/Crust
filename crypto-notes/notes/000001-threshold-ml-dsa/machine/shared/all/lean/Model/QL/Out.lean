import Model.QL.OutC
import Model.QL.OutD
/-! With fresh values at the points of all phases, H is apart from the functionality. -/
namespace E2E.QM.Out
open MM Fields Classical Skel Skel.Q Skel.Dist Skel.Prog E2E.PF2
open Lighter (CallS AnsS StS Vq)

section
variable {X Z Q B Q' B' Q'' B'' τ σ υ α : Type} [DecidableEq X] {R : Reg X Z}
theorem flat_three (L : Prog Q B (X → Z)) (i : τ → Q → Prog Q' B' (B × τ)) (ov : τ → Table X Z) (j : σ → Q' → Prog Q'' B'' (B' × σ))
    (l : υ → Q'' → Prog X Z (B'' × υ)) (ow : υ → Table X Z) (O : X → Z)
    (hL : ∀ t s u G, Skel.Q.pv O G (((L.via i t).via j s).via l u) = G (((Br.rd R.y0 (Skel.Q.over (ov t ++ ow u) O) R.pts, t), s), u))
    (T : QP R Q B α) (v : R.V) (t : τ) (s : σ) (u : υ) (G : ((α × τ) × σ) × υ → Rat) :
    Skel.Q.pv O G ((((flat L T v).via i t).via j s).via l u) = Skel.Q.pv O G ((((T.via i ov t).via j (fun _ => []) s).via l ow u).born O v) := by
  induction T generalizing v t s u with
  | ret x => rfl
  | ask q k ih =>
    simp only [flat, Prog.via, QP.via, prog_via_bind, QP.via_bind, QP.via_ofProg, QP.born_ofProg_bind, pv_bind]
    exact congrArg (fun F => Skel.Q.pv O F _) (funext fun r => ih _ _ _ _ _)
  | coin d k ih => exact E_congr _ fun b => ih b v t s u
  | meas I k ih => exact E_congr _ fun o => ih o _ t s u
  | qry w k ih =>
    have e : R.orc (Skel.Q.over w (Br.rd R.y0 (Skel.Q.over (ov t ++ ow u) O) R.pts)) v = R.orc (Skel.Q.over (w ++ ov t ++ [] ++ ow u) O) v := funext fun b => by
      have m : R.pt b ∈ R.pts := List.mem_map.2 ⟨b, R.all b, rfl⟩
      have : Skel.Q.over w (Br.rd R.y0 (Skel.Q.over (ov t ++ ow u) O) R.pts) (R.pt b) = Skel.Q.over (w ++ ov t ++ [] ++ ow u) O (R.pt b) := by
        rw [List.append_nil, List.append_assoc, over_append w]
        show (look w _).getD _ = (look w _).getD _
        rw [Br.rd_mem _ _ m]
      simp only [Reg.orc, this]
    simp only [flat, QP.via, QP.born, prog_via_bind, pv_bind]
    rw [hL, e]
    exact ih _ t s u
end
theorem read_three {τ σ υ Q' B' Q'' B'' α : Type} (i : τ → Q2 → Prog Q' B' (A2 × τ)) (j : σ → Q' → Prog Q'' B'' (B' × σ))
    (l : υ → Q'' → Prog Bytes Y (B'' × υ)) (t : τ) (s : σ) (u : υ) (O O' : Bytes → Y)
    (h : ∀ x G, Skel.Q.pv O G (((i t (.hash x)).via j s).via l u) = G (((.y (O' x), t), s), u)) (P : Prog Bytes Y α)
    (G : ((α × τ) × σ) × υ → Rat) : Skel.Q.pv O G ((((liftH2 P).via i t).via j s).via l u) = Skel.Q.pv O' (fun a => G (((a, t), s), u)) P := by
  induction P with
  | ret x => rfl
  | ask x k ih => simp only [liftH2, Prog.via, prog_via_bind, pv_bind]; rw [h]; exact ih _
  | coin d k ih => exact E_congr _ ih
theorem hash_three (M : Mat) (ρ : Rho) (tt : List Fq) (n : Nat) (sb : Lighter.Ball) (A : Mat) (k : Lighter.Key) (t : SW) (s : StS) (u : Tb)
    (O : Bytes → Y) (x : Bytes) (G) : Skel.Q.pv O G (((funW M ρ tt n t (.hash x)).via (implF sb A k) s).via ((reOf A).stop (univ Y)) u) =
      G (((.y (Skel.Q.over (t.2.1 ++ u) O x), t), s), u) := by
  cases e : look t.2.1 x with
  | some y => simp only [funW, e, Prog.via, Skel.Q.pv, Skel.Q.over, look_append, Option.some_or, Option.getD_some]
  | none =>
    cases e' : look u x <;>
      simp only [funW, e, e', askH, upH, upR, implF, Re.stop, Pubs.askH, Prog.map, Prog.bind, Prog.via, Skel.Q.pv, Skel.Q.over, look_append,
        Option.none_or, Option.getD_some, Option.getD_none]
end E2E.QM.Out
namespace E2E.QM
open MM Fields Classical Skel Skel.Q Skel.Dist Skel.Prog E2E.PF2 Out

theorem outq : StOut := fun R E k w n T => by
  have s := Out.sim (sb := E.sib) (A := cutA (E.xa k.rho)) (k := keyC k w) (advW E k.rho (tOf (E.xa k.rho) k.s) n (flatT T))
  have et : vq ((tOf (E.xa k.rho) k.s).getD · 0) = KL.abar (cutA (E.xa k.rho)) (keyC k w).s := LF.vq_tOf _ _
  unfold winO outer
  rw [et]
  refine Rat.le_trans (val_le_run ⟨nodup_univ, mem_univ⟩ _ ((((advW E k.rho (tOf (E.xa k.rho) k.s) n (flatT T)).via
      (implF E.sib (cutA (E.xa k.rho)) (keyC k w)) stS0).bind fun r =>
        payF E.sib (cutA (E.xa k.rho)) (KL.abar (cutA (E.xa k.rho)) (keyC k w).s) r.1 r.2.low.used).via
      ((reOf (cutA (E.xa k.rho))).stop (univ Y)) [] |>.map Prod.fst) [] fun O => le_of_eq' ?_) (Rat.le_trans (le_of_eq' (E_run_map ..)) s)
  have f := flat_three (liftH2 (readAll R.y0 R.pts)) (funW (E.xa k.rho) k.rho (tOf (E.xa k.rho) k.s) n) (·.2.1)
    (implF E.sib (cutA (E.xa k.rho)) (keyC k w)) ((reOf (cutA (E.xa k.rho))).stop (univ Y)) id O (fun t s u G => by
      rw [read_three _ _ _ t s u O (Skel.Q.over (t.2.1 ++ u) O) (hash_three _ _ _ _ _ _ _ t s u O), Br.pv_read]; rfl) T R.v0 sW0 stS0 []
  unfold Re.stopG gameRQ advWQ advW flatT QP.map Prog.map
  rw [QP.via_bind, QP.bind_assoc, QP.via_bind, QP.via_bind, QP.bind_assoc, prog_via_bind, prog_bind_assoc, prog_via_bind, prog_via_bind,
    prog_bind_assoc, pv_bind, f,
    ← pv_bind, ← QP.born_bind_ofProg]
  refine congrArg (fun G : QP R Bytes Y Bool => Skel.Q.pv O ind (G.born O R.v0)) (congrArg _ (funext fun r => ?_))
  simp only [QP.via_ofProg, QP.ofProg_bind]
  rfl
theorem outBud : StOutBud := Out.bud

end E2E.QM
