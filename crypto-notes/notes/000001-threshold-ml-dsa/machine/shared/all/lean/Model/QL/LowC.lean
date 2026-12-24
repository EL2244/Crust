import Model.QL.LowB
import Model.PF2.Low
/-! The classical forger on the algorithm that reads its register is the forger in superposition. -/
namespace E2E.QM.Lq
open Lean.Grind MM Fields Classical Skel Skel.Dist Skel.Prog Skel.Q E2E.PF2 E2E.PF2.Lw
attribute [local irreducible] unifT draws tab iid stS keyLaw matLaw xaLaw
variable {R : HReg} {α : Type}

theorem fullY : Full (univ Y) := ⟨nodup_univ, mem_univ⟩
theorem flat_bud {X Z Q A : Type} [DecidableEq X] {R : Reg X Z} {c : Q → Nat} {L : Prog Q A (X → Z)} (hL : Budget c L 0) {T : QP R Q A α} {n : Nat}
    (h : T.Budget c 0 n) (v : R.V) : Budget c (flat L T v) n := by
  induction T generalizing n v with
  | ret x => exact True.intro
  | ask q k ih => exact ⟨h.1, fun a => ih a (h.2 a) v⟩
  | coin d k ih => exact fun b hb => ih b (h b hb) v
  | meas I k ih => exact fun o _ => ih o (h o) _
  | qry u k ih => exact (hL.bind (m := n) fun g => ih h.2 _).mono (by omega)
theorem liftH2_msg (P : Prog Bytes Y α) : Budget Q2.isMsg (liftH2 P) 0 := by
  induction P with
  | ret x => exact True.intro
  | ask x k ih =>
    simp only [liftH2]
    exact ⟨Nat.le_refl _, fun a => by cases a <;> first | exact ih _ | exact budget_fail _ _⟩
  | coin d k ih => exact fun b _ => ih b
theorem flatT_bud {T : QF R} {m : Nat} (h : T.Budget Q2.isMsg 0 m) : Budget Q2.isMsg (flatT T) m := flat_bud (liftH2_msg _) h _

theorem read2 {τ σ Q' A' : Type} (i : τ → Q2 → Prog Q' A' (A2 × τ)) (j : σ → Q' → Prog Bytes Y (A' × σ)) (t : τ) (s : σ)
    (O O' : Bytes → Y) (h : ∀ x G, Q.pv O G ((i t (.hash x)).via j s) = G ((.y (O' x), t), s)) (P : Prog Bytes Y α)
    (G : (α × τ) × σ → Rat) : Q.pv O G (((liftH2 P).via i t).via j s) = Q.pv O' (fun a => G ((a, t), s)) P := by
  induction P with
  | ret x => rfl
  | ask x k ih => simp only [liftH2, Prog.via, prog_via_bind, pv_bind]; rw [h]; exact ih _
  | coin d k ih => exact E_congr _ ih
theorem liftB_feed (g : List Fq → List Fq) (o : Option (List Fq)) (P : Prog Bytes Y α) : (liftB P).via (feed g) o = P.map fun x => (x, o) := by
  induction P with
  | ret x => rfl
  | ask x k ih => simp only [liftB, Prog.via, feed, Prog.bind, Prog.map] at ih ⊢; exact congrArg (Prog.ask x) (funext ih)
  | coin d k ih => exact congrArg (Prog.coin d) (funext ih)
theorem den_feed (g : List Fq → List Fq) (B : QP R (Bytes ⊕ List Fq) (Y ⊕ List Fq) α) :
    (B.den liftB).via (feed g) none = (B.via (feed g) (fun _ => []) none).den id := by
  unfold QP.den
  rw [prog_via_bind, liftB_feed, Prog.map, prog_bind_assoc]
  exact congrArg _ (funext fun h => (QP.born_via h (feed g) B none R.v0).symm)

section
variable (H : AnaL) (E : Env) (ρ : Rho) (sd : Nat → Nat) (m : Nat → Int) (y : Y) (n : Nat) (t : List Fq)
theorem hash_at (O : Bytes → Y) (s : SC) (o : Option (List Fq)) (x : Bytes) (G) :
    Q.pv O G ((funC H E ρ sd m y n s (.hash x)).via (feed fun _ => t) o) =
      G ((.y (Skel.Q.over ((s.2.1.2.1 ++ s.2.2.1.ov) ++ []) O x), s), o) := by
  obtain ⟨ot, w, p, l⟩ := s
  rw [funC_eq H E ρ sd m y n ot w (p, l) (q := .hash x) id, List.append_nil, over_append]
  cases e : look w.2.1 x <;> cases e' : look p.ov x <;>
    simp only [funW, upH, askH, servedQ, wrapO, askO, privS, liftB, feed, Prog.map, Prog.bind, Prog.via, Skel.Q.over, e, e', Q.pv,
      Option.getD_none, Option.getD_some]
/-- The forger in superposition once all is drawn, with its check. -/
noncomputable def gameK (M : Mat) (T : QF R) : QP R Bytes Y Bool :=
  (((T.via (funC H E ρ sd m y n) (fun s => s.2.1.2.1 ++ s.2.2.1.ov) sC0).bind fun r => .ofProg (endC H E ρ sd m y r)).via
    (feed fun _ => t) (fun _ => []) none).bind fun r => .ofProg (lastC E M t r)
theorem to_gameK (M : Mat) (T : QF R) :
    ((((bodyC H E ρ sd m y n (flatT T)).via (feed fun _ => t) none).bind (lastC E M t)).run (lazy (univ Y)) []).E (fun r => ind r.1) ≤
      val (univ Y) [] (gameK H E ρ sd m y n t M T) := by
  refine run_le_val fullY _ _ _ fun O => le_of_eq' ?_
  have f := flat_two (liftH2 (readAll R.y0 R.pts)) (funC H E ρ sd m y n) (fun s => s.2.1.2.1 ++ s.2.2.1.ov) (feed fun _ => t) (fun _ => []) O
    (fun s o G => by rw [read2 _ _ s o O _ (hash_at H E ρ sd m y n t O s o), Br.pv_read]) T R.v0 sC0 none
  unfold bodyC gameK flatT
  rw [QP.via_bind, QP.bind_assoc, prog_via_bind, prog_bind_assoc, pv_bind, f, ← pv_bind, ← QP.born_bind_ofProg]
  refine congrArg (fun G : QP R Bytes Y Bool => Q.pv O ind (G.born O R.v0)) (congrArg _ (funext fun r => ?_))
  rw [QP.via_ofProg, QP.ofProg_bind]
end
noncomputable def goodQ (H : AnaL) (E : Env) (ρ : Rho) (sd : Nat → Nat) (n : Nat) (t : List Fq) (M : Mat) (T : QF R) : Rat :=
  H.ana.simW.E fun m => (unifT Y).E fun y => val (univ Y) [] (gameK H E ρ sd m y n t M T)
theorem goodQ_nonneg (H E ρ sd n t M) (T : QF R) : 0 ≤ goodQ H E ρ sd n t M T := E_nonneg _ fun _ => E_nonneg _ fun _ => val_nonneg _ _
theorem goodC_le (H : AnaL) (E : Env) (ρ : Rho) (sd : Nat → Nat) (n : Nat) (t : List Fq) (T : QF R) :
    goodC H E ρ sd n t (flatT T) ≤ goodQ H E ρ sd n t (E.xa ρ) T :=
  E_mono _ fun m => E_mono _ fun y => to_gameK H E ρ sd m y n t _ T
theorem succ_val (B : QForger R) : succKLq B = (unifT Sb).E fun sb => matLaw.E fun M => keyLaw.E fun s => val (univ Y) []
    (((B sb M).via (feed fun _ => tOf M s) (fun _ => []) none).bind fun r => .ofProg (solCheck sb M (addL (tOf M s) (r.2.getD [])) r.1)) := by
  unfold succKLq succKL
  refine E_congr _ fun sb => E_congr _ fun M => E_congr _ fun s => ?_
  rw [PK.out_sysH]
  unfold shifted
  rw [den_feed, ← QP.den_bind_ofProg]
  rfl
theorem succ_ixQ (H : AnaL) (n : Nat) (T : Env → QF R) :
    succKLq (koQ H n T) = ixLaw.E fun i => goodQ H i.E i.k.rho i.sd n (tOf i.A i.s) i.A (T i.E) := by
  have h : succKLq (koQ H n T) = (unifT Sb).E fun sb => matLaw.E fun M => keyLaw.E fun s => xaLaw.E fun xa => (draws unifP 0 12).E fun sd =>
      goodQ H (Ix.E ⟨sb, s, sd, M, xa⟩) (Ix.k ⟨sb, s, sd, M, xa⟩).rho sd n (tOf M s) M (T (Ix.E ⟨sb, s, sd, M, xa⟩)) := by
    rw [succ_val]
    refine E_congr _ fun sb => E_congr _ fun M => E_congr _ fun s => ?_
    refine (val_coin _ _ _).trans (E_congr _ fun xa => ?_)
    refine (val_coin _ _ _).trans (E_congr _ fun sd => ?_)
    refine (val_coin _ _ _).trans (E_congr _ fun m => ?_)
    exact val_coin _ _ _
  rw [h, E_ix]
  refine E_congr _ fun sb => ?_
  rw [E_comm]
  refine E_congr _ fun s => ?_
  exact (E_congr _ fun M => E_comm ..).trans (E_comm ..)
end E2E.QM.Lq
