import Signer.Complex
import Quant.Real.Embed
/-! The model with complex amplitudes agrees with the rational one, and its matrices multiply as complex numbers. -/
namespace MlDsa.Signer
open Skel Skel.Q Skel.QL Classical Lean.Grind
open Problems (Y)
open Sig.Real (ofRat)

section
variable {X Q A α σ : Type} {R : Reg X Y}
theorem plain_complex (T : QP R Q A α) : Quant.PlainC (toComplex T) ↔ Quant.Plain T := by
  induction T with
  | ret x => exact Iff.rfl
  | ask q k ih => exact forall_congr' ih
  | coin d k ih => exact forall_congr' ih
  | meas I k ih => exact forall_congr' ih
  | qry u k ih => exact and_congr_right fun _ => ih
theorem budget_complex (T : QP R Q A α) (c : Q → Nat) (cq n : Nat) : (toComplex T).Budget c cq n ↔ T.Budget c cq n := by
  induction T generalizing n with
  | ret x => exact Iff.rfl
  | ask q k ih => exact and_congr_right fun _ => forall_congr' fun a => ih a _
  | coin d k ih => exact forall_congr' fun b => imp_congr_right fun _ => ih b _
  | meas I k ih => exact forall_congr' fun o => ih o _
  | qry u k ih => exact and_congr_right fun _ => ih _
theorem run_complex [DecidableEq X] (h : X → Y) (st : Step σ Q A) (g : α × σ → Rat) (T : QP R Q A α) (v : VR R) (s : σ) :
    (toComplex T).run h st g (v, fun _ => 0) s = (toReal T).run h st g v s := by
  have z : ∀ M, appR R M (fun _ => 0) = fun _ => 0 := fun M => funext fun b => (rsum_congr fun _ _ => by grind).trans (rsum_zero _)
  induction T generalizing v s with
  | ret x =>
    have : nrmR R (fun _ => 0) = 0 := (rsum_congr fun _ _ => by grind).trans (rsum_zero _)
    simp only [toComplex, toReal, CP.run, RP.run, nrmC, this]; grind
  | ask q k ih => simp only [toComplex, toReal, CP.run, RP.run, ih]
  | coin d k ih => simp only [toComplex, toReal, CP.run, RP.run, ih]
  | meas I k ih => simp only [toComplex, toReal, CP.run, RP.run, appC_real, z, ih]
  | qry u k ih => exact ih _ s
theorem app_unit (v : VR R) : appR R (unit R) v = v := funext fun b => by
  have : ∀ u : List R.B, u.Nodup → rsum u (fun c => unit R b c * v c) = if b ∈ u then v b else 0 := fun u hu => by
    induction u with
    | nil => rfl
    | cons c u ih =>
      rw [List.nodup_cons] at hu
      rw [rsum, ih hu.2]
      unfold unit
      by_cases e : b = c
      · subst e; rw [if_pos rfl, if_neg hu.1, if_pos (List.mem_cons_self ..)]; grind
      · rw [if_neg e]; simp only [List.mem_cons, e, false_or]; grind
  exact (this _ R.nodup).trans (if_pos (R.all b))
theorem phase (v : VC R) : let i := appC (fun _ _ => 0) (unit R)
    i (i v) = (fun b => - v.1 b, fun b => - v.2 b) ∧ nrmC (i v) = nrmC v := by
  have z : ∀ w b, appR R (fun _ _ => 0) w b = 0 := fun w b => (rsum_congr fun _ _ => by grind).trans (rsum_zero _)
  have e : ∀ v : VC R, appC (fun _ _ => 0) (unit R) v = (fun b => - v.2 b, v.1) := fun v =>
    Prod.ext (funext fun b => by simp only [appC, z, app_unit]; grind) (funext fun b => by simp only [appC, z, app_unit]; grind)
  have n : nrmR R (fun b => - v.2 b) = nrmR R v.2 := rsum_congr fun _ _ => by grind
  simp only [e, nrmC, n]
  grind
end

theorem odds_complex {X : Type} (run : X → Exec) (strong : Bool) (x : X) {G : Reg XQ Y} (A : QP G (Cmd × X) Ans Forgery) :
    Amplitudes.oddsC (fun w c => step (run c.2) w c.1) {} (won strong) (fun U => (lift U).mapQ (·, x)) (toComplex A) =
      ofRat (succ run strong (A.den fun U => (lift U).mapQ (·, x))) := by
  have m : ∀ {α : Type} (w : World) (U : Orc α), ((lift U).mapQ (·, x)).via (fun w c => step (run c.2) w c.1) w = U.map (·, w) :=
    fun w U => by
      induction U with
      | ret a => rfl
      | ask p k ih =>
        rw [lift, Prog.mapQ, Prog.via]
        exact congrArg (Prog.ask p) (funext ih)
      | coin d k ih => exact congrArg (Prog.coin d) (funext ih)
  have e : ∀ l : List XQ, (∀ p ∈ G.pts, p ∈ l) → ∀ O, pv O ind (((((lift (readAll G.y0 l)).mapQ (·, x)).bind fun h => A.born h G.v0).via
      (fun w c => step (run c.2) w c.1) {}).bind fun r => won strong r.1 r.2) =
      pv O ind (((A.born O G.v0).via (fun w c => step (run c.2) w c.1) {}).bind fun r => won strong r.1 r.2) := fun l hl O => by
    rw [Quant.pvia_bind, m, prog_bind_assoc, pv_bind, Prog.map, pv_bind, Br.pv_read]
    exact congrArg (fun P : Prog (Cmd × X) Ans Forgery => pv O ind ((P.via _ _).bind _)) (Br.born_congr (fun p hp => Br.rd_mem _ _ (hl p hp)) A _)
  have a := e G.pts fun _ h => h
  have b := e (G.pts ++ G.pts) fun _ h => List.mem_append_left _ h
  have c : succ run strong (A.den fun U => (lift U).mapQ (·, x)) =
      succ run strong (((lift (readAll G.y0 (G.pts ++ G.pts))).mapQ (·, x)).bind fun h => A.born h G.v0) :=
    Rat.le_antisymm (Join.V_le fun O => le_of_eq' ((a O).trans (b O).symm)) (Join.V_le fun O => le_of_eq' ((b O).trans (a O).symm))
  rw [c, succ, Amplitudes.Games.wins_odds]
  refine Eq.trans ?_ (congrArg ofRat (Amplitudes.rep _ _ _ fun _ => _)).symm
  simp only [Amplitudes.oddsC, Ctx.val, Amplitudes.ctx, Dist.E_pure, Prog.E_run_bind, run_complex, run_toReal, Reg.nrm_v0, Rat.one_mul, ER_up]
end MlDsa.Signer
