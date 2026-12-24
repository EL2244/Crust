import Potluck.Levels
import Faest.Proof.LevelsIdle
/-! The theorem `PreHypotheses` of `Potluck/Spec/Levels.lean`. -/
namespace Faest.Levels
open Prog hiding pure bind
open Ctx
variable {C : Ctx} {S : Sig} {α : Type}

/-- The program asks nothing and outputs `a`. -/
def Only (a : α) : Prog S α → Prop
  | .pure b => b = a
  | .unif _ k => ∀ i, Only a (k i)
  | .query _ _ => False

theorem Only.of {a : α} {p : Prog S α} (h : p.AtMost (fun _ => true) 0) (h' : All (· = a) p) : Only a p := by
  induction p with
  | pure b => exact h'
  | unif n k ih => exact fun i => ih i (h i) (h' i)
  | query q k ih => exact absurd h.1 (by decide)

theorem Only.atMost {a : α} {p : Prog S α} (h : Only a p) (c n) : p.AtMost c n := by
  induction p with
  | pure b => trivial
  | unif n k ih => exact fun i => ih i (h i)
  | query q k ih => exact h.elim

theorem Only.simulate {a : α} {p : Prog S α} (h : Only a p) {S' σ} (g : Handler S S' σ) (s) : Only (a, s) (p.simulate g s) := by
  induction p with
  | pure b => exact congrArg (·, s) h
  | unif n k ih => exact fun i => ih i (h i)
  | query q k ih => exact h.elim

theorem Only.all {a : α} {p : Prog S α} (h : Only a p) : All (· = a) p := by
  induction p with
  | pure b => exact h
  | unif n k ih => exact fun i => ih i (h i)
  | query q k ih => exact h.elim

variable {ο : Type} (ro : Query → Prog S C.Ans) (src : C.Mu → C.Chal → Prog S ο)
  (draft : C.Mu → C.Chal → ο → Prog C.O (Single.Draft C × C.Masks)) (pk : PK C.P)

theorem via_run (p : Prog C.O α) (st ms) : (Single.viaRO C p).simulate (Single.simSigner C ro src draft pk) (st, ms) =
    (C.run ro p st).bind fun r => .pure (r.1, r.2, ms) := by
  induction p generalizing st with
  | pure a => rfl
  | unif n k ih => exact congrArg (Prog.unif n) (funext fun i => ih i st)
  | query q k ih =>
    simp only [Single.viaRO, Ctx.run, lift_query, simulate_bind, simulate_query, bind_assoc'] at ih ⊢
    rw [simulate_ask (S := Single.SignerSig C (Single.Token C))]
    simp only [Single.simSigner, bind_eq, pure_eq, bind_assoc', pure_bind', ih]

theorem run_verify' (h : Spoilt C) (msg) :
    All (fun r => r.1 = false ∧ Quiet r.2) (C.run ro (C.verify' pk msg (spoilt C.P)) {}) := by
  simp only [verify', digest, label, h.1, bind_eq, pure_eq, Bool.not_false, ite_true, run_bind]
  have q0 : Quiet ({} : St C) := ⟨rfl, rfl, rfl, fun _ h => nomatch h⟩
  refine (run_hash ro (t := .H20) (by decide) (by decide) _ _ q0).bind fun r hr => ?_
  refine (run_hash ro (t := .Hlbl) (by decide) (by decide) _ _ hr).bind fun r hr => ?_
  refine (run_hash ro (t := .H4) (by decide) (by decide) _ _ hr).bind fun r hr => ?_
  exact ⟨rfl, hr⟩

def Lost (r : Single.Outcome C × Single.SimSt C) : Prop :=
  r.1.won = false ∧ r.1.guesses = [] ∧ r.1.σ = spoilt C.P ∧ Quiet r.2.1 ∧ r.2.2 = []

theorem play_idle (h : Spoilt C) {A : C.PreForger} (hA : ∀ pk, Only ([], (spoilt C.P).toBits) (A pk)) (strong) :
    All Lost ((Single.play C _ strong A pk).simulate (Single.simSigner C ro src draft pk) ({}, [])) := by
  simp only [Single.play, bind_eq, pure_eq, simulate_bind, simulate_pure]
  refine (((hA pk).simulate _ _).simulate _ _).all.bind fun r hr => ?_
  subst hr
  simp only [via_run, Signature.read_toBits, bind_assoc', pure_bind']
  exact (run_verify' ro pk h []).bind fun r hr => ⟨by simp [hr.1], rfl, rfl, hr.2, rfl⟩

theorem gates {s : Single.SimSt C} (h : Quiet s.1) : ∀ q ∈ Single.gateQueries C s, q.tag ≠ .H3 ∧ q.tag ≠ .H5 :=
  fun q hq => h.2.2.2 q (List.mem_filter.1 hq).1

theorem preGeneric_idle {V} (h : Spoilt C) (hV : Above V) {A : C.PreForger}
    (hA : ∀ pk, Only ([], (spoilt C.P).toBits) (A pk)) (m strong t n) : C.PreGeneric V m strong A t n := by
  have b : C.PreBounded A (fun _ => 0) 0 0 := fun pk => ⟨fun _ => (hA pk).atMost .., (hA pk).atMost .., (hA pk).atMost ..⟩
  have sim (strong pk) : All (fun r => Lost r.1) (Single.simRun C strong A pk) :=
    (play_idle _ _ _ pk h hA strong).bind fun r hr => all_any _ fun _ => hr
  refine ⟨hiding_idle hV ?_, ow_idle (Single.tested C strong A) hV h.2.1 h.2.2 (fun pk => ?_) (by unfold Single.inverter; rfl),
    fun _ => Rat.le_trans (inj_idle ?_) (hV.inj _), fun _ _ _ _ => Rat.le_trans (spr_idle (Single.sprAdv_new b)) (hV.spr ..)⟩
  · exact all_any _ fun kp => (play_idle _ _ _ kp.2 h hA strong).bind fun r hr => by
      simp [hr.1, hr.2.1, hr.2.2.2.1.2.2.1, hr.2.2.2.2, Single.collide, (no_candidates (gates hr.2.2.2.1) _).1]
  · exact (all_lift (sim strong pk) _).bind fun r hr => by simp [hr.2.1, hr.2.2.1, (no_candidates (gates hr.2.2.2.1) _).2]
  · exact all_any _ fun kp => (all_lift (sim strong kp.2) _).bind fun r hr => by simp [hr.1]

theorem above_generic : Above C.generic := by
  have N := Rat.le_of_lt (two C.P.lam)
  have i := above_ideal (C := C)
  exact ⟨fun _ => rat_div_nn (Rat.mul_nonneg (by decide +kernel) nn) N, i.mu, i.prp,
    fun _ => rat_div_nn (Rat.add_nonneg nn nn) N,
    fun _ _ => rat_div_nn (Rat.add_nonneg (Rat.add_nonneg (Rat.mul_nonneg (by decide +kernel) nn) nn) (by decide)) N,
    fun _ _ => rat_div_nn nn N⟩

open Thr.Count in
theorem reduction_idle (G : Group) (x : Bits) (pk) : Only ([], x) (G.reduction (fun _ => .pure ([], [x])) pk) := by
  have : Only ([], [x]) (G.simulated pk (.pure (([] : Bits), [x]))) := by
    exact .of (bind0 (deal0 G 0) fun _ => bind0 (vec0 (vec0 (atMost_bits _ _) _) _) fun _ => trivial)
      (all_any _ fun _ => all_any _ fun _ => rfl)
  refine .of (((this.simulate _ _).atMost _ _).map _) ((this.simulate _ _).all.bind fun r hr => ?_)
  subst hr; rfl

end Levels
open Levels

theorem preHypotheses : PreHypotheses := by
  intro s T b C V hV
  have sp : Spoilt C := spoilt_of s rfl
  have ab : Above V := by
    rcases List.mem_cons.1 hV with e | e
    · subst e; exact above_ideal
    · obtain rfl := List.mem_singleton.1 e; exact above_generic
  exact ⟨⟨fun _ => .pure ([], (spoilt C.P).toBits), fun _ => ⟨fun _ => trivial, trivial, trivial⟩,
      preGeneric_idle sp ab fun _ => rfl⟩,
    fun n t f r => ⟨fun _ => .pure ([], [(spoilt C.P).toBits]), fun _ => ⟨fun _ => trivial, trivial, trivial, trivial, trivial, trivial⟩,
      preGeneric_idle sp ab (reduction_idle ⟨C, n, t, f, r⟩ _)⟩⟩

end Faest
