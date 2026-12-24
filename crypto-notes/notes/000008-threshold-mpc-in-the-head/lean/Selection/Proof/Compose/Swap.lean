import Selection.Spec.Composition
import Selection.Proof.Threshold.Algebra
/-! The callers and the simulator of the key check commute. -/
namespace Selection.Thr
open Faest
open Faest.Prog hiding pure bind
open Faest.Thr (samples_random samples_bits)
open Protocol
variable {G : Protocol} (B : Box) (rule : Sid G → Duty G) (pk : G.S.PK) (sh : G.Party → G.Tagged) {α : Type}

theorem swap_step (q : BoxCall G) (rec passed) :
    (G.boxCallers B rule pk q rec).simulate (G.boxSimulator B sh) passed =
      ((G.boxSimulator B sh q passed).simulate (G.callers rule pk) rec).bind fun r => .pure ((r.1.1, r.2), r.1.2) := by
  cases q with
  | round1 sid i Q msg known =>
    have fwd (p : Prog G.S.All G.Digest) := simulate_forward' (S := G.BoxApi B) (h := G.boxSimulator B sh)
      (g := fun q => ask (S := G.BoxApi B) (.fn q)) (g' := fun q => ask (S := G.Api) (.fn q)) (s := passed) (fun _ => rfl) p
    simp only [boxCallers, boxSimulator, callers, bind_eq, pure_eq, simulate_bind, simulate_query, simulate_pure, fwd,
      bind_assoc', pure_bind']
    refine congrArg _ (funext fun Y => ?_)
    split <;> rfl
  | check first given =>
    simp only [boxCallers, boxSimulator, bind_eq, pure_eq, simulate_query, simulate_pure]
    split; · rfl
    split <;> rfl
  | presign b sid given =>
    simp only [boxCallers, boxSimulator, bind_eq, pure_eq, simulate_query, simulate_pure]
    split; · rfl
    refine congrArg (Prog.query (S := G.Api) (.presign sid given)) (funext fun r => ?_)
    cases r with
    | none => rfl
    | some blob =>
      simp only [pure_eq, pure_bind', simulate_bind, ((samples_random _).vec _).simulate, simulate_pure, bind_assoc']
  | _ => rfl

theorem swap_run (A : Prog (G.BoxApi B) α) (rec passed) :
    (A.simulate (G.boxCallers B rule pk) rec).simulate (G.boxSimulator B sh) passed =
      ((A.simulate (G.boxSimulator B sh) passed).simulate (G.callers rule pk) rec).bind fun r => .pure ((r.1.1, r.2), r.1.2) := by
  induction A generalizing rec passed with
  | pure a => rfl
  | unif n k ih => exact congrArg (Prog.unif n) (funext fun i => ih i _ _)
  | query q k ih =>
    simp only [simulate_query, simulate_bind, ih]
    rw [swap_step]
    simp only [bind_assoc', pure_bind']

theorem ofBox_behind (A : G.BoxForger B) :
    G.ofBox B (fun pk sh => do pure (← (A pk sh).simulate (G.boxCallers B rule pk) []).1) = G.behind rule (G.ofBox B A) := by
  funext pk
  simp only [ofBox, behind, share_eq, bind_eq, pure_eq, simulate_bind, simulate_pure, swap_run,
    (((samples_random _).vec _).vec _).simulate, bind_assoc', pure_bind']

theorem boxCallers_checks {A : Prog (G.BoxApi B) α} {n} (h : A.AtMost BoxCall.isCheck n) (rec) :
    (A.simulate (G.boxCallers B rule pk) rec).AtMost BoxCall.isCheck n := by
  refine Count.sim1 (fun q s => ?_) h rec
  cases q with
  | round1 =>
    refine Count.bind0 (atMost_lift_zero (S := G.S.All) (g := fun q => ask (S := G.BoxApi B) (.fn q))
      (fun q => Count.query0 (k := .pure) rfl fun _ => trivial) _) fun _ => ?_
    split
    · exact Count.query0 rfl fun _ => trivial
    · trivial
  | _ => exact Count.query1 fun _ => trivial

theorem behind_count {p : Protocol.Call G → Bool} (hp : ∀ q, p (.fn (.other q)) = false) {A : G.Forger} {n} (h : (A pk).AtMost p n) :
    (G.behind rule A pk).AtMost p n := by
  refine (Count.sim1 (fun q s => ?_) h []).map _
  cases q with
  | round1 =>
    refine Count.bind0 ?_ fun _ => ?_
    · rw [Scheme.others, lift_lift]
      refine atMost_lift_zero (fun q => ?_) _
      exact Count.query0 (S := G.Api) (q := .fn (.other q)) (hp q) fun _ => trivial
    split
    · exact Count.query1 fun _ => trivial
    · trivial
  | _ => exact Count.query1 fun _ => trivial

end Selection.Thr
