import Model.Lighter.LowA
/-! The hops in a row, for one key and one matrix. -/
set_option exponentiation.threshold 5000
set_option maxHeartbeats 40000
namespace Lighter.Layer
open Skel Sig E2E Classical
open Skel.Dist Skel.Prog
variable {K : Layer} {sb : Ball} {A : Mat}
attribute [local irreducible] unifNat draws prodF sumTo unif
/-- The simulation draws the first answer of Key and y, and then runs T on two wrappers. -/
theorem winSim_eq (H : Sims) (ζ : Int) (t : Vq) (sd : Nat → Nat) (T : Prog CallS AnsS Sol) :
    K.winSim sb A H ζ t sd (K.lowP sb A T) = H.simW.E fun m => (unif (MM.univ Y)).E fun y =>
      (T.run (wrap (K.serveS sb A (.key sd (fun _ => 0) m) y) (wrap (K.serve sb A sd (fun _ => 0) (K.simLaws sb A H t)) (lazy (MM.univ Y))))
        (.init, ⟨[], [], 1, 0, fun _ => .done⟩, [])).E fun r =>
        ((K.check ζ sb A (fun i => t i + r.1.sh i) r.1).run (lazy (MM.univ Y)) r.2.2.2).E fun u => ind u.1 := by
  unfold winSim Pr Prog.out sysH
  simp only [E_map, E_bind, E_pure, id, E_run_bind, E_run_map]
  refine (E_run_via (K.serve sb A sd (fun _ => 0) (K.simLaws sb A H t)) (lazy (MM.univ Y)) (K.lowP sb A T) (.init .done) []
    fun r => ((K.check ζ sb A (fun i => t i + r.1.sh i) r.1).run (lazy (MM.univ Y)) r.2.2).E fun u => ind u.1).trans ?_
  simp only [lowP, toLow, run, E_bind, wrap, serve, stepR, Flat.init, if_true, E_map, E_pure, simLaws, E_run_map]
  refine E_congr _ fun m => E_congr _ fun y => ?_
  exact E_run_via (K.serveS sb A (.key sd (fun _ => 0) m) y) (wrap (K.serve sb A sd (fun _ => 0) (K.simLaws sb A H t)) (lazy (MM.univ Y))) T .init
    (⟨[], [], 1, 0, fun _ => .done⟩, []) fun r => ((K.check ζ sb A (fun i => t i + r.1.sh i) r.1).run (lazy (MM.univ Y)) r.2.2.2).E fun u => ind u.1
end Lighter.Layer
