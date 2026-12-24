import AllLive.Proof.Box.Target
/-! # The step to SelfTargetMSIS: the theorem -/
noncomputable section
namespace AllLive.Proof.Steps
open Classical Common Common.Hop Function
open Finset hiding image
open Inner (Call look)
open scoped ENNReal
variable {r : Row} (C : Finset r.Party) (qs : ℕ) (S : Finset r.Party) (B : Inner.Caller r)

theorem toTarget_run (a : Rho × Mat) (t : Vec 6 Fq) : (Inner.toTarget C qs S).run B (a, t) =
    sample (r.othersLaw S) >>= fun x => solverTail C qs B (Inner.begin C a (t - image a.2 (∑ j, x j)) x) := by
  conv_rhs => rw [← aside_upper (sample (r.othersLaw S) >>= fun x => solverTail C qs B (Inner.begin C a (t - image a.2 (∑ j, x j)) x))]
  rw [Layer.run]
  congr 1
  · funext e; exact e.elim
  · dsimp only [Inner.toTarget]
    simp only [Inner.upper, solverTail, Common.via_bind, Common.via_sample, Common.via_map, Common.Hop.via_serve,
      _root_.map_bind, bind_assoc, pure_bind]
    rfl
theorem ofReal_st : ENNReal.ofReal (World.rom.stmsis65 fun a t => (Inner.toTarget C qs S).run B (a, t)) =
    avg (unif (Rho × Mat)) fun a => avg (unif (Vec 6 Fq)) fun t => avg (r.othersLaw S) fun x =>
      lazy (fun _ => unif Out) (solverTail C qs B (Inner.begin C a (t - image a.2 (∑ j, x j)) x) >>= stTail a t)
        (fun _ => none) True := by
  refine (ofReal_pr _).trans ?_
  show ((unif (Rho × Mat)).bind fun a => (unif (Vec 6 Fq)).bind fun t =>
    lazy _ ((Inner.toTarget C qs S).run B (a, t) >>= stTail a t) _) True = _
  rw [PMF.bind_apply]; refine tsum_congr fun a => congrArg _ ?_
  rw [PMF.bind_apply]; refine tsum_congr fun t => congrArg _ ?_
  rw [toTarget_run, LawfulMonad.bind_assoc, lazy_sample_bind, PMF.bind_apply]; rfl
theorem _root_.AllLive.Proof.solves : Solves := by
  intro r C S qs B _ _ _ _
  have h2 := ofReal_st C qs S B
  refine (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1 ?_
  rw [ofReal_keyless]
  refine le_of_le_of_eq ?_ h2.symm
  refine avg_le_avg fun a _ => ?_
  rw [avg_swap, avg_swap (unif (Vec 6 Fq))]
  refine avg_le_avg fun x _ => ?_
  rw [← avg_unif_add (-image a.2 (∑ j, x j))]
  refine avg_le_avg fun t _ => ?_
  rw [← sub_eq_add_neg]
  exact point_le C qs B a t x
end AllLive.Proof.Steps
