import SpongeKem.CastWalkA
import SpongeKem.CastWalkC0
/-! The replies before the outputs are fixed. -/
namespace E2E.AO
open MM Fields Classical Skel E2E E2E.RO E2E.AK E2E.AX
variable {K : Kem1} {Z : Alt K} (U : Setup) (cap : Caps) (E : Env) (s : RWorld K) (h : Nat) (P : RProc K)
attribute [local irreducible] Par.step Par.lst

theorem tp_runChecks (R : Par) (r x) : tp Z (runChecks R P r x) = runChecks R (tP Z P) r x := by
  unfold runChecks
  rcases R.lst r with _ | ⟨_ | nm, snd, rcv, l⟩
  · rfl
  · rfl
  · exact tpc_ite (tp_checks ..) rfl
theorem like_rfirst (ns cts rc) : LikeR Z (rfirst U cap s h P ns cts rc) (rfirst U cap (tW Z s) h (tP Z P) ns cts rc) := by
  unfold rfirst
  refine Like.bind (tp_keysUp ..) fun u => ?_
  rcases u with _ | ⟨rid, th, pk, rk⟩
  · exact like_rrefuse ..
  refine Like.bind (tp_binds ..) fun b => Like.bind (tp_fetch ..) fun known => ?_
  dsimp only
  generalize e : Par.step (alone (U.par P.hd) P.i) _ _ _ = y
  generalize e' : Par.step (alone (U.par (tP Z P).hd) (tP Z P).i) _ _ _ = y'
  obtain rfl : y' = y := e'.symm.trans e
  obtain ⟨o, t⟩ := y'
  cases o with
  | msg m => exact Like.ret' (by simp only [tW, RWorld.put, List.map_set]; rfl)
  | _ => exact Like.fail
theorem like_rrun (rid x sum rc) : LikeR Z (rrun U cap E s h P rid x sum rc) (rrun U cap E (tW Z s) h (tP Z P) rid x sum rc) := by
  unfold rrun
  refine Like.ite (fun _ => like_still _) fun _ => like_receive U s h P x sum rc fun c th => Like.ite (fun _ => like_rrefuse ..) fun _ =>
    Like.bind (tp_newOm ..) fun ω => Like.bind (tp_innerWord ..) fun wd => Like.bind (tp_runChecks ..) fun ok => ?_
  dsimp only
  generalize e : Par.step (alone (U.par P.hd) P.i) _ _ _ = y
  generalize e' : Par.step (alone (U.par (tP Z P).hd) (tP Z P).i) _ _ _ = y'
  obtain rfl : y' = y := e'.symm.trans e
  obtain ⟨o, t⟩ := y'
  cases o with
  | msg m => exact Like.bind (tp_mkTags ..) fun tg => like_emit U s h { P with th := th, ω := ω, t := t } rid _ _
  | pass o cs first => exact like_rpassed U cap E s h { P with th := th, t := t, cs := some cs, out := o } rid cs first
  | complaint j => exact Like.ret' (congrArg _ (tW_put s h { P with t := t }).symm)
  | _ => exact like_put s h { P with t := t }

end E2E.AO
