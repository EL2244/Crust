import SpongeKem.CastWalk
/-! Round 1, the draws, and the parts of a reply that are free of the world. -/
namespace E2E.AO
open MM Fields Classical Skel E2E E2E.RO E2E.AK E2E.AX
variable {K : Kem1} {Z : Alt K} {α β : Type} (U : Setup) (cap : Caps)

theorem tpc_ite {c : Prop} {i i' : Decidable c} {a b : BP K α} {a' b'} (h1 : tp Z a = a') (h2 : tp Z b = b') :
    tp Z (@ite _ c i a b) = @ite _ c i' a' b' := by
  by_cases e : c
  · rw [if_pos e, if_pos e]; exact h1
  · rw [if_neg e, if_neg e]; exact h2
theorem tpc_bind {T : BP K α} {T'} {k : α → BP K β} {k'} (h : tp Z T = T') (hk : ∀ x, tp Z (k x) = k' x) : tp Z (T.bind k) = T'.bind k' := by
  rw [tp_bind, h]; exact congrArg _ (funext hk)
theorem tpc_map {T : BP K α} {T'} (f : α → β) (h : tp Z T = T') : tp Z (T.map f) = T'.map f := by rw [tp_map, h]
theorem tp_keysUp (s : RWorld K) (P : RProc K) (ns cts rc) :
    tp Z (keysUp U cap s P ns cts rc) = keysUp U cap (tW Z s) (tP Z P) ns cts rc := by
  unfold keysUp
  refine tpc_bind (tp_each (fun _ => rfl) _) fun _ => tpc_bind (tp_getBig _) fun _ => tpc_ite rfl (tpc_bind (tp_hashP _) fun _ =>
    tpc_ite tp_fail (tpc_bind (tp_hashP _) fun _ => tpc_bind (tp_hashP _) fun _ => tpc_bind (tp_each (fun _ => ?_) _) fun _ =>
      tpc_map _ (tp_each (fun _ => tpc_map _ (tp_getH _)) _)))
  exact tpc_bind (tp_getH _) fun _ => tpc_map _ (tp_getH _)
theorem tp_binds (P : RProc K) (rid th rk) : tp Z (binds U P rid th rk) = binds U (tP Z P) rid th rk := by
  unfold binds
  exact tpc_bind (tp_each (fun _ => tp_getH _) _) fun _ => tpc_bind (tp_each (fun _ => tpc_map _ (tp_getBig _)) _) fun _ =>
    tpc_map _ (tp_each (fun _ => tpc_map _ (tp_getBig _)) _)
theorem tp_newOm (P : RProc K) (rid th r wd) : tp Z (newOm P rid th r wd) = newOm (tP Z P) rid th r wd := by
  unfold newOm
  refine tpc_ite (tpc_bind (tp_getH _) fun _ => tpc_map _ (tp_getBig _)) ?_
  cases wd <;> first | rfl | exact tpc_ite (tpc_map _ (tp_each (fun _ => tp_getBig _) _)) rfl
theorem tp_innerWord (R : Par) (P : RProc K) (rid r wd) : tp Z (innerWord R P rid r wd) = innerWord R (tP Z P) rid r wd := by
  cases wd <;> first | rfl | exact tpc_ite (tpc_map _ (tp_getBig _)) rfl
theorem like_rhello (s : RWorld K) (p hd name per seed) : LikeR Z (rhello U s p hd name per seed) (rhello U (tW Z s) p hd name per seed) := by
  unfold rhello
  refine Like.bind (tp_getEk _) fun _ => Like.bind (tp_getH _) fun _ => Like.bind (tp_getH _) fun _ => Like.bind (tp_getH _) fun _ =>
    Like.bind (tp_each (fun j => tpc_map _ (tpc_ite ?_ (tp_getCt _))) _) fun _ => Like.map (tp_getBig _) fun _ => ?_
  · rw [show (tW Z s).eks = s.eks from rfl]
    cases s.eks (partyAt hd j) with
    | none => exact tp_fail
    | some e => exact tp_getCt _
  · simp only [tW, List.map_append]; rfl

end E2E.AO
