import Sylvanite.Spec.Math.Leak.QPrfClaims
import Sylvanite.Proof.Math.Leak.QPrfOuter
import Sylvanite.Proof.Math.Leak.QPrfSearch
import Sylvanite.Proof.Math.Leak.QSecure
/-!
Lemmas for the QROM claims with the leakage of the code: an `OpenedL` adversary, which opens all keys but one, gives a
focused `restL`, and hardness for `T.SL L` carries over to `restL` after `newKeys`.
-/
open ENNReal
namespace Sylvanite.Final.QPrfL
open Model Scheme Bridge Suite Suite.QPrf QPrf Setting Leak
open Quantum hiding hon
open Sylvanite.Comp hiding pure
set_option maxRecDepth 8000
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (L : N.Shows) {T : Setting C N}
  (kept : Kept C N) (κ : T.PrfKit) {M : Reg Bytes} {α : Type}

/-- The adversary makes `u` keys, corrupts all but number `n`, and corrupts no more. -/
def OpenedL (u n : ℕ) (D : (T.qmodel M).Adv Srv (Srv.Ans Shown) α) : Prop :=
  ∃ k, D = opening srv u n k ∧ ∀ m s, Calls (k m s) Srv.wCorrupt 0

theorem OpenedL.focused {u n} {D : (T.qmodel M).Adv Srv (Srv.Ans Shown) α} (h : OpenedL u n D) :
    Focused u n (restL L T D) := by
  obtain ⟨k, rfl, hk⟩ := h
  have e : T.hat (opening srv u n k) = opening srv u n fun m s => T.hat (k m s) := by
    refine (congrArg (Prod.fst <$> ·) (sim_opening (M := T.qmodel M)
      (M' := qrom (TR C N) (T.regI M)) (h := viaStep (Final.apart T.β)) (fun _ => rfl) u n k)).trans ?_
    simp only [opening, map_bind]
    rfl
  intro m hm
  refine ⟨_, (congrArg ((retell T.W).tell m) ((congrArg ((T.SL L).slimRest _ _ _ · _) e).trans
    (slim_opening _ _ _ (by simpa using hm) _))).trans (Retell.tell_corrupts ..), fun s => ?_⟩
  exact Retell.calls_tell _ ((Calls.wrap (calls_slimCall _ Srv.wCorrupt (a := 0) (fun _ _ _ => le_rfl)
    (fun _ _ => le_rfl) (by simp) _) (viaAdv_calls _ _ (hk _ _)) _).map _) _

theorem hard_restL {u} {D : (T.qmodel M).Adv Srv (Srv.Ans Shown) α} (hu : Calls D Srv.wKey u) {E p}
    (h : (T.SL L).Hard D E p) : (typK L T).Hard (newKeys u >>= restL L T D) E p := by
  have : (T.SL L).Hard (slimL L T u (T.hat D)) E p := by
    intro _ _ _ _ _ M' Y
    have := h M' (qviaSim _ T.β.lower ((T.SL L).fronting (T.LL L) (T.XL L) (T.EL L) u Y))
    rwa [ideal_qviaSim, ideal_fronting _ _ _ _ _ (viaAdv_calls _ _ hu)] at this
  rw [← tell_slim]
  intro _ _ _ _ _ M' Y
  exact Retell.hard (S := typK L T) (retell T.W) rfl rfl rfl this M' Y

end Sylvanite.Final.QPrfL
