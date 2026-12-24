import Rime.Estimates.Proof.Costs.Join
import Rime.Estimates.Proof.Sessions.CountShape
import Rime.Estimates.Repair.Proof.Costs.Plan
import Rime.Estimates.Repair.Proof.Costs.Size
import Rime.Estimates.Repair.Proof.MsisShape
import Rime.Estimates.Repair.Proof.ShownShape
import Rime.Estimates.Repair.Proof.Work
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Costs
open Rime.Estimates.Costs
variable [Caps]
open Classical Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Keygen Rime.Estimates.Repair.Bound
variable {I Q α I' Q' α' I'' Q'' α'' D : Type} {R' : Q' → Type}
export Rime.Estimates.Costs (profile_of profile_comp Covered Covered.comp)
theorem spent {π : Route} (key : KeyOwn π) {G : Setting} {T : Signer G} {C' ld r} {cost : T.Req → ℕ}
    (hc : ∀ g a room x l, Law.Calls (fun _ => true) (T.step g a room x l) (cost x))
    {L : Layer (Dealt.Input G) (Dealt.Call.Reply (T := T)) Dealt.Output I' R' α'} {o' c k n₀ v l} (h : Covered L Dealt.Call.isOra o' c n₀)
    (hk : c 1 ≤ k) (one : 1 ≤ k) (e : n₀ ≤ G.W.qOff + v * G.W.qC + l) :
    Spent π C' ld r cost ((π.S.toDealt T C' ld r).comp L) o' (total G k v l) := by
  have u A n (a : Costs (π.width G) C' ld r cost A n) : ((π.S.toDealt T C' ld r).comp L).Own Call.isOra (every o') A (total G k v l n) :=
    fun i => Pass.spends_up (own_comp (key G T C' ld r cost hc A n a) (rate_of h.1 hk one) (by rw [low_every]; exact h.2) i)
      (by unfold total; omega) fun _ _ _ p q => Pass.mine_mono p (by omega)
  exact ⟨u, fun _ _ _ _ fits i A _ _ _ n rd hA a => live_of_own fits i A rd hA (u _ n a)⟩
export Rime.Estimates.Costs (paid_grid paid_sis)
theorem paid_shown (sums : SumsRich) (shown : ShownAided) {ρ : Row} {W : World ρ.n} (C' : PieceSet (Masked.setting ρ W))
    {L : Layer (Key × Mat) (Rest.Sums.Call.Reply (ρ := ρ) (W := W)) (Bytes × Bytes) I' R' α'} {o' c n}
    (h : Covered L Rest.Sums.Call.isOra o' c n) (one : c 1 ≤ 1) :
    Covered ((Shown.toShown C').comp ((Rest.Share.toSums C').comp L)) Dealt.Call.isOra o' (fun k => max (max (c k) 2) 1)
      (2 * 1 + (W.qOff + (3 * Rest.Share.work ρ + 16) * W.qC + n)) := by
  have e := profile_comp (profile_of (Rest.Share.shape ρ W C').1) h.1
  obtain ⟨Inv, Φ, u⟩ := shown ρ W C'
  refine ⟨profile_comp (profile_of (Shown.reads C')) e, aided_comp u (rate_of e (by omega) one_le_two) (fun x r hx => ?_) ?_⟩
  · cases x <;> first | rfl | cases hx
  · exact (low_every o').symm ▸ rich_comp (sums ρ W C') (rate_of h.1 one le_rfl) ((low_every o').symm ▸ h.2)
theorem through_of {π : Route} (kinds : Kinds π) (key : KeyOwn π) (sums : SumsRich) (shown : ShownAided) (st : StepsFlags)
    (ma : MaskedSettles) (ms : MsisFree) : Through π := by
  refine ⟨kinds, st, fun ρ h W C' ld x f _ r => ?_, sizes, needed⟩
  have J : Covered (Rest.Core.Many.toIdeal C') _ _ id 0 := ⟨profile_of (Rest.Core.passing ρ W C').1, boxFree.1 ρ W C'⟩
  have M : Covered (Sess.toMsis (Masked.signer ρ W) C') _ _ (max · 1) _ :=
    ⟨profile_of (Sess.msisShape _ _ C' _ fun g a x y l => (Masked.works ρ W g a x y l).1).1,
      ms _ _ C' _ _ (owes _ _ _) rfl fun g a room => ma ρ W g a room _ 1 (2 * ρ.K + 4) (2 * ρ.K + 6) (20 * ρ.K + 2 * ρ.n + 5)
        (2 * ρ.K + 4 * ρ.n + 7) Masked.all_offer fun y l => by cases y <;> exact st ρ W g a room _ l⟩
  exact ⟨fun _ => spent key (st ρ W) (paid_shown sums shown C' (J.comp (paid_grid ..) le_rfl) le_rfl) le_rfl one_le_two (by simp only [Rest.Core.Many.frame]; omega),
    spent key (st ρ W) (paid_shown sums shown C' (J.comp (paid_sis ..) le_rfl) le_rfl) le_rfl one_le_two (by simp only [Rest.Core.Many.frame]; omega),
    spent key (st ρ W) M le_rfl le_rfl (le_of_eq (by ring))⟩
end Rime.Estimates.Repair.Costs
