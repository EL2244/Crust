import Rime.Proof.Identity.Game.AwayHedged
import Rime.Proof.Identity.Game.AwaySame
import Rime.Proof.Identity.Game.Top
import Rime.Proof.OtherGroups.Top
open Common.Hop
noncomputable section
namespace Rime.Model.OtherGroups.Identity
open Classical Function Shared.Games Shared.GamesRime Common Rime.Tool Rime.Bound Rime.Keygen
variable {ρ : Row} {W : World ρ.n} {n m : ℕ}

section
variable {c : Call (signer ρ W) → Bool}
theorem macR_calls {d : ℕ} (hd : ∀ j x, (c (.away j x)).toNat ≤ d) (j : Fin ρ.n) (p : Description (setting ρ W)) (V pub : Dig) (i : ℕ)
    (secret : Bytes) : Law.Calls (onBelow c) (macR (W := W) j p V pub i secret) d :=
  fun _ _ => show _ ∧ _ from ⟨hd .., fun _ => trivial⟩
theorem openedR_calls {a d : ℕ} (ha : ∀ z, (c (.ora z)).toNat ≤ a) (hd : ∀ j x, (c (.away j x)).toNat ≤ d) (j p i r) :
    Law.Calls (onBelow c) (openedR (W := W) j p i r).run (a * (132 * (setting ρ W).width + 8) + 2 * d) := by
  refine Law.calls_mono (calls_optionBind (own_calls (cost_check p r) ha) fun _ => calls_optionBind (own_calls (cost_H _) ha) fun _ =>
    calls_optionBind (calls_call _ (hd ..)) fun _ => calls_optionBind (macR_calls hd _ _ _ _ _ _) fun _ =>
      calls_ite (calls_optionBind (m := 0) (own_calls (cost_load ..) ha) fun _ => trivial) trivial) (le_of_eq ?_)
  ring
end
theorem homeR_own (y : Ask ρ W) (u) (hy : ¬ y.isLeft) :
    Law.Calls (onBelow Call.isOra) ((homeR W).host y u) (work (setting ρ W) (Share.work ρ)) := by
  rcases y with z | y | ⟨j, p, i, r⟩ | ⟨j, y⟩
  · exact absurd rfl hy
  · exact Law.calls_map.2 (Law.calls_mono (passed_calls (fun _ => rfl) call_ora (Small.down_quiet y _)) (Nat.zero_le _))
  · refine calls_ite (Law.calls_map.2 (Law.calls_mono (openedR_calls (a := 1) (d := 0) (fun _ => le_rfl) (fun _ _ => le_rfl) ..) ?_))
      trivial
    unfold work; nlinarith [Nat.zero_le (setting ρ W).width]
  · exact Law.calls_map.2 (Law.calls_mono (own_calls (a := 1) (side_spent ..) fun _ => le_rfl) (by unfold work; omega))
theorem homeR_sends (y : Ask ρ W) (u) :
    Law.Calls (onBelow (!Call.isOra ·)) ((homeR W).host y u) (2 * (!y.isLeft).toNat) := by
  rcases y with z | y | ⟨j, p, i, r⟩ | ⟨j, y⟩
  · exact ⟨le_rfl, fun _ => trivial⟩
  · exact Law.calls_map.2 (Law.calls_mono (passed_calls (c' := (!·.isLeft)) (fun _ => rfl) (fun y => by rw [call_ora]; rfl)
      (Small.relay_calls _ 2 (fun _ => le_rfl) (fun _ _ => rfl) y _)) (by simp))
  · exact calls_ite (Law.calls_map.2 (Law.calls_mono (openedR_calls (a := 0) (d := 1) (fun _ => le_rfl) (fun _ _ => le_rfl) ..)
      (by simp))) trivial
  · exact Law.calls_map.2 (Law.calls_mono (own_calls (a := 0) (side_spent ..) fun _ => le_rfl) (by simp))
theorem homeR_passes {A : Player W} {v : Gains} {N} (b : v.Bounds Sum.isLeft A) (c : Sends Sum.isLeft A N) :
    (v.under id (calls (setting ρ W) (Share.work ρ) N)).Bounds Call.isOra ((homeR W).run A) ∧
      Sends Call.isOra ((homeR W).run A) (2 * N) := by
  refine ⟨(tools.passes _ _ _ _ _ _ _ _ (homeR W) Sum.isLeft Call.isOra id ?_).1 ⟨⟨fun _ => none, none, .first, .empty⟩⟩ A v _
    ((tools.owns _ _ _ _ _ _ _ _ (homeR W) _ _ A N c).1 (fun _ => True) _ ⟨fun _ => trivial,
      fun y u hy _ => spends_of (homeR_own y u hy) (leaves_true _), fun _ _ _ => trivial⟩) b,
    Small.calls_run (homeR W) _ _ _ (fun _ => trivial) homeR_sends (fun _ _ => trivial) c⟩
  rintro (z | y) u h
  exacts [⟨.ask (.inl (.ora z)) .ret, rfl, fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩⟩, nomatch h]

variable (H : Identity.Hop)
include H
theorem bound_of : Bound := fun ρ hρ W C' ld y f oy δ d x k weak v N A u ok un b c => by
  have p := homeR_passes b.2 c
  have s := same ρ hρ W k weak δ A N f.sound un u c
  have i := (Identity.inner_of H).2 ρ hρ W C' ld y f oy δ d (claim weak) ((homeR W).run A) _ _ u (pos_under b.1 _ _) p.1 p.2
    (hedges ρ W A)
  have l := le_strict hρ ok k weak A b.2 c
  linarith [i.2]
theorem claims_of : Claims := by
  refine ⟨same, hedges, bound_of H, fun ρ hρ W C' ld y f oy δ d x k weak v N A u ok un b => ?_,
    fun ρ hρ W C' ld y f oy δ d x k weak v N A u ok un b => ?_⟩ <;> refine bound_of H ρ hρ W C' ld y f oy δ d x k weak v N A u ok un ?_
  · obtain ⟨q, rfl, c⟩ := b; exact ⟨pos_counted q, (tools.meets _ _ _ _ _).1 A q c⟩
  · obtain ⟨F, q, d, h, rfl, rfl, c⟩ := b; exact ⟨pos_quantum q d h, (tools.meets _ _ _ _ _).2 F q d h c⟩
end Rime.Model.OtherGroups.Identity
