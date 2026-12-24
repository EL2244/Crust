-- Counterpart under static corruption: `MoulinHelped.Proof.Redraw.Hand`.
import MoulinHelped.Adaptive.Static.Proof.Redraw.HandMove
import MoulinHelped.Adaptive.Static.Proof.Redraw.Law
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Shared.Games Moulin.Proof Common
open scoped ENNReal
variable {G : Setup}
namespace Scene
variable {X : Scene G} (hG : G.Ok) (hX : X.Ended) (hn : X.d.task.receivers ≠ ∅)
  {ω : Draw G} {u : Fin 5976 → Twin} {π T : Table G} (H : X.Handed (X.handMove ω u) π ω.1 T)
include hn H in
theorem same_hand : X.Same ω (T, ω.2) := by
  intro j hj s hs
  obtain ⟨n, hn'⟩ := List.getElem?_of_mem hs
  obtain ⟨σ, hσ, rfl⟩ := (member_fly (Task.plain_of_new hn)).1 (PartySteps.sent_get.1 hn').2
  generalize X.d.gots.take n = l at hσ
  rcases l with _ | ⟨_, _ | ⟨_, l⟩⟩
  · cases hσ; rfl
  · cases hσ
    simp only [Plan.sentAt]
    refine congrArg (fun z => ({ deal := z } : Message G)) (funext fun b => ?_)
    rw [entry_crew _ _ hj, entry_crew _ _ hj]
    exact (H.entry j (mem_sdiff.1 hj).2 b).symm
  · simp only [Plan.stage, if_neg hn] at hσ
    split_ifs at hσ <;> cases hσ
    rfl
include hG hX hn H in
theorem kin_hand {j : Party G} (hj : j ∈ X.d.task.honest) : Kin X.d.task j (X.takes ω 0 j)
    (X.takes (T, ω.2) (X.added (T, ω.2) (X.handAim (T, ω.2) (X.handBack ω u)) (-π)) j) := by
  have a3 := aim_back hG hX hn H
  have t3 := totals_turned hG hX hn H
  obtain ⟨m1, m2, m5⟩ := aimed_hand hX.ok hn (X.totals (T, ω.2)) (X.handAim (T, ω.2) (X.handBack ω u)) j
  have off {x : Output} (hx : x ≠ .pad) (v : Vals) : (Pi.single Output.pad v : OutputShares) x = 0 := by rw [Pi.single_eq_of_ne hx]
  have pad (ω' : Draw G) : X.κ.out j (X.holds ω' j) .pad = 0 := by rw [hand_kept hG hX hn]; rfl
  have z : X.handAim (T, ω.2) (X.handBack ω u) .pad - X.totals (T, ω.2) .pad = 0 := by
    rw [(cut_totals _ hG hX hn).2]; exact sub_zero _
  simp only [Kin, if_neg hn, takes, carried, added, Pi.add_apply, Pi.zero_apply, add_zero]
  split_ifs with ho
  · have hj' : j ∈ X.d.task.parties \ G.corrupt := mem_sdiff.2 ⟨ho, (mem_sdiff.1 hj).2⟩
    have nn : j ∉ X.d.task.receivers := disjoint_left.1 (disjoint_old_new hX.ok) ho
    have sd : X.d.task.padSet j = X.d.task.parties := (Task.side_old nn).trans (Task.holders_plain (Task.plain_of_new hn))
    have ps : X.pads j = X.d.task.parties \ G.corrupt := by rw [pads, filter_true_of_mem fun _ _ e => absurd e nn, sd]
    have part (ω' : Draw G) : X.κ.out j (X.holds ω' j) .part = X.part ω'.1 j := by
      rw [hand_kept hG hX hn]
      show (if j ∈ X.d.task.parties then X.P.outputs X.d.task true [j] fun _ => (X.holds ω' j).curve X.d.task j true 0 else 0) = _
      rw [if_pos ho, curve_crew _ _ hj]; rfl
    have lead : X.d.task.IsLeader j ↔ j = X.h := ⟨fun h => leads_unique h hX.leads, fun h => h ▸ hX.leads⟩
    simp only [Pi.single_eq_same, off (show Output.part ≠ .pad by simp), part, pad, m1, m5, z, a3, t3, lead, holds_keys _ _ hj, sd, ps,
      H.late j hj', padOf_neg, cut_move ω u hG hX hn, smul_zero]
    split_ifs <;> abel
  · have hj' : j ∈ X.d.task.receivers \ G.corrupt := mem_sdiff.2 ⟨(mem_union.1 (mem_sdiff.1 hj).1).resolve_left ho, (mem_sdiff.1 hj).2⟩
    constructor
    · rw [off (by simp), off (by simp), off (by simp), m2, a3, t3, out_new hG hX hn H hj', ← neg_sub (X.handAim ω u .keyMask), smul_neg]
      abel
    · simp only [Pi.single_eq_same, pad, m5, z, holds_keys _ _ hj, Task.side_new (mem_sdiff.1 hj').1, H.fresh j hj', padOf_neg, smul_zero]
      abel
include hn in
theorem avg_anew_hand (ω : Draw G) (g : (Party G → OutputShares) → ℝ≥0∞) : avg (X.anew ω) g =
    avg (pair (unif (Fin 5976 → Twin)) (unif (Table G))) fun z => g (X.added ω (X.handAim ω z.1) z.2) := by
  rw [avg_pair₀, anew, redraw, if_neg (not_not.2 (Task.plain_of_new hn)), if_pos hn, avg_bind₀, avg_map₀]
  simp only [avg_bind₀, avg_pure₀]
end Scene

theorem swapsHand : Shifts → PadsMove → SwapsHand := by
  intro hs _ G X hG hX hn K Φ hK hΦ
  obtain ⟨turn, moved, back⟩ := X.handTurns hs hG hX hn
  simp only [Scene.avg_anew_hand hn]
  have main := balance₁ drawLaw (pair (unif (Fin 5976 → Twin)) (unif (Table G))) (fun ω => K ω ∧ X.Sound ω)
    (fun p => ((turn (X.handMove p.1 p.2.1) p.2.2 p.1.1, p.1.2), X.handBack p.1 p.2.1, -p.2.2)) (fun ω => Φ (X.takes ω 0))
    (fun ω z => Φ (X.takes ω (X.added ω (X.handAim ω z.1) z.2))) fun ω z k => ?_
  · convert main
  have H := moved (X.handMove ω z.1) z.2 ω.1 (X.handMove_doomed ω z.1)
  refine ⟨⟨hK _ _ k.1 (Scene.same_hand hn H), fun _ h => absurd h hn, fun h => absurd hX.fits.plain h⟩, ?_,
    (hΦ _ _ fun j hj => Scene.kin_hand hG hX hn H (X.d.task.enters_subset hj)).le, ?_⟩
  · obtain ⟨u, π⟩ := z
    simp only [drawLaw_table, pair_mass, PMF.uniformOfFintype_apply]
  · simp only [Scene.move_back hG hX hn H, Scene.back_back hG hX hn H, back, neg_neg]
end MoulinHelped.Adaptive
