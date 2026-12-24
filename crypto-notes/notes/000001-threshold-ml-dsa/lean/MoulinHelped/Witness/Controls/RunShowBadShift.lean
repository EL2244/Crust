import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import MoulinHelped.Proof.AlgShift
import MoulinHelped.Proof.Findings.Fixed
import MoulinHelped.Proof.Soundness.RarePlan
import MoulinHelped.Witness.Controls.RunShowHubDef
import MoulinHelped.Witness.Runs.ReadyAll
open MoulinMajority MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.Ablation.Game
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal

theorem badNotC (j : Party G3) : j ∉ G3.corrupt := Finset.notMem_empty j

theorem bad_points_congr {G : Setup} {t : Task G} {P : Plan} {j : Party G} {o o' : PartyState G} (hk : o.streams = o'.streams)
    (hh : o.received false = o'.received false) : P.points t j o false = P.points t j o' false := by
  rcases o with ⟨k, h, d⟩
  rcases o' with ⟨k', h', d'⟩
  simp only at hk hh
  subst hk
  simp only [Plan.points, PartyState.curve, hh]

def badCrew (T : Table G3) : SessionView G3 := ⟨t3, Task.plan t3, fun j => (⟨fun _ => none, (ownOf t3 T 0 j).received, ∅⟩, 0)⟩

theorem bad_holds (T T' : Table G3) (j : Party G3) :
    (badCrew T).holds T' j = ⟨fun i => (T' j i, T' i j), (ownOf t3 T 0 j).received, 0⟩ := by
  simp only [SessionView.holds, badCrew, Option.getD_none, if_neg (badNotC _)]

theorem bad_totals_shift : ∃ shift : Vals →ₗ[Twin] Table G3, ∀ (T : Table G3) (δ : Vals) (n : ℕ),
    Find.totals t3 (ownOf t3 (T + shift δ) 0) false n =
      Find.totals t3 (ownOf t3 T 0) false n + (cut ((Task.plan t3).count t3 false) δ n).1 := by
  obtain ⟨shift, hsh⟩ := Stop.shiftOk shifts ok3 t3_ok false
  refine ⟨shift, fun T δ n => ?_⟩
  have hkeyed : (badCrew T).Keyed t3.dealers.toFinset (t3.dealtTo false).toFinset := fun _ _ _ _ _ => ⟨rfl, rfl⟩
  have key := (hsh.2 (badCrew T) rfl (fits3 t3 t3_ok rfl) hkeyed T δ).1
  have hent : ∀ i j, (Task.plan t3).entry t3 i ⟨fun l => ((T + shift δ) i l, (T + shift δ) l i), 0, 0⟩ false j =
      (Task.plan t3).entry t3 i ⟨fun l => (T i l, T l i), 0, 0⟩ false j := by
    intro i j
    have h1 := congrFun (key i (badNotC i)).1 j
    rw [bad_holds, bad_holds] at h1
    exact h1
  have hT' : ∀ j, (Task.plan t3).points t3 j (ownOf t3 (T + shift δ) 0 j) false =
      (Task.plan t3).points t3 j ((badCrew T).holds (T + shift δ) j) false := by
    intro j
    apply bad_points_congr
    · rw [bad_holds]; try rfl
    · rw [bad_holds]; funext i; exact hent i j
  have hT : ∀ j, (Task.plan t3).points t3 j (ownOf t3 T 0 j) false =
      (Task.plan t3).points t3 j ((badCrew T).holds T j) false := by
    intro j
    apply bad_points_congr <;> (rw [bad_holds]; try rfl)
  have sub : ∀ j ∈ t3.core false, j ∈ t3.dealtTo false := fun j hj => by
    unfold Task.core at hj
    exact (List.mem_filter.1 (List.mem_of_mem_take (List.mem_toFinset.1 hj))).1
  have hadd : ∀ (s : Finset (Party G3)) (f g : Party G3 → Vals) (e : ℕ),
      through G3.point s (fun j => f j + g j) e = through G3.point s f e + through G3.point s g e := by
    intro s f g e
    unfold through
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => smul_add _ _ _
  unfold Find.totals
  rw [Find.through_congr (v' := fun j => (Task.plan t3).points t3 j ((badCrew T).holds T j) false +
    vanishing (t3.land false) j • cut ((Task.plan t3).count t3 false) δ) (fun j hj => by
              rw [hT' j]; exact (key j (badNotC j)).2 (sub j hj))]
  rw [Find.through_congr (v' := fun j => (Task.plan t3).points t3 j ((badCrew T).holds T j) false) (fun j _ => hT j)]
  rw [hadd, Find.z_through ok3 t3_ok rfl false]
  rfl
end MoulinHelped.Ablation.Game
