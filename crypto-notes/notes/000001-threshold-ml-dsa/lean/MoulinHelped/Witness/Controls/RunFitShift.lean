import MoulinHelped.Proof.AlgShift
import MoulinHelped.Witness.Controls.RunFitOk
import MoulinHelped.Witness.Controls.RunFitSplit
open MoulinMajority
noncomputable section
namespace MoulinHelped.Ablation.Game.Fit
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal

theorem t3_ok : t3.Ok := by
  refine ⟨subset_rfl, ?_, ?_, trivial⟩
  · show (G3.members 0).Nonempty; rw [G3_on_zero]; exact ⟨s0, mem_univ _⟩
  · show 3 ≤ #(G3.members 0); rw [G3_on_zero, card_univ, Fintype.card_fin]; show 3 ≤ 4; decide

def crewT (T : Table G3) : SessionView G3 :=
  ⟨t3, P0, fun j => (⟨fun _ => none, fun b d => P0.entry t3 d (ownT T d) b j + moved3 j b d, ∅⟩, 0)⟩

theorem entry_keys (d : Party G3) (o o' : PartyState G3) (h : o.streams = o'.streams) (b : Bool) :
    P0.entry t3 d o b = P0.entry t3 d o' b := by
  unfold Plan.entry PartyState.curve; rw [h]

theorem points_keys (j : Party G3) (o o' : PartyState G3) (hk : o.streams = o'.streams) (hh : o.received false = o'.received false) :
    P0.points t3 j o false = P0.points t3 j o' false := by
  unfold Plan.points PartyState.curve; rw [hk, hh]

theorem holds_keys (T T' : Table G3) (j : Party G3) : ((crewT T).holds T' j).streams = (ownT T' j).streams := by
  funext i
  simp only [SessionView.holds, crewT, ownT, Option.getD_none, show G3.corrupt = ∅ from rfl, Finset.notMem_empty, if_false]

theorem core_sub {j : Party G3} (hj : j ∈ t3.core false) : j ∈ t3.dealtTo false := by
  unfold Task.core at hj
  exact (List.mem_filter.1 (List.mem_of_mem_take (List.mem_toFinset.1 hj))).1

theorem core_nonempty : (t3.core false).Nonempty := by
  unfold Task.core
  rw [List.toFinset_nonempty_iff, List.filter_eq_self.2 (fun a _ => by simp [show G3.corrupt = ∅ from rfl])]
  intro h
  rw [List.take_eq_nil_iff] at h
  rcases h with h | h
  · omega
  · have hl : (t3.dealtTo false).length = 3 := by
      show ((t3.parties.sort (· ≤ ·)).take (2 * t3.f + 1)).length = 3
      rw [List.length_take, Finset.length_sort]
      show min (2 * 1 + 1) #(G3.members 0) = 3
      rw [G3_on_zero, card_univ, Fintype.card_fin]; rfl
    rw [h] at hl; simp at hl

theorem point_inj : Set.InjOn G3.point (t3.core false) := fun a _ b _ h => Fin.ext (by simpa [G3] using h)
theorem point_le (a : Party G3) : G3.point a ≤ 128 := (ok3.1 a).2

theorem plain_shift : ∃ d : Moulin.Fp → Table G3, ∀ T u, plainT (T + d u) 16 = plainT T 16 + u := by
  obtain ⟨shift, -, hS⟩ := shifts G3 t3 false ok3 t3_ok
  refine ⟨fun u => shift (Pi.single 16 ((u, 0) : Twin)), fun T u => ?_⟩
  obtain ⟨hpts, -⟩ := hS (crewT T) rfl (fits0 G3 (small_of G3 (by decide)) t3 t3_ok rfl) (fun i _ j _ _ => ⟨rfl, rfl⟩) T (Pi.single 16 ((u, 0) : Twin))
  have hP : (crewT T).P = P0 := rfl
  rw [hP] at hpts
  have hC (j : Party G3) : j ∉ G3.corrupt := Finset.notMem_empty j
  have hent (T'' : Table G3) (d : Party G3) (b : Bool) :
      P0.entry t3 d (ownT T'' d) b = P0.entry t3 d ((crewT T).holds T'' d) b :=
    entry_keys d _ _ (holds_keys T T'' d).symm b
  have hp (j : Party G3) (hj : j ∈ t3.dealtTo false) :
      P0.points t3 j (heldT (T + shift (Pi.single 16 ((u, 0) : Twin))) j) false =
        P0.points t3 j (heldT T j) false + cut (P0.count t3 false) (Pi.single 16 ((u, 0) : Twin)) := by
    have e1 : P0.points t3 j (heldT (T + shift (Pi.single 16 ((u, 0) : Twin))) j) false =
        P0.points t3 j ((crewT T).holds (T + shift (Pi.single 16 ((u, 0) : Twin))) j) false := by
      refine points_keys j _ _ (holds_keys T _ j).symm ?_
      funext d
      show P0.entry t3 d (ownT (T + shift (Pi.single 16 ((u, 0) : Twin))) d) false j + moved3 j false d =
        P0.entry t3 d (ownT T d) false j + moved3 j false d
      rw [hent _ d false, (hpts d (hC d)).1, ← hent T d false]
    have e2 : P0.points t3 j ((crewT T).holds T j) false = P0.points t3 j (heldT T j) false :=
      points_keys j _ _ (holds_keys T T j) rfl
    have hZ : vanishing (G := G3) (t3.land false) j = 1 := by simp [vanishing, show G3.corrupt = ∅ from rfl]
    rw [e1, (hpts j (hC j)).2 hj, hZ, one_smul, e2]
  have hconst : through G3.point (t3.core false) (fun _ => cut (P0.count t3 false) (Pi.single 16 ((u, 0) : Twin))) 0 =
      cut (P0.count t3 false) (Pi.single 16 ((u, 0) : Twin)) := by
    rw [through, ← Finset.sum_smul, weights_sum core_nonempty point_inj (fun a _ => point_le a), one_smul]
  unfold plainT
  rw [through_congr' G3.point (fun j hj => hp j (core_sub hj)) 0, through_add_fn, Pi.add_apply, Prod.fst_add, hconst]
  congr 1
end MoulinHelped.Ablation.Game.Fit
