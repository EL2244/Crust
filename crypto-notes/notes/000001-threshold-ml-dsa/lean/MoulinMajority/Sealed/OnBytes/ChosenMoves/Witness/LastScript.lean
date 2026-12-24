import MoulinMajority.Witness.ResharingOnBytes.Hand
/-! # The last round of the move -/
open MoulinMajority.ResharingField
noncomputable section
namespace MoulinMajority.ByteMove.Hand
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.Witness
variable (g : Oracles) {key : KeyInfo} (v : Sit → Vals) {r : ℕ → Broadcast Tri} (fits : ∀ n, Fits (tH key) (at' (tH key) n) (handB key v n) (r n))
include fits
theorem hand_last (j) (hj : j ∈ (tH key).receivers) : ∃ x, (handW g key r j 3).2 = .send { echo := (tH key).receivers } fun _ _ => .ask (.report x) fun _ => .done none := by
  have l0 (n) : (r n).list = fun _ => 0 := (fits n).2.1.trans (funext fun j => list_blank j (congrFun (handB_entry key v n j) j))
  obtain ⟨c, hc⟩ := fit_zero_some Tri.point (tH key).parties (tH key).f
  have c0 : c 0 = 0 := fit_zero_at _ _ (trio2_inj 0) (trio2_le 0) _ (by show (3 - 1) / 2 + 1 ≤ #(Tri.members 0); decide) (fun _ _ => rfl) hc
  obtain ⟨cy, hy⟩ := fit_zero_some Tri.point (tH key).receivers (Tri.f 1)
  have y0 : cy 0 = 0 := fit_zero_at _ _ (trio2_inj 1) (trio2_le 1) _ (by show 2 ≤ #(Tri.members 1); decide) (fun _ _ => rfl) hy
  have sum : skip (2944, 1280) (r 3).sum = 0 := by
    rw [(fits 3).1]
    funext i
    have (x : Sit) : ((handB key v 3 x).sum (2944 + i)).1 = 0 ∧ ((handB key v 3 x).sum (1280 + i)).2 = 0 := by
      simp only [handB, if_true, sent0]
      split_ifs with hx
      · constructor <;> simp [cut, heldH, hx, cat, handOwn]
      · exact ⟨rfl, rfl⟩
    show skip _ (cut _ (∑ j ∈ _, (handB key v 3 j).sum)) i = 0
    refine Prod.ext ?_ ?_ <;> simp [skip, cut, Finset.sum_apply, Prod.fst_sum, Prod.snd_sum, this]
  have chk : ResharingField.wide (c 0 - cy 0) = ResharingField.wide (ResharingField.fitSum (2944, 1280) (ResharingField.wide (c 0)) (r 3).sum) := by
    rw [c0, y0, ResharingField.wide_zero, sub_zero, fitSum_zero_w _ _ sum]
  simp only [handW, List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.nil_append, List.cons_append, l0, walkLog, servedLog, resharing,
    listing, storing, exchange, fitted, require, ask, PartySteps.bind_eq, hc, hy, Option.elim, PartySteps.bind, Functor.map,
    Function.comp, keyLate_pure, if_pos hj, Nat.add_zero, if_pos chk]
  exact ⟨_, rfl⟩
end MoulinMajority.ByteMove.Hand
