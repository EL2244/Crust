import MoulinHelped.Witness.ResharingOnBytes.Hand
/-! # The last round of the move -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.ByteMove.Hand
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Witness
variable (g : Oracles) {key : KeyInfo} (v : Sit → Vals) {r : ℕ → Broadcast Tri} (fits : ∀ n, Fits (tH key) (at' (tH key) n) (handB key v n) (r n))
include fits
theorem hand_last (j) (hj : j ∈ (tH key).receivers) : ∃ x, (handW g key r j 5).2 = .send { echo := (tH key).receivers } fun _ _ => .ask (.report x) fun _ => .done none := by
  have l0 (n) (u : n ≠ 5) : (r n).list = fun _ => 0 := (fits n).2.1.trans (funext fun j => list_blank j (congrFun (handB_entry key v n j u) j))
  have te : (tH key).testers = Tri.members 1 := if_neg (show Tri.members 1 ≠ ∅ by decide)
  have l5 (i) (u : i ∈ Tri.members 1) : (r 5).list i = handKey key v := by
    have m : i ∈ (tH key).receiverList := (mem_sort _).2 u
    have : listed (tH key) (at' (tH key) 5) i = some (.echo "tag key" (tH key).receiverList (tH key).receiverList (List.replicate 3 [(false, 8), (true, 16)]).flatten) :=
      List.find?_cons_of_pos (by simpa [Field.senders] using m)
    rw [(fits 5).2.1, listOf, this, Option.elim]
    simp only [handB, te, if_pos u, Field.entry, ite_self, List.append_nil, show ¬ (5 = 3) by decide, if_false, if_true]
    exact ((Linking.Core.van_cat (Linking.Core.van_cat (Linking.Core.van_narrow _))).mono (by simp [Form.span, span]) (by simp [Form.span, span])).cut.symm
  have fit' (l : Sit → Vals) (x) (u : ∀ i ∈ Tri.members 1, l i = x) : ∃ c, fit Tri.point (tH key).testers ((tH key).degree true) l = some c ∧ c 0 = x :=
    te ▸ fit_const_at _ _ (trio2_inj 1) (trio2_le 1) _ (show 1 + 1 ≤ #(Tri.members 1) by decide) u
  obtain ⟨c1, h1, z1⟩ := fit' (r 4).list 0 fun i _ => congrFun (l0 4 (by decide)) i
  obtain ⟨c2, h2, z2⟩ := fit' (r 5).list _ l5
  obtain ⟨c3, h3, z3⟩ := fit' (r 6).list 0 fun i _ => congrFun (l0 6 (by decide)) i
  obtain ⟨c4, h4, z4⟩ := fit' (r 7).list 0 fun i _ => congrFun (l0 7 (by decide)) i
  have hz : wide (c4 0) = 0 := by rw [z4, wide_zero]
  simp only [handW, List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.nil_append, List.cons_append, walkLog, servedLog, resharing, exchange, require, if_pos hj,
    tested_eq, testedKey, testedGap, testedTest, tagList, listing, storing, ask, fitted, h1, h2, h3, h4, hz, Option.elim, PartySteps.bind_eq, PartySteps.bind,
    Functor.map, Function.comp_apply, late_pure_bind, if_true]
  exact ⟨_, rfl⟩
end MoulinHelped.ByteMove.Hand
