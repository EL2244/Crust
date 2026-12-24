import Refine.MoulinMajorityFull.Proof.KeyRunOnSquares
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Key
open Aeneas Aeneas.Std Result moulin_majority_full Shared.Games Moulin.Proof MoulinMajority
open Classical Finset
variable {G : Setup}

theorem points_fst_zero (t : MoulinMajority.Task G) (i : Party G) (o : PartyState G) (b : Bool) {j : ℕ} (hj : (t.plan.count t b).1 ≤ j) :
    (t.plan.points t i o b j).1 = 0 := by
  unfold Plan.points Plan.outputs
  split_ifs <;> simp [cut, show ¬ j < (t.plan.count t b).1 by omega]
theorem points_snd_zero (t : MoulinMajority.Task G) (i : Party G) (o : PartyState G) (b : Bool) {j : ℕ} (hj : (t.plan.count t b).2 ≤ j) :
    (t.plan.points t i o b j).2 = 0 := by
  unfold Plan.points Plan.outputs
  split_ifs <;> simp [cut, show ¬ j < (t.plan.count t b).2 by omega]

theorem plainTw_vals (t : MoulinMajority.Task G) (i : Party G) (o : PartyState G) : (plainTw t i o).vals = t.plan.points t i o false := by
  funext j
  simp only [Tw.vals, plainTw, rd_tab]
  split_ifs with h1 h2 h2
  · rfl
  · exact Prod.ext rfl (points_snd_zero t i o false (by omega)).symm
  · exact Prod.ext (points_fst_zero t i o false (by omega)).symm rfl
  · exact Prod.ext (points_fst_zero t i o false (by omega)).symm (points_snd_zero t i o false (by omega)).symm
theorem keptTw_vals (t : MoulinMajority.Task G) (i : Party G) (o : PartyState G) : (keptTw t i o).vals = t.plan.points t i o true := by
  funext j
  simp only [Tw.vals, keptTw, rd_tab]
  split_ifs with h1 h2 h2
  · rfl
  · exact Prod.ext rfl (points_snd_zero t i o true (by omega)).symm
  · exact Prod.ext (points_fst_zero t i o true (by omega)).symm rfl
  · exact Prod.ext (points_fst_zero t i o true (by omega)).symm (points_snd_zero t i o true (by omega)).symm

theorem ts_same (m : Prog) : m.testSquares.values = m.values ∧ m.testSquares.claims = m.claims ∧
    m.testSquares.landed = m.landed ∧ m.testSquares.taken = m.taken ∧ m.testSquares.val = m.val := by
  unfold Prog.testSquares; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem shows_init {ρ : ℕ} {t : MoulinMajority.Task G} (htask : t = .keygen ρ) {i : Party G} {o : PartyState G} {pts0 : dealt.Points}
    (hpts : DealtAt t i o pts0) (r : Broadcast G) :
    ShowsAt t i o (fun a b => Outputs.map' (t.plan.eval t i o) a = b) (t.plan.eval t i o) (plainTw t i o).p (keptTw t i o).p
      (fun _ => q0 t i o r) (eshows t i r) ((threeModel pts0 (ptsG t i o) r).take true 5632).2 4 := by
  subst htask
  set M := threeModel pts0 (ptsG (Task.keygen (G := G) ρ) i o) r with hM
  have hs0 : (startModel pts0 (ptsG (Task.keygen (G := G) ρ) i o)).values = [] ∧
      (startModel pts0 (ptsG (Task.keygen (G := G) ρ) i o)).claims = (List.range 30984).map (fun k => ⟨[(k, k)], none, false, none⟩) ∧
      (startModel pts0 (ptsG (Task.keygen (G := G) ρ) i o)).landed = 0 := by
    unfold startModel; split <;> simp [Prog.start]
  have hvals : M.values = landedSums 30984 r := by
    rw [hM, threeModel, (ts_same _).1]
    show (startModel pts0 (ptsG (Task.keygen (G := G) ρ) i o)).values ++ landedSums 30984 r = _
    rw [hs0.1, List.nil_append]
  have hclaims : M.claims = (List.range 30984).map (fun k => ⟨[(k, k)], none, false, none⟩) := by
    rw [hM, threeModel, (ts_same _).2.1]; exact hs0.2.1
  have hcount : M.count = 30984 := by rw [Prog.count, hclaims, List.length_map, List.length_range]
  have hlanded : M.landed = 30984 := by
    rw [hM, threeModel, (ts_same _).2.2.1]
    show ((startModel pts0 (ptsG (Task.keygen (G := G) ρ) i o)).take true 33).2.claims.length = _
    rw [show ((startModel pts0 (ptsG (Task.keygen (G := G) ρ) i o)).take true 33).2.claims = (startModel pts0 (ptsG (Task.keygen (G := G) ρ) i o)).claims from rfl, hs0.2.1, List.length_map,
      List.length_range]
  have htaken : M.taken false = 30984 ∧ M.taken true = 33 := by
    rw [hM, threeModel, (ts_same _).2.2.2.1]
    show (Function.update (startModel pts0 (ptsG (Task.keygen (G := G) ρ) i o)).taken true ((startModel pts0 (ptsG (Task.keygen (G := G) ρ) i o)).taken true + 33)) false = _ ∧
      (Function.update (startModel pts0 (ptsG (Task.keygen (G := G) ρ) i o)).taken true ((startModel pts0 (ptsG (Task.keygen (G := G) ρ) i o)).taken true + 33)) true = _
    simp [startModel_taken]
  have hval : ∀ ys k, k < 37135 → M.val ys k = ((Task.keygen (G := G) ρ).plan.points (Task.keygen ρ) i o false k).1 := by
    intro ys k hk; rw [hM, threeModel, (ts_same _).2.2.2.2]; exact start_val rfl hpts ys hk
  refine ⟨showRounds_shows _ i _ _ _ _ _ _ (fun o' => by simp [Task.attempts]), show M.values.length = M.count by rw [hvals, hcount]; simp [landedSums],
    show M.landed = M.count by rw [hlanded, hcount], fun v => ⟨((squaresSeen (Task.keygen (G := G) ρ) r).map
      (evalShown ((Task.keygen (G := G) ρ).plan.eval (Task.keygen ρ) i o))).toArray, ?_, ?_⟩⟩
  · rw [show (M.take true 5632).2.taken false = 30984 by simp [Prog.take, htaken.1],
      show (M.take true 5632).2.taken true = 5665 by simp [Prog.take, htaken.2]]
    exact engine_agrees (Task.keygen ρ) i o (plainTw _ i o) (keptTw _ i o) (plainTw_vals _ i o) (keptTw_vals _ i o)
      (fun n => (sqrtLow (r.sum n).1)⁻¹) (candidateOf _ r) (if · then (Task.keygen (G := G) ρ).plan.firstKeptMask else (Task.keygen (G := G) ρ).plan.signs)
      (squaresSeen _ r) _ 4 _ (by simp)
  · show _ = M.seen (M.path v)
    rw [List.toList_toArray, Prog.seen, hclaims, hvals]
    apply List.ext_getElem
    · simp [squaresSeen, landedSums, Task.plan]
    · intro n h1 h2
      have hn : n < 30984 := by simpa [squaresSeen, Task.plan] using h1
      simp only [squaresSeen, landedSums, List.getElem_map, List.getElem_zip, List.getElem_range, evalShown]
      simp [hval _ n (by omega), Prog.added, Plan.eval, cell]

end Refine.MoulinMajorityFull.Key
