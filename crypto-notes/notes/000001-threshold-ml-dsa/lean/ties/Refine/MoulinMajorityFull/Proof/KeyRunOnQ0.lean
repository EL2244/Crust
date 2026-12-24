import Refine.MoulinMajorityFull.Proof.CircuitPure
import Refine.MoulinMajorityFull.Proof.Class
import Refine.MoulinMajorityFull.Proof.KeyRunOnSquares
open Moulin
noncomputable section
namespace Refine.MoulinMajorityFull.Key
open Aeneas Aeneas.Std Result moulin_majority_full Shared.Games Moulin.Proof MoulinMajority
open Classical Finset
variable {G : Setup}

theorem getD_map_range {α : Type} (m n : ℕ) (f : ℕ → α) {d : α} (h : n < m) : ((List.range m).map f).getD n d = f n := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]; rfl
theorem getD_map_range_ge {α : Type} (m n : ℕ) (f : ℕ → α) {d : α} (h : m ≤ n) : ((List.range m).map f).getD n d = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_none (by simpa using h)]; rfl

theorem startModel_facts (pts0 : dealt.Points) (pt : Bool → ℕ → Fp) : (startModel pts0 pt).signs = 30984 ∧
    (startModel pts0 pt).kept = [] ∧ (startModel pts0 pt).values = [] ∧
    (startModel pts0 pt).follows = decide ((pts0.plain : alloc.vec.Vec field.Fp).val = []) := by
  unfold startModel; split <;> simp_all [Prog.start]

theorem threeModel_kept_getD (pts0 : dealt.Points) (pt : Bool → ℕ → Fp) (r : Broadcast G) (n : ℕ) :
    (threeModel pts0 pt r).kept.getD n 0 =
      if (pts0.plain : alloc.vec.Vec field.Fp).val = [] then 0 else if n < 30984 then (sqrtLow (r.sum n).1)⁻¹ else 0 := by
  have h0 : ∀ m : Prog, m.testSquares.kept = if m.follows then m.kept else
      (List.range m.signs).map fun n => (sqrtLow (m.values.getD n 0))⁻¹ := by
    intro m; unfold Prog.testSquares; split <;> rfl
  obtain ⟨e1, e2, e3, e4⟩ := startModel_facts pts0 pt
  rw [threeModel, h0]
  show (if (startModel pts0 pt).follows = true then (startModel pts0 pt).kept else
    (List.range (startModel pts0 pt).signs).map fun n => (sqrtLow (((startModel pts0 pt).values ++ landedSums 30984 r).getD n 0))⁻¹).getD n 0 = _
  rw [e1, e2, e3, e4, List.nil_append]
  by_cases hp : (pts0.plain : alloc.vec.Vec field.Fp).val = []
  · simp [hp]
  · simp only [hp, decide_false, Bool.false_eq_true, if_false]
    by_cases hn : n < 30984
    · rw [if_pos hn, getD_map_range _ _ _ hn, landedSums, getD_map_range _ _ _ hn]
    · rw [if_neg hn, getD_map_range_ge _ _ _ (by omega)]

theorem root_zero : sqrtLow 0 = 0 := by
  have h : ∃ s : Fp, 2 * s.val < P ∧ s * s = 0 := ⟨0, by simp⟩
  have := Classical.epsilon_spec h
  exact mul_self_eq_zero.1 this.2

theorem q0_eq {ρ : ℕ} {t : MoulinMajority.Task G} (htask : t = .keygen ρ) {i : Party G} {o : PartyState G} {pts0 : dealt.Points}
    (hpts : DealtAt t i o pts0) (r : Broadcast G) (hcut : ∀ n, 30984 ≤ n → (r.sum n).1 = 0) :
    q0 t i o r = makingC t.row (ptsG t i o true) ((threeModel pts0 (ptsG t i o) r).sign (ptsG t i o)) := by
  subst htask
  rw [show ptsG (Task.keygen (G := G) ρ) i o true = rd' (keptTw (Task.keygen ρ) i o).p from by funext n; simp [ptsG]]
  show makingF _ _ _ = _
  refine (makingF_eq _ _ _).symm.trans ((making_eq _ _ _).trans (congrArg (makingC _ _) (funext fun n => ?_)))
  rw [Prog.sign, threeModel_kept_getD]
  obtain ⟨-, -, hp⟩ := hpts
  by_cases hd : i ∈ (Task.keygen (G := G) ρ).dealers
  · rw [if_pos hd] at hp
    have hne : (pts0.plain : alloc.vec.Vec field.Fp).val ≠ [] := by
      intro e; rw [e] at hp; have := hp.1.1; simp [Task.plan, Plan.count] at this
    rw [if_neg hne]
    by_cases hn : n < 30984
    · rw [if_pos hn, show ptsG (Task.keygen (G := G) ρ) i o false n = rd' (plainTw (Task.keygen ρ) i o).p n by simp [ptsG]]
    · rw [if_neg hn, hcut n (by omega), root_zero, inv_zero, zero_mul, zero_mul]
  · rw [if_neg hd] at hp
    rw [if_pos hp, zero_mul]
    have : (Task.keygen (G := G) ρ).plan.points (Task.keygen ρ) i o false = 0 := by
      unfold Plan.points; rw [if_neg]; simpa [Task.holders] using hd
    simp [plainTw, rd_tab, this]

end Refine.MoulinMajorityFull.Key
