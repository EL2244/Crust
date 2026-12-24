import MoulinMajority.Witness.PackedControls.GameFitLost
open Common.Hop
noncomputable section
namespace MoulinMajority.Packed.Ablation.Game.Fit
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinMajority.Ablation.Game (Member answerC stepC fixDith DrewSeat dith_split')
open scoped ENNReal
variable {G : Setup} {U : Above G}

def fixDiths (μ : Mode G (Laws U)) (δ : Party G → ℕ → Pair) : List (Party G) → Mode G (Laws U)
  | [] => μ
  | j :: l => fixDiths (fixDith μ j (δ j)) δ l

theorem fixDiths_congr (μ : Mode G (Laws U)) {δ δ' : Party G → ℕ → Pair} : ∀ l : List (Party G), (∀ j ∈ l, δ j = δ' j) →
    fixDiths μ δ l = fixDiths μ δ' l
  | [], _ => rfl
  | j :: l, h => by
    simp only [fixDiths]
    rw [h j List.mem_cons_self]
    exact fixDiths_congr _ l fun i hi => h i (List.mem_cons_of_mem _ hi)

theorem val_zero_diths (mem : Member) (lock : Bool) (ρ : Task G → Plan) (D : PMF (ℕ → Pair)) {α : Type}
    (fin : α → World G × U.σ → ℝ≥0∞) (A : Prog (Move G) Move.Reply α) (z : World G × U.σ) : ∀ (l : List (Party G))
    (μ : Mode G (Laws U)), l.Nodup → (∀ w a, a.party ∈ l → μ.dither w a = U.pick D) →
    (∀ δ, Hop.val (stepC mem lock ρ (fixDiths μ δ l)) fin A z = 0) → Hop.val (stepC mem lock ρ μ) fin A z = 0
  | [], μ, _, _, h => h fun _ => 0
  | j :: l, μ, hnd, hμ, h => by
    rw [dith_split' mem lock ρ μ j D (fun w a ha => hμ w a (ha ▸ List.mem_cons_self)) fin A z]
    have hj : j ∉ l := (List.nodup_cons.1 hnd).1
    have hz : ∀ v, Hop.val (stepC mem lock ρ (fixDith μ j v)) fin A z = 0 := fun v => by
      refine val_zero_diths mem lock ρ D fin A z l _ (List.nodup_cons.1 hnd).2 (fun w a ha => ?_) fun δ => ?_
      · show (if a.party = j ∧ ¬ DrewSeat j w then pure v else μ.dither w a) = _
        rw [if_neg (fun e : a.party = j ∧ ¬ DrewSeat j w => hj (e.1 ▸ ha))]
        exact hμ w a (List.mem_cons_of_mem _ ha)
      · have e := h (Function.update δ j v)
        simp only [fixDiths, Function.update_self] at e
        rwa [fixDiths_congr _ l fun i hi => Function.update_of_ne (fun e : i = j => hj (e ▸ hi)) _ _] at e
    simp only [hz]
    exact Shared.Gauss.Tool.Hyb.avg_const D 0

theorem dith_fixDiths (μ : Mode G (Laws U)) (δ : Party G → ℕ → Pair) : ∀ (l : List (Party G)), l.Nodup →
    ∀ w (a : PrepRun G), a.party ∈ l → ¬ DrewSeat a.party w → (fixDiths μ δ l).dither w a = pure (δ a.party)
  | [], _, _, _, h, _ => absurd h (List.not_mem_nil)
  | j :: l, hnd, w, a, ha, hd => by
    simp only [fixDiths]
    by_cases hj : a.party = j
    · have hnot : ∀ μ' : Mode G (Laws U), (fixDiths μ' δ l).dither w a = μ'.dither w a := by
        intro μ'
        exact dith_fixDiths.dith_fixDiths_out μ' δ l a (fun h => (List.nodup_cons.1 hnd).1 (hj ▸ h)) w
      rw [hnot]
      show (if a.party = j ∧ ¬ DrewSeat j w then pure (δ j) else μ.dither w a) = _
      rw [if_pos ⟨hj, hj ▸ hd⟩, hj]
    · exact dith_fixDiths (fixDith μ j (δ j)) δ l (List.nodup_cons.1 hnd).2 w a ((List.mem_cons.1 ha).resolve_left hj) hd
where
  dith_fixDiths_out (μ : Mode G (Laws U)) (δ : Party G → ℕ → Pair) : ∀ (l : List (Party G)) (a : PrepRun G), a.party ∉ l →
      ∀ w, (fixDiths μ δ l).dither w a = μ.dither w a
    | [], _, _, _ => rfl
    | i :: l, a, ha, w => by
      simp only [fixDiths]
      rw [dith_fixDiths.dith_fixDiths_out _ δ l a (fun h => ha (List.mem_cons_of_mem _ h)) w]
      show (if a.party = i ∧ ¬ DrewSeat i w then pure (δ i) else μ.dither w a) = _
      rw [if_neg (fun e : a.party = i ∧ ¬ DrewSeat i w => ha (e.1 ▸ List.mem_cons_self))]

theorem fixDiths_table (μ : Mode G (Laws U)) (δ : Party G → ℕ → Pair) : ∀ l, (fixDiths μ δ l).table = μ.table
  | [] => rfl
  | _ :: l => (fixDiths_table _ δ l).trans rfl
theorem fixDiths_takes (μ : Mode G (Laws U)) (δ : Party G → ℕ → Pair) : ∀ l, (fixDiths μ δ l).takes = μ.takes
  | [] => rfl
  | _ :: l => (fixDiths_takes _ δ l).trans rfl
theorem fixDiths_first (μ : Mode G (Laws U)) (δ : Party G → ℕ → Pair) : ∀ l, (fixDiths μ δ l).firstCommit = μ.firstCommit
  | [] => rfl
  | _ :: l => (fixDiths_first _ δ l).trans rfl
theorem LostMode.fixDiths {μ : Mode G (Laws (Ablation.Game.Fit.U3 G))} (h : LostMode μ) (δ : Party G → ℕ → Pair) :
    ∀ l, LostMode (Fit.fixDiths μ δ l)
  | [] => h
  | j :: l => LostMode.fixDiths (h.fixDith j (δ j)) δ l
end MoulinMajority.Packed.Ablation.Game.Fit
