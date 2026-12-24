import Graupel.Moves.Proof.BlindDraw
import Graupel.Moves.Proof.BlindRun
/-! # The last blind hides the weighted errors in all runs -/
noncomputable section
namespace Graupel.Reshare.Moves.Blind
open Classical Finset Function Common Common.Hop Real Deal
open scoped ENNReal
variable {L : Line} {a : ℝ} {ρ : ℝ≥0∞}

/-- Each run with weights has its lists. So a run whose lists are drawn now is counted now. -/
def Listed (runs : Digest → Option (Deal.Run L)) (lists : Digest → Option (Party → Values)) : Prop :=
  ∀ rid y, runs rid = some y → y.weights.isSome → (lists rid).isSome
theorem Listed.put {runs lists} (h : Listed (L := L) runs lists) {rid} {y : Deal.Run L} (i : y.weights.isSome → (lists rid).isSome) :
    Listed (update runs rid (some y)) lists := fun rid' y' e => by
  by_cases n : rid' = rid
  · subst n; rw [update_self] at e; cases e; exact i
  · exact h _ _ ((update_of_ne n ..).symm.trans e)
theorem Listed.grow {runs lists} (h : Listed (L := L) runs lists) (rid l) : Listed runs (update lists rid (some l)) :=
  fun rid' y e w => by
    by_cases n : rid' = rid
    · rw [n, update_self]; rfl
    · rw [update_of_ne n]; exact h _ _ e w
theorem leaves_ite {Z α : Type} {V : Z → Type} {P : α → Prop} {c : Prop} [Decidable c] {p q : Prog Z V α} (h : Leaves P p)
    (h' : Leaves P q) : Leaves P (if c then p else q) := by split_ifs <;> assumption
theorem free {β : Type} (ha : 1 < a) {p : PMF β} : renyi a p p ≤ ρ ^ 0 := (renyi_self ha _).trans_le (pow_zero _).ge
theorem swaps_serve (ha : 1 < a) (T : Table) {f f' : Weights → PMF Values}
    (one : ∀ w, (∀ l k, |w l k| ≤ 128) → renyi a (f w) (f' w) ≤ ρ) :
    Swaps (serve (L := L) T call (some fun w => sample (f w))) (serve T call (some fun w => sample (f' w))) (fun _ => false)
      (fun s => Listed s.1.runs s.2.lists) (fun s => 2 ^ 32 - s.1.lists) a ρ := by
  rintro x ⟨r, s⟩ - h
  cases x with
  | join rid q =>
    refine ⟨0, fun _ => free ha, ?_⟩
    show _ ∧ _
    split_ifs
    · exact ⟨h.put nofun, le_rfl⟩
    · exact ⟨h, le_rfl⟩
  | deal rid j fresh known =>
    refine ⟨0, fun _ => free ha, ?_⟩
    simp only [serve]
    split
    next y e => exact leaves_ite (leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ =>
      ⟨h.put (h _ y e), le_rfl⟩) ⟨h, le_rfl⟩
    next => exact ⟨h, le_rfl⟩
  | add rid i x known =>
    refine ⟨0, fun _ => free ha, ?_⟩
    simp only [serve]
    split
    next y e => exact leaves_ite (leaves_map _ fun _ => ⟨h.put (h _ y e), le_rfl⟩) ⟨h, le_rfl⟩
    next => exact ⟨h, le_rfl⟩
  | list rid i w =>
    simp only [serve]
    cases e : r.runs rid with
    | none => exact ⟨0, fun _ => free ha, h, le_rfl⟩
    | some y =>
      dsimp only
      split_ifs with ok
      · cases e' : s.lists rid with
        | some l => exact ⟨0, fun _ => free ha, h.put fun _ => e' ▸ rfl, by dsimp only; omega⟩
        | none =>
          have new : y.weights = none := by simpa [e'] using h _ _ e
          have room := ok.2.2.1
          rw [new] at room
          refine ⟨1, fun g => ?_, leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ =>
            ⟨(h.grow _ _).put fun _ => by rw [update_self]; rfl, by simp only [new] at room ⊢; simp at room ⊢; omega⟩⟩
          dsimp only
          rw [fixed_bind, fixed_bind, pow_one]
          exact renyi_bind_right ha _ fun u _ => (renyi_bind_left ha ..).trans (one w ok.2.2.2)
      · exact ⟨0, fun _ => free ha, h, le_rfl⟩
  | keep rid i name =>
    refine ⟨0, fun _ => free ha, ?_⟩
    simp only [serve]
    split
    · show _ ∧ _
      split_ifs <;> exact ⟨h, le_rfl⟩
    · exact ⟨h, le_rfl⟩
  | point rid j i =>
    exact ⟨0, fun _ => free ha, leaves_ite (leaves_map _ fun _ => ⟨h, le_rfl⟩) ⟨h, le_rfl⟩⟩
  | blinds m rid fresh =>
    exact ⟨0, fun _ => free ha, leaves_ite (leaves_map _ fun _ => ⟨h, le_rfl⟩) ⟨h, le_rfl⟩⟩
/-- A corruption keeps the lists. -/
theorem fall_lists (T : Table) (r : Record L) (m : Seat L) (s : Stock L) :
    Leaves (fun u => u.lists = s.lists) (s.fall T call r m) := by
  have fit (s : Stock L) (rid) : Leaves (fun u => u.lists = s.lists) (s.fit T call r m rid) := by
    simp only [Stock.fit]
    split
    · rfl
    · split_ifs
      · split
        · rfl
        · exact leaves_map _ fun _ => rfl
        · rfl
      all_goals split <;> rfl
  unfold Stock.fall
  induction r.names generalizing s with
  | nil => rfl
  | cons rid l ih => exact leaves_bind (fit s rid) fun u e => e ▸ ih u
open Sums.Box in
theorem swaps_host (ha : 1 < a) (x : RQ) {f f' : Table → Weights → PMF Values}
    (one : ∀ T, (Call.change (L := L) T 0).Tame x → ∀ w, (∀ l k, |w l k| ≤ 128) → renyi a (f T w) (f' T w) ≤ ρ) :
    Swaps (host (L := L) 0 (some f)) (host 0 (some f')) (fun y => decide ¬ y.Tame x)
      (fun s => (∀ T, s.1 = some T → (Call.change (L := L) T 0).Tame x) ∧ Listed s.2.1.runs s.2.2.lists)
      (fun s => 2 ^ 32 - s.2.1.lists) a ρ := by
  rintro y ⟨T, r, s⟩ tame ⟨short, h⟩
  cases y with
  | deal y =>
    cases T with
    | none => exact ⟨0, fun _ => free ha, ⟨short, h⟩, le_rfl⟩
    | some T =>
      obtain ⟨c, cost, keep⟩ := swaps_serve ha T (one T (short T rfl)) y (r, s) nofun h
      refine ⟨c, fun g => ?_, leaves_bind keep fun u k => ⟨⟨short, k.1⟩, k.2⟩⟩
      simp only [host, fixed_map]
      exact (renyi_map ha ..).trans (cost g)
  | fall m =>
    cases T with
    | none => exact ⟨0, fun _ => free ha, leaves_ite ⟨⟨short, h⟩, le_rfl⟩ ⟨⟨short, h⟩, le_rfl⟩⟩
    | some T => exact ⟨0, fun _ => free ha,
        leaves_ite (leaves_bind (fall_lists T r m s) fun u e => ⟨⟨short, e ▸ h⟩, le_rfl⟩) ⟨⟨short, h⟩, le_rfl⟩⟩
  | change T' v =>
    cases T with
    | none => exact ⟨0, fun _ => free ha,
        ⟨fun _ e => Option.some.inj e ▸ not_not.1 fun n => tame (decide_eq_true n), h⟩, le_rfl⟩
    | some T => exact ⟨0, fun _ => free ha, ⟨short, h⟩, le_rfl⟩
  | gap c S => exact ⟨0, fun _ => free ha, ⟨short, h⟩, le_rfl⟩
theorem total_le : ENNReal.ofReal (exp (1 / 2 ^ 31)) ^ 2 ^ 32 ≤ .ofReal (1 / 2 ^ 260 * 1.001 ^ 270000) := by
  rw [← ENNReal.ofReal_pow (exp_pos _).le, ← exp_nat_mul]
  refine ENNReal.ofReal_le_ofReal ?_
  have two : (2 : ℝ) ≤ 1.001 ^ 1000 := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ 0.001 by norm_num) 1000
    rw [show (1 : ℝ) + 0.001 = 1.001 by norm_num] at this
    exact le_trans (by norm_num) this
  have e : exp (((2 ^ 32 : ℕ) : ℝ) * (1 / 2 ^ 31)) ≤ 2 ^ 10 := by
    rw [show ((2 ^ 32 : ℕ) : ℝ) * (1 / 2 ^ 31) = (2 : ℕ) * 1 by norm_num, exp_nat_mul]
    exact (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 2).trans (by norm_num)
  rw [show 270000 = 1000 * 270 from rfl, pow_mul, one_div_mul_eq_div, le_div_iff₀ (by positivity)]
  refine le_trans ?_ (pow_le_pow_left₀ zero_le_two two 270)
  rw [show 270 = 10 + 260 from rfl, pow_add]
  exact mul_le_mul_of_nonneg_right e (by positivity)
theorem blinded : Sums.Box.Blinded := fun L x B c => by
  have : ∀ z : Deal.Cell L, Countable z.Ans := fun z => by cases z <;> infer_instance
  exact chance_le_swaps Deal.Cell.law (n := 270000) (N := 2 ^ 32) (by norm_num) (ENNReal.one_le_ofReal.2 (one_le_exp (by positivity)))
    (swaps_host (by norm_num) x fun T tame w hw => renyi_list tame hw)
    (leaves_map _ fun _ => ⟨⟨fun _ e => (by cases e), fun _ _ e => (by cases e)⟩, Nat.sub_le ..⟩)
    (by norm_num) (by positivity) total_le _ B fun _ => c
end Graupel.Reshare.Moves.Blind
