import Pingo.Engine.Statement.Game
import Common.Tools.Calls
/-! The figure of Theorem C, and the calls of the simulator. -/
noncomputable section
namespace Pingo.Engine.Proof
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting}


theorem figure_core {q n a : ℝ} (hq : 0 ≤ q) (hn : 0 ≤ n) (pos : 0 < a) (le : n ≤ a) :
    15 * q / a ^ 2 + q * n ^ 2 / (a ^ 2) ^ 2 ≤ q / (a ^ 2 / 16) := by
  have : q * n ^ 2 / (a ^ 2) ^ 2 ≤ q * a ^ 2 / (a ^ 2) ^ 2 := by gcongr
  have e : 15 * q / a ^ 2 + q * a ^ 2 / (a ^ 2) ^ 2 = q / (a ^ 2 / 16) := by field_simp; ring
  linarith

theorem figure : Figure := fun G Q N h1 h2 h3 hN => by
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 2 ^ 128 := ⟨_, rfl⟩
  have pos : 0 < a := ha ▸ pow_pos two_pos _
  have e1 : (2 : ℝ) ^ 256 = a ^ 2 := by rw [ha, ← pow_mul]
  have e2 : (2 : ℝ) ^ 252 = a ^ 2 / 16 := by
    rw [← e1, eq_div_iff (by norm_num), show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_add]
  have n : (N : ℝ) ≤ a := by
    have : (N : ℝ) ≤ ((2 ^ 128 : ℕ) : ℝ) := Nat.cast_le.2 hN
    rwa [Nat.cast_pow, Nat.cast_ofNat, ← ha] at this
  unfold bound
  simp only [h1, h2, h3, Nat.cast_pow, Nat.cast_ofNat]
  rw [e1, e2]
  exact add_le_add_left (figure_core (Nat.cast_nonneg Q) (Nat.cast_nonneg N) pos n) _

/-- The simulator's step on a reply makes one call of the hash at most. -/
theorem advance_calls (o : G.FCall → Bool) (L : G.Lay) (v : G.View) (e : G.Str) {n : ℕ} (h : ∀ z, (o (.hash z)).toNat ≤ n) :
    (advance (R := FCall.Ans G) (fun z => call (FCall.hash z)) L v e).Calls o n := by
  unfold advance
  split
  · trivial
  · exact ⟨h _, fun _ => trivial⟩

theorem simulator_calls (o : G.FCall → Bool) (c : G.Call) (s : G.Sim) {n : ℕ}
    (h : ∀ y : G.FCall, match c, y with
      | .hash _, .hash _ | .fix _, .fix _ | .draw _, .draw _ | .result .., .result .. | .bits .., .bits ..
      | .start .., .start .. | .reply .., .hash _ | .verdict .., .judge .. => (o y).toNat ≤ n
      | _, _ => True) : (simulator c s).Calls o n := by
  cases c with
  | hash z => exact ⟨h (.hash z), fun _ => trivial⟩
  | fix k => exact ⟨h (.fix _), fun _ => trivial⟩
  | draw i => exact ⟨h (.draw i), fun _ => trivial⟩
  | result i ν => exact ⟨h (.result i ν), fun _ => trivial⟩
  | bits A pid => exact ⟨h (.bits A pid), fun _ => trivial⟩
  | start i ν x =>
    refine Prog.Calls.bind (b := 0) ((Prog.Calls.call _).mono (h (.start i ν x))) fun a => ?_
    split
    · exact fun _ => trivial
    · trivial
  | reply i ν e =>
    simp only [simulator]
    split
    · split_ifs
      · refine Prog.Calls.bind (b := 0) (advance_calls o _ _ e fun z => h (.hash z)) fun a => ?_
        split
        · trivial
        · exact fun _ => trivial
      · trivial
    · trivial
  | verdict i ν y =>
    simp only [simulator]
    split
    · split_ifs
      · trivial
      all_goals exact ⟨h (.judge ..), fun _ => trivial⟩
    · trivial

theorem simulatorCalls : SimulatorCalls := fun G c s =>
  simulator_calls _ c s fun y => by cases c <;> cases y <;> first | trivial | exact le_rfl

theorem forwards : Forwards := fun G s => by
  refine ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun i ν x => ⟨_, rfl, fun a => ?_⟩, fun k => ⟨_, rfl⟩,
    fun c => simulator_calls _ c s fun y => by cases c <;> cases y <;> first | trivial | exact le_rfl, fun c => ?_⟩
  · split
    · exact fun _ => trivial
    · trivial
  · cases c with
    | verdict i ν y =>
      simp only [simulator]
      split
      · split_ifs
        · trivial
        all_goals exact ⟨by simp, fun _ => trivial⟩
      · trivial
    | _ => exact simulator_calls _ _ s fun y => by cases y <;> first | trivial | exact le_rfl

end Pingo.Engine.Proof
