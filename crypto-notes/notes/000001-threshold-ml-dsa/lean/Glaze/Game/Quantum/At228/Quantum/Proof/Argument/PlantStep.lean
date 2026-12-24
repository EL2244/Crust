import Glaze.Game.Quantum.At228.Quantum.Proof.Argument.PlantBox
import Glaze.Game.Quantum.Proof.Argument.PlantStep
/-! # One more height is drawn -/
namespace Glaze.Game.At228.Quantum
export Glaze.Game.Quantum (own)
end Glaze.Game.At228.Quantum
namespace Glaze.Game.At228.Quantum.Argument.Plant
export Glaze.Game.Quantum.Argument.Plant (Ask Held Joins Lists Pair ask atop_none calls_find calls_note calls_rise find find_listed find_none game_eq isAsk listed noted noted_keeps point risen seen shift)
end Glaze.Game.At228.Quantum.Argument.Plant
namespace Glaze.Game.At228.Quantum.Argument.Plant.Ask
export Glaze.Game.Quantum.Argument.Plant.Ask (Ans isNode)
end Glaze.Game.At228.Quantum.Argument.Plant.Ask
namespace Glaze.Game.At228.Quantum.Argument.Tables
export Glaze.Game.Quantum.Argument.Tables (Has has_box has_layer layer mine_of_left near_squeeze near_trans val_congr val_le_calls)
end Glaze.Game.At228.Quantum.Argument.Tables
noncomputable section
namespace Glaze.Game.At228.Quantum.Argument.Plant
open Common hiding Vec box
open Common.Hop Function Classical Tables
open scoped ENNReal
open Reprogram (atop)
open JointTest.Quantum.Proof (up spends_up)
variable {s : ℕ → Bool × Dig} {c : ℕ → Dig} {j k m : ℕ} {T T' : Lists} {x : Pair} {g : Pair → Dig}

/-- With no new values the step is the box at its height. -/
theorem kept_le (l : j < 17) {B : Prog Ask Ask.Ans Bool} (sends : Law.Calls (!·.isNode) B m) :
    val (grows j g) (fun b _ => indB b) B (fun _ _ => none) ≤ val (Common.under (redrawn m false g) (stepping j)) (fun b _ => indB b) B
      ((fun _ _ => none, 0), 0, fun _ => none) := by
  refine val_le_calls _ (fun n T (u : (Lists × (Pair → Dig)) × Held) => u.1.1 = T ∧ u.2.2 = (fun _ => none) ∧ u.2.1 + n ≤ m ∧ ∀ x, find T x ≠ none → u.1.2 x = g x)
    (fun _ _ _ _ _ => by rfl) ?_ sends ?_
  swap; · exact ⟨rfl, rfl, by simp, fun x e => (e (find_none.2 fun _ _ => rfl)).elim⟩
  rintro (x | ⟨d, s⟩) n _ ⟨⟨T, A⟩, i, _⟩ F F' one ⟨rfl, rfl, count, inv⟩ rel
  · simp only [grows, Common.under, stepping, mean_map, mean_lawWith_map, law_find, mean_pure]
    exact rel _ _ _ ⟨rfl, rfl, count, inv⟩
  simp only [Ask.isNode, Bool.not_false, Bool.toNat_true] at one rel count inv
  simp only [grows, Common.under, mean_map]
  by_cases deep : j < min d 17
  · rw [mean_path s m false g deep _ _ (by dsimp only; omega), drawn_update (h := j) (by omega), mean_comm, min_eq_left deep.le]
    simp only [Bool.false_eq_true, if_false, mean_const, atop_none]
    refine mean_mono _ fun c _ => mean_mono _ fun a _ => ?_
    have inv' := noted_keeps (s := s) (k := j) (c := c) (c' := update c j a) inv fun h l => update_of_ne l.ne ..
    rw [show min d 17 - j = min d 17 - (j + 1) + 1 by omega, risen, update_self]
    have up : seen (listed s (update c j a) j T) g (point (s j) a) =
        shift (listed s (update c j a) j T) (noted s g c j A) (point (s j) a) + g (point (s j) a) := by
      have := inv' (point (s j) a)
      unfold seen atop shift
      cases e : find (listed s (update c j a) j T) (point (s j) a)
      · simp
      · simp [this (by simp [e])]
    rw [up]
    exact rel _ _ _ ⟨rfl, rfl, by dsimp only; omega, inv'⟩
  · rw [law_short s m false g deep, mean_map, min_eq_right (not_lt.1 deep), Nat.sub_self]
    exact mean_mono _ fun c _ => rel _ _ _ ⟨rfl, rfl, by dsimp only; omega, noted_keeps inv fun _ _ => rfl⟩
theorem drawn_two (l : j < 17) (φ : (ℕ → Dig) → ℝ≥0∞) : mean drawn φ =
    mean drawn fun c => mean (child j) fun a => mean (Common.unif Dig) fun y => φ (update (update c j a) (j + 1) y) := by
  rw [drawn_update (h := j + 1) (by omega), mean_comm, drawn_update (h := j) (by omega), mean_comm, child.eq_1 (j + 1), if_neg j.succ_ne_zero]
/-- With new values the step is the box at the next height. -/
theorem fresh_le (l : j < 17) {B : Prog Ask Ask.Ans Bool} (sends : Law.Calls (!·.isNode) B m) :
    val (Common.under (redrawn m true g) (stepping j)) (fun b _ => indB b) B ((fun _ _ => none, 0), 0, fun _ => none) ≤
      val (grows (j + 1) g) (fun b _ => indB b) B (fun _ _ => none) := by
  refine val_le_calls _ (fun n (u : (Lists × (Pair → Dig)) × Held) T' => u.2.1 + n ≤ m ∧ Joins j u.1.1 u.2.2 T')
    (fun _ _ _ _ _ => by rfl) ?_ sends ?_
  swap; · exact ⟨by simp, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  rintro (x | ⟨d, s⟩) n ⟨⟨T, A⟩, i, W⟩ T' F F' one ⟨count, join⟩ rel
  · simp only [grows, Common.under, stepping, mean_map, mean_lawWith_map, law_find, mean_pure, join.seen l]
    exact rel _ _ _ ⟨count, join⟩
  simp only [Ask.isNode, Bool.not_false, Bool.toNat_true] at one rel count join
  simp only [grows, Common.under, mean_map]
  by_cases deep : j < min d 17
  · rw [mean_path s m true g deep _ _ (by dsimp only; omega), show min (j + 1) (min d 17) = j + 1 by omega,
      drawn_two l fun c => F' _]
    simp only [if_true]
    refine mean_mono _ fun c _ => mean_mono _ fun a _ => ?_
    refine le_trans (mean_mono _ fun y _ => ?_) (mean_unif_equiv (Equiv.addLeft
      (shift (listed s (update c j a) j T) (noted s (atop W g) c j A) (point (s j) a))) _).le
    have join' : Joins j (listed s (update c j a) j T) (update W (point (s j) a) (some y)) (listed s (update (update c j a) (j + 1)
        (shift (listed s (update c j a) j T) (noted s (atop W g) c j A) (point (s j) a) + y)) (j + 1) T') := by
      refine ⟨fun h ne => ?_, fun h lt => ?_, fun x e => ?_⟩
      · simp only [listed, join.1 h ne, update_of_ne ne]
        by_cases a : 0 < h ∧ h ≤ j
        · rw [if_pos a, if_pos (by omega), update_of_ne (show h - 1 ≠ j + 1 by omega)]
        · rw [if_neg a, if_neg (by omega)]
      · rw [listed, if_neg (by omega), join.2.1 h lt]
      · rw [listed, if_pos (by omega), Nat.add_sub_cancel, update_of_ne j.succ_ne_self.symm, update_self, update_self]
        by_cases u : x = point (s j) a
        · subst u; simp [shift, e]
        · rw [update_of_ne u, update_of_ne u, join.2.2 x (find_listed e)]
    rw [join'.seen l, show atop (update W (point (s j) a) (some y)) g (point (s j) a) = y by simp [atop]]
    exact rel _ _ _ ⟨by dsimp only; omega, join'⟩
  · rw [law_short s m true g deep, mean_map, show min (j + 1) (min d 17) = min d 17 by omega, Nat.sub_self]
    refine mean_mono _ fun c _ => rel _ _ _ ⟨by dsimp only; omega, fun h ne => ?_, fun h lt => ?_, fun x e => ?_⟩
    · simp only [listed, join.1 h ne]
    · exact (if_neg (by omega)).trans (join.2.1 h lt)
    · rw [listed, if_neg (by omega), join.2.2 x (find_listed e)]

/-! ## The bound -/
def step (j : ℕ) : Layer Unit Ask.Ans Bool Unit (Redraw.Call.Reply (X := Pair) (S := Dig) Dig) Bool :=
  layer (V₀ := Nothing) (fun _ => .pure ()) (fun _ _ => none, 0) (fun x u => up (stepping j x u)) id
theorem has_step (j m : ℕ) (new : Bool) (B : Caller Ask.Ans) : Has (laws (fun _ : Empty => PMF.pure ()) fun _ : Pair => Common.unif Dig)
    ((Redraw.game Dig new m (1 / 2 ^ 512)).chance ((step j).run B)) fun g => val (Common.under (redrawn m new fun x => g (.inr x)) (stepping j))
      (fun b _ => indB b) (B ()) ((fun _ _ => none, 0), 0, fun _ => none) := by
  rw [game_eq]
  refine (has_layer (V₀ := Nothing) (fun _ => .pure ()) (fun _ _ => none, 0) (fun x u => up (stepping j x u)) id (fun _ => Common.unif Dig)
    (0, fun _ => none) (Rule.redrawHost m (1 / 2 ^ 512) new) B).congr fun g => val_congr (fun x u => ?_) (fun _ _ => rfl) _ _
  rw [Common.under, up, lawWith_via]
  simp only [lawWith_call]
  rfl
theorem has_grove (j : ℕ) (B : Caller Ask.Ans) : Has (laws (fun _ : Empty => PMF.pure ()) fun _ : Pair => Common.unif Dig)
    ((grove j).chance B) fun g => val (grows j fun x => g (.inr x)) (fun b _ => indB b) (B ()) fun _ _ => none :=
  ((has_box (fun _ => Common.unif Dig) (fun _ _ => none) (growing j) B).congr fun g =>
    val_congr (fixed_growing j g) (fun _ _ => rfl) _ _).route (V' := Two Nothing fun _ => Dig) Sum.inr (fun _ y => y) Sum.inr_injective
    fun _ => PMF.map_id _
theorem calls_path (j d s u) : Law.Calls isAsk (stepping j (.path d s) u) 17 := by
  refine calls_le (n := 0) (m := 17) (calls_sample _) (fun c => ?_) le_rfl
  by_cases deep : j < min d 17
  · refine calls_le (m := min d 17 - (j + 1) + 1) (calls_note ..) (fun A => ?_) (by omega)
    rw [if_pos deep]
    refine ⟨Nat.zero_le _, fun z => ⟨Nat.succ_pos _, fun y => Law.calls_map.2 ?_⟩⟩
    simpa [isAsk] using calls_rise s (calls_find _) _ _ _
  · exact calls_le (m := 0) (calls_note ..) (fun A => by rw [if_neg deep]; trivial) (by omega)
theorem near_step {v : Gains} {B : Caller Ask.Ans} (l : j < 17) (gains : v.Bounds Ask.isNode B) (sends : Sends Ask.isNode B m) :
    Near ((grove j).chance B) ((grove (j + 1)).chance B) (v.freshX 1 (17 * m) m (1 / 2 ^ 512)) (v.freshE 1 (17 * m) m (1 / 2 ^ 512)) := by
  have prof : (step j).Profile Ask.isNode isAsk id := by
    rintro (x | _) u hx
    · refine ⟨up ((find u.1 x).elim (ask x) pure), Hop.via_map .., fun k => ?_⟩
      cases find u.1 x; exacts [⟨rfl, le_rfl, fun _ => trivial⟩, trivial]
    · cases hx
  have own : (step j).Own Ask.isNode (onBelow isAsk) B (17 * m) := fun _ =>
    mine_of_left (L := step j) (fun _ => True) (fun _ k => 17 * k) (fun x u k hx _ => by
      obtain x | ⟨d, s⟩ := x
      · exact (hx rfl).elim
      · exact spends_up (Law.spends_of_calls (calls_path j d s u) (by omega) fun _ _ l => ⟨trivial, by omega⟩))
      (fun _ _ _ => trivial) (sends ()) trivial
  have pass := (passes _ _ _ _ _ _ _ _ (step j) _ _ _ prof).1 ⟨(fun _ _ => none, 0)⟩ B v _ own gains
  have := redraws Pair Dig Dig ((step j).run B) _ m (1 / 2 ^ 512) false (by positivity) (by convert pass using 2 with x; cases x <;> rfl)
  simp only [Gains.under, id, zero_add, one_mul] at this
  exact near_squeeze this ((has_grove j B).le (has_step j m false B) fun _ => kept_le l (sends ()))
    ((has_step j m true B).le (has_grove (j + 1) B) fun _ => fresh_le l (sends ()))
/-- All heights. -/
theorem near_grove {v : Gains} {B : Caller Ask.Ans} (gains : v.Bounds Ask.isNode B) (sends : Sends Ask.isNode B m) {x e : ℝ}
    (hx : v.freshX 1 (17 * m) m (1 / 2 ^ 512) = x) (he : v.freshE 1 (17 * m) m (1 / 2 ^ 512) = e) (x0 : 0 ≤ x) (e0 : 0 ≤ e) :
    Near ((grove 0).chance B) ((grove 17).chance B) (17 * x) (17 * e) := by
  have all (j : ℕ) (l : j ≤ 17) : Near ((grove 0).chance B) ((grove j).chance B) (j * x) (j * e) := by
    induction j with
    | zero => simp [Near]
    | succ j ih =>
      have := near_trans (ih (by omega)) (hx ▸ he ▸ near_step (by omega) gains sends) (chance_nonneg ..) (chance_nonneg ..) (by positivity) x0 e0
      simpa [add_mul] using this
  simpa using all 17 le_rfl

end Glaze.Game.At228.Quantum.Argument.Plant
