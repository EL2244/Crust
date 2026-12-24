import KeyMoves.Proof.CoinMove
import KeyMoves.Proof.RunsTrue
import KeyMoves.Proof.RowsOfRuns
import KeyMoves.Proof.TruePoints
import KeyMoves.Proof.Ends

/-! # False rows and cells are rare -/
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} {D : Design T} {C : Picks T} {k : ℕ → T.V} {e₁ e₂ e₃ : ℝ} {α : Type}

theorem runs_rare (hD : D.Ok e₁ e₂ e₃) (hC : C.Ok D) {A : Environment T α} (hA : NoDraw A) {q : ℕ} (hq : Law.Calls Act.opensCoin A q) {I}
    (hI : Covers I (course D C A)) : eager I (course D C A) (fun b _ => ¬ RunsTrue D (statesOf b)) ≤ q * 128 ^ 2 * e₁ := by
  classical
  rw [mul_assoc]
  let W (i : ℕ) (b : α × (State T × (ℕ → T.V)) × List (Act T × State T × (ℕ → T.V))) : Prop := ∃ later x z ys, b.2.2 = later ++ (x, z) :: ys ∧
    x.opensCoin = true ∧ (ys.map (·.1)).countP Act.opensCoin = i ∧ LuckyCall D (some x) z.1 (ys.map (·.2.1))
  have cut (t) (later : List (Act T)) (x ys) : ∃ l, history (keyed (real D C)) ({}, 0) t (later ++ x :: ys) =
      l ++ (x, stateAfter (keyed (real D C)) ({}, 0) t ys) :: history (keyed (real D C)) ({}, 0) t ys ∧ l.length = later.length := by
    induction later with
    | nil => exact ⟨[], rfl, rfl⟩
    | cons y later ih => obtain ⟨l, a, b⟩ := ih; exact ⟨_ :: l, congrArg _ a, congrArg (· + 1) b⟩
  refine le_trans (eager_mono fun t b e w => ⟨b, e, ?_⟩) (eager_exists q (fun i b _ => W i b) fun i _ => ?_)
  · have calls := noting_calls hq e
    obtain ⟨xs, a, -, -, a₂⟩ := course_val e
    rw [a₂] at w
    by_contra no
    refine w (runs_true hD fun later x ys split hx st tr hs lucky => no ?_)
    obtain ⟨l, hl, -⟩ := cut t later x ys
    have hb : b.2.2 = history (keyed (real D C)) ({}, 0) t xs := congrArg (·.2.2) a
    have st' := statesOf_history (D := D) (C := C) t b.1 (xs := xs) (ys := ys) ⟨later ++ [x], by simp [split]⟩
    rw [hs] at st'
    obtain ⟨rfl, rfl⟩ := List.cons.inj st'
    refine ⟨ys.countP Act.opensCoin, ?_, l, x, _, _, by rw [hb, split, hl], hx, by rw [history_acts], lucky⟩
    rw [hb, history_acts, split] at calls
    simp only [List.countP_append, List.countP_cons, hx, if_true] at calls
    omega
  · have hG := upTo_noDraw Act.opensCoin hA i
    obtain ⟨J, hJ⟩ := exists_cover (G := course D C (upTo Act.opensCoin A i)) (serve_noDraw real_keyed_hosts hG _ _)
    rw [eager_cover hI (hI.mono (subset_union_left (s₂ := J)))]
    refine le_trans (eager_mono ?_) (luckyCall_rare hD hC (hJ.mono subset_union_right))
    rintro t b e ⟨later, x, z, ys, split, hx, rfl, lucky⟩
    obtain ⟨xs, a, -⟩ := course_val e
    have hb : b.2.2 = history (keyed (real D C)) ({}, 0) t xs := congrArg (·.2.2) a
    have acts : xs = later.map (·.1) ++ x :: ys.map (·.1) := by simpa [hb] using congrArg (List.map (·.1)) split
    obtain ⟨l, hl, len⟩ := cut t (later.map (·.1)) x (ys.map (·.1))
    rw [← acts, ← hb, split] at hl
    obtain ⟨-, same⟩ := List.append_inj hl (by simpa using len.symm)
    obtain ⟨e₁, e₂⟩ := List.cons.inj same
    rw [a, acts] at e
    refine ⟨_, upTo_val real_keyed_hosts e hx, ?_⟩
    dsimp only
    rwa [← e₂, ← (Prod.mk.inj e₁).2]
theorem rows_rare (hD : D.Ok e₁ e₂ e₃) (hC : C.Ok D) {A : Environment T α} (hA : NoDraw A) {q : ℕ} (hq : Law.Calls Act.opensCoin A q) {I}
    (hI : Covers I (course D C A)) :
    eager I (course D C A) (fun b _ => ¬ (RowsTrue D C b.2.1.2 (statesOf b) ∧ CellsTrue D (statesOf b))) ≤ q * 128 ^ 2 * e₁ := by
  refine le_trans (eager_mono fun t b e w => ⟨b, e, fun g => w ?_⟩) (runs_rare hD hC hA hq hI)
  obtain ⟨xs, -, a₁, -, a₂⟩ := course_val e
  rw [a₂] at g; rw [a₁, a₂]
  exact ⟨rows_of_runs hD hC (states_on ..).trace g, cells_of_runs hD (states_on ..).trace g⟩
theorem truePoints : TruePoints := fun T D C e₁ e₂ e₃ q A hD hC hq => by
  obtain ⟨A', hA, c, h⟩ := fix_draws_then (noting (keyed (real D C))) (({}, 0), []) pure
    (fun b => ¬ (TrueState D C b.2.1.2 (statesOf b) ∧ TrueRows D (statesOf b))) A
  have hG : NoDraw (course D C A') := serve_noDraw real_keyed_hosts hA _ _
  obtain ⟨I, hI⟩ := exists_cover hG
  rw [bind_pure, bind_pure, lazy_eager hG hI] at h
  refine h.trans (le_trans (eager_mono fun t b e w => ⟨b, e, fun g => w ?_⟩) (rows_rare hD hC hA (c _ _ hq) hI))
  exact ⟨g.1.always (course_trace e), g.2.always hD (course_trace e)⟩

end KeyMoves
