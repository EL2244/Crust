import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Shared.Games.Base.Mean
import Shared.Gauss.Hints.HintRing
import Moulin.Model.Window.Defs
import MoulinMajority.Model.IdealSigner
import MoulinMajority.Model.Task
noncomputable section
namespace MoulinMajority.AllKeys
open Classical Finset Function Shared.Games Common Moulin.Proof MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Common (Game Layer Nothing)
variable (C : Caps)

def untried (k : KeyState) : KeyState := { k with tries := ⟨[], []⟩ }
theorem step_untried {x : Step} (hx : ∀ u, x ≠ .use u) (k : KeyState) :
    step C x (untried k) = Option.map (fun r => (r.1, untried r.2)) <$> step C x k := by
  obtain ⟨cls, s, runs, shown, live, tries⟩ := k
  cases x with
  | use u => exact (hx u rfl).elim
  | mask j rid => dsimp only [untried]; simp only [step]; split_ifs <;> rfl
  | seed j => dsimp only [untried]; simp only [step]; rcases List.lookup j runs with _ | ⟨rid, D, _ | ω, Xi⟩ <;> rfl
  | sums j => dsimp only [untried]; simp only [step]; rcases List.lookup j runs with _ | ⟨rid, D, _ | ω, _ | Xi⟩ <;> rfl
  | publish =>
    dsimp only [untried]; simp only [step]
    rcases List.lookup 0 runs with _ | ⟨rid, D, _ | ω, Xi⟩ <;> rcases shown with _ | sh <;> rfl
theorem step_runs {x : Step} (hx : x ≠ .publish) (hx' : ∀ u, x ≠ .use u) (k : KeyState) :
    step C x k = Option.map (fun r => (r.1, { k with runs := r.2.runs })) <$> step C x k := by
  obtain ⟨cls, s, runs, shown, live, tries⟩ := k
  cases x with
  | use u => exact (hx' u rfl).elim
  | publish => exact (hx rfl).elim
  | mask j rid => simp only [step]; split_ifs <;> rfl
  | seed j => simp only [step]; rcases List.lookup j runs with _ | ⟨rid, D, _ | ω, Xi⟩ <;> rfl
  | sums j => simp only [step]; rcases List.lookup j runs with _ | ⟨rid, D, _ | ω, _ | Xi⟩ <;> rfl
theorem answer_untried (x : Call) (hx : ∀ κ u, x ≠ .under κ (.use u)) (l : List KeyState) :
    answer C (step C) x (l.map untried) = (fun r => (r.1, r.2.map untried)) <$> answer C (step C) x l := by
  rcases x with z | cls | ⟨κ, y⟩
  · rfl
  · simp only [answer, List.length_map]
    split_ifs
    · simp only [Functor.map_map, List.map_append, List.map_cons, List.map_nil]; rfl
    · rfl
  · have hy : ∀ u, y ≠ .use u := fun u e => hx κ u (by rw [e])
    simp only [answer, List.getElem?_map]
    rcases l[κ]? with _ | k
    · rfl
    · simp only [Option.map_some, step_untried C hy k, Functor.map_map]
      congr 1; funext r; rcases r with _ | r <;> simp [List.map_set]

theorem sum_getD {α : Type} (l : List α) (F : α → ℕ) :
    (l.map F).sum = ∑ i ∈ range l.length, (l[i]?.map F).getD 0 := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.length_cons, sum_range_succ', List.map_cons, List.sum_cons, ih, add_comm]; simp
theorem sum_erase {α : Type} (l : List α) (F : α → ℕ) {i : ℕ} (h : i < l.length) :
    ((l.eraseIdx i).map F).sum + F l[i] = (l.map F).sum := by
  conv_rhs => rw [← List.take_append_drop i l, List.drop_eq_getElem_cons h]
  rw [List.eraseIdx_eq_take_drop_succ]
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  omega
end MoulinMajority.AllKeys
