import Moulin.Clock
import Moulin.Hidden
import Moulin.Wiped
/-! Controls: the premise on windows can hold and can fail, the true bytes of a share win, and a store that keeps a secret is not wiped. -/
namespace Threshold.Moulin
open Classical
/-- One corrupt party, and both honest parties act in second processes, one window apart. -/
def W3 : Num → Com := fun _ => ⟨3, 1, 3, [0]⟩
theorem calm_apart : Calm W3 ⟨1, 5⟩ { acts := [((0, 1), 0), ((0, 2), 5)] } := by
  intro d u
  have e : List.range (W3 d).N = [0, 1, 2] := rfl
  rw [e]
  simp only [List.filter]
  split <;> split <;> split <;> simp_all [W3] <;> omega
theorem not_calm : ¬ Calm W3 ⟨1, 5⟩ { acts := [((0, 1), 0), ((0, 2), 4)] } := fun h => by
  have := h 0 0
  have e : List.range (W3 0).N = [0, 1, 2] := rfl
  rw [e, List.filter_eq_self.2] at this
  · exact absurd this (by decide)
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · simp [W3]
    · exact decide_eq_true (.inr ⟨0, by decide, by decide, by simp⟩)
    · exact decide_eq_true (.inr ⟨4, by decide, by decide, by simp⟩)
theorem found_share {Q σ : Type} (m : Machine Q σ) (W : Num → Com) (w : World σ) (l : List (Past σ)) (h : ¬ w.NoGood W) (o : Guess) {z}
    (e : (w.files.filter (·.1 = o.1))[o.2.1]? = some z) {x pk} (hx : x ∈ l) (c : x.P.who.1 = o.1.1) (r : x.Reports m (nameIn z) pk)
    (s : o.2.2.nat = z.2.2.take 5760) : found m W (w, l) o := .inr ⟨h, z, e, ⟨x, hx, c, pk, r⟩, .inl s⟩
/-- Without a report, nothing is found. -/
theorem found_needs {Q σ : Type} (m : Machine Q σ) (W : Num → Com) (w : World σ) (h : w.flag = false) (o : Guess) : ¬ found m W (w, []) o :=
  fun f => f.elim (fun a => by rw [show w.flag = true from a] at h; cases h) fun ⟨_, _, _, ⟨_, hx, _⟩, _⟩ => nomatch hx
theorem not_wiped : ¬ Wiped ([6], [1]) := fun h => absurd (h.2.2 (.inr (.inr rfl)) 0 (by decide) (by decide)) (by decide)
end Threshold.Moulin
