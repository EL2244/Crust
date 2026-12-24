import MoulinMajority.Counted.Proof.Coordinator.JudgePick
import MoulinMajority.Counted.Proof.Coordinator.JudgeTrue
import MoulinMajority.Counted.Proof.Coordinator.JudgeWiden
open Cost
noncomputable section
set_option linter.unusedVariables false
set_option synthInstance.checkSynthOrder false
set_option exponentiation.threshold 400
namespace MoulinMajority.Counted.Cheaters
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common MoulinMajority.Counted.Programs MoulinMajority.Counted.Cheaters.Judge
open Cost.Data (code)
variable {G : Setup} {k : Kit G} {E : Library} {v : Val} {c c' c'' d : Code} {m m' m'' j β π b ψ ρ N : ℕ} {z : ℕ → Search G}

theorem planner_start : planner ρ ({} : Selector G) (tuple [num 0, num 0, num 0, num 0, num 0, num 0, num 0, num 0, num 0]) :=
  ⟨_, _, _, _, _, _, rfl, ⟨⟨many_nil.2 rfl, by simp⟩, .nil⟩, ⟨⟨many_nil.2 rfl, by simp⟩, .nil⟩, ⟨⟨many_nil.2 rfl, by simp⟩, .nil⟩,
    ⟨⟨many_nil.2 rfl, by simp⟩, .nil⟩, ⟨many_nil.2 rfl, by simp⟩, ⟨many_nil.2 rfl, by simp⟩, .nil⟩
theorem ev_failed {p : Selector G} (h : Ev E v p (planner ρ) c m) : Ev E v p.failed (sized 2) (.comp (placeCode 7) c) (m + 16) := evFailed
theorem signed_made : Made 128 fun c => ∀ (G : Setup) E ρ (p : Selector G) w, planner ρ p w →
    Ev E w { p with failed := false } (planner ρ) c 128 :=
  ⟨.pair (placeCode 0) (.pair (placeCode 1) (.pair (placeCode 2) (.pair (placeCode 3) (.pair (placeCode 4) (.pair (placeCode 5)
    (.pair (placeCode 6) (.pair (.num 0) (.pair (placeCode 8) (.num 0))))))))), fun _ _ _ _ _ ⟨a, b, c, d, e, f, g, h⟩ => by
    subst g
    refine ⟨tuple [a, b, c, d, e, code _, code _, num 0, f], 77, ?_, ⟨a, b, c, d, e, f, rfl, h⟩, by decide⟩
    simp only [run, run_place]; rfl, by decide +kernel⟩
theorem some_made : Made 128 fun c => ∀ (G : Setup) E ρ (y : Finding G) w, found ρ y w → Ev E w y.Nonempty (sized 2) c 128 := some_code
instance {y : Finding G} [h : Ev E v y (found ρ) c m] : Ev E v y.Nonempty (sized 2) (.comp some_made.code c) (m + 128 + 1) :=
  h.comp (some_made.spec G E ρ y)

theorem pick_made (k : Kit G) : Made (2 ^ 15) fun c => ∀ E β π [Lends E G k β π] (z : ℕ → Search G) b ψ [Searches E z b ψ] ρ i (p : Selector G) a u w,
    home ρ a → sized b i u → planner ρ p w →
    Ev E (pair a (pair u w)) (p.pick ρ (z i)) (picking ρ) c (2 ^ 40 + 2 ^ 4 * π + 2 ^ 9 * ψ) := pick_code k
theorem ev_pick [Lends E G k β π] [Searches E z b ψ] {i : ℕ} {p : Selector G} (h : Ev E v ρ home c m) (h' : Ev E v i (sized b) c' m')
    (h'' : Ev E v p (planner ρ) c'' m'') : Ev E v (p.pick ρ (z i)) (picking ρ) (.comp (pick_made k).code (.pair c (.pair c' c'')))
      (m + (m' + m'' + 1) + 1 + (2 ^ 40 + 2 ^ 4 * π + 2 ^ 9 * ψ) + 1) :=
  (h.two (h'.two h'')).comp fun _ ⟨a, _, e, g, u, w, e', g', g''⟩ => e ▸ e' ▸ (pick_made k).spec E β π z b ψ ρ i p a u w g g' g''
theorem widen_made (k : Kit G) : Made (2 ^ 12) fun c => ∀ E β π [Lends E G k β π] ρ (p : Selector G) W a u w,
    home ρ a → planner ρ p u → picked ρ p W w → Ev E (pair a (pair u w)) (p.widen ρ W) (widened ρ W) c (2 ^ 23 + 2 ^ 2 * π) := widen_code k
theorem ev_widen [Lends E G k β π] {p : Selector G} {W : List (Party G)} (h : Ev E v ρ home c m) (h' : Ev E v p (planner ρ) c' m')
    (h'' : Ev E v W (picked ρ p) c'' m'') : Ev E v (p.widen ρ W) (widened ρ W) (.comp (widen_made k).code (.pair c (.pair c' c'')))
      (m + (m' + m'' + 1) + 1 + (2 ^ 23 + 2 ^ 2 * π) + 1) :=
  (h.two (h'.two h'')).comp fun _ ⟨a, _, e, g, u, w, e', g', g''⟩ => e ▸ e' ▸ (widen_made k).spec E β π ρ p W a u w g g' g''
theorem note_made (k : Kit G) : Made (2 ^ 18) fun c => ∀ E β π [Lends E G k β π] ρ (p : Selector G) S y a u t w,
    home ρ a → planner ρ p u → seatsOn ρ 128 S t → S ≠ [] → S.Nodup → (∀ i ∈ S, i ∉ p.suspects) → found ρ y w →
    Ev E (pair a (pair u (pair t w))) (p.note ρ S y) (planner ρ) c (2 ^ 49 + 2 ^ 46 + 2 ^ 10 * π) := note_code k
theorem ev_note [Lends E G k β π] {p : Selector G} {S : List (Party G)} {y : Finding G} (h : Ev E v ρ home c m)
    (h' : Ev E v p (planner ρ) c' m') (h'' : Ev E v S (seatsOn ρ 128) c'' m'') (e₀ : S ≠ []) (e : S.Nodup) (e' : ∀ i ∈ S, i ∉ p.suspects)
    (g : Ev E v y (found ρ) d j) : Ev E v (p.note ρ S y) (planner ρ) (.comp (note_made k).code (.pair c (.pair c' (.pair c'' d))))
      (m + (m' + (m'' + j + 1) + 1) + 1 + (2 ^ 49 + 2 ^ 46 + 2 ^ 10 * π) + 1) :=
  (h.two (h'.two (h''.two g))).comp fun _ ⟨a, _, e₁, g₁, u, _, e₂, g₂, t, w, e₃, g₃, g₄⟩ =>
    e₁ ▸ e₂ ▸ e₃ ▸ (note_made k).spec E β π ρ p S y a u t w g₁ g₂ g₃ e₀ e e' g₄
end MoulinMajority.Counted.Cheaters
