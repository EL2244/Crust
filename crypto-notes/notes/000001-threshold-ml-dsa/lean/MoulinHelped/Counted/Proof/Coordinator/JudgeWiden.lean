import MoulinHelped.Counted.Proof.Coordinator.JudgeBase
import MoulinHelped.Proof.Packed.BoundWiden
open Cost MoulinHelped.Packed
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinHelped.Counted.Cheaters
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val MoulinHelped.Counted.Programs
open Cost.Data (code)
variable {G : Setup} {ρ : ℕ}

def widened (ρ : ℕ) (W : List (Party G)) : _root_.Cost.Rep (List (Party G) × ℕ × ℕ) := fun y w =>
  _root_.Cost.both (seatsOn ρ 128) (_root_.Cost.both (upto 63) (upto 128)) y w ∧ y.1.Pairwise (· < ·) ∧ W <+: y.1 ∧
    (y.2.1 = 0 ∧ y.2.2 = 0 ∧ y.1 = W ∨ 2 ≤ y.2.1 ∧ 2 * (G.f ρ + y.2.1 - 1) + 1 ≤ y.1.length ∧ y.2.2 = W.length)
namespace Judge
theorem widen_facts [Fair G] {p : Selector G} {W : List (Party G)} (n : Neat ρ p) (h : W <+: p.allowed) : let y := p.widen ρ W
    (y.1.length ≤ 128 ∧ y.2.1 ≤ 63 ∧ y.2.2 ≤ 128) ∧ (∀ j ∈ y.1, j ∈ G.members ρ) ∧ y.1.Pairwise (· < ·) ∧ W <+: y.1 ∧
    (y.2.1 = 0 ∧ y.2.2 = 0 ∧ y.1 = W ∨ 2 ≤ y.2.1 ∧ 2 * (G.f ρ + y.2.1 - 1) + 1 ≤ y.1.length ∧ y.2.2 = W.length) := by
  obtain ⟨h₁, h₂⟩ := Bound.widen_between (ρ := ρ) p h
  have l := on_length n.allowed.2 (n.allowed.1.imp ne_of_lt)
  have l₀ : (p.widen ρ W).2.1 ≤ 63 := by
    unfold Selector.widen; dsimp only; split_ifs with e; · simp
    have := (Bound.per_per (m := (p.allowed.length + 1 - 2 * G.f ρ) / 2) (by omega)).2
    dsimp only; omega
  have l₁ := h.length_le; have l₂ := h₂.length_le
  refine ⟨?_, fun j g => n.allowed.2 j (h₂.subset g), n.allowed.1.sublist h₂.sublist, h₁, ?_⟩ <;>
    rcases Bound.widen_cases (ρ := ρ) p W with e | ⟨k, e, e₁, e₂⟩ <;> rw [e] at l₀ l₂ ⊢ <;> dsimp only at l₀ l₂ ⊢
  · omega
  · omega
  · exact .inl ⟨rfl, rfl, rfl⟩
  · refine .inr ⟨e₁, ?_, rfl⟩
    rw [List.length_take]; omega
theorem widen_code (k : Kit G) : Made (2 ^ 12) fun c => ∀ E β π [Lends E G k β π] ρ (p : Selector G) W a u w,
    home ρ a → planner ρ p u → picked ρ p W w → Ev E (pair a (pair u w)) (p.widen ρ W) (widened ρ W) c (2 ^ 23 + 2 ^ 2 * π) :=
  ⟨_, fun E β π _ ρ p W a u w h₁ h₂ h₃ => by
    have F := widen_facts h₂.neat h₃.2.2.2.2
    have inner (s : Val) (hs : home (G.f ρ) s) :=
      have : Has home (G.f ρ) s := ⟨hs⟩; have : Has (planner ρ) p u := ⟨h₂⟩; have : Has (many seat 128) W w := ⟨seats_of h₃.1.1⟩
      let most := (p.allowed.length + 1 - 2 * G.f ρ) / 2; let c := (256 + most - 1) / most
      have g := (inferInstance : Ev E (pair (pair u w) s) (if G.f ρ < 3 ∨ most < 2 then (W, 0, 0) else (p.allowed.take (max W.length
        (2 * (G.f ρ + (256 + c - 1) / c) - 1)), (256 + c - 1) / c, W.length)) _ _ _).as (e' := p.widen ρ W) (r' := widened ρ W) fun _ g =>
        ⟨⟨⟨cnts_of g.1 F.1.1, F.2.1⟩, ⟨g.2.1.1, F.1.2.1⟩, g.2.2.1, F.1.2.2⟩, F.2.2⟩
      Ev.le (n := 2 ^ 22) g (by decide +kernel)
    have : Has home ρ a := ⟨h₁⟩; have := h₃.manned
    have g := ((⟨_, 1, rfl, rfl, le_rfl⟩ : Ev E (pair a (pair u w)) () (fun _ x => x = pair u w) .snd 1).two
      ((Ev.want : Ev E (pair a (pair u w)) (G.f ρ) (upto 63) _ _).as (r' := home) fun _ q => sized_le (by decide +kernel) (upto_sized q))).comp fun _ ⟨_, s, e, e', q⟩ => e ▸ e' ▸ inner s q
    exact g.le (by omega), Sized.out.trans (by decide +kernel)⟩
end Judge
end MoulinHelped.Counted.Cheaters
