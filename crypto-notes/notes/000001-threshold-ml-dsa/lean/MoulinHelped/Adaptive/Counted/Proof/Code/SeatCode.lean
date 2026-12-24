-- Counterpart under static corruption: `MoulinHelped.Counted.Proof.Programs.SeatCode`.
import MoulinHelped.Adaptive.Counted.Proof.Code.Rep
open Common Cost Moulin.Proof
noncomputable section
set_option synthInstance.checkSynthOrder false
namespace MoulinHelped.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val
open Cost.Data (code)
variable {G : Setup} {k : Kit G} {α γ : Type} {E : Library} {v w : Val} {c c' c'' : Code} {a b m m' m'' n s β π : ℕ}

class Fair (G : Setup) : Prop where
  ok : G.Ok
  seats : G.n < 2 ^ 256
  home : ∀ j : Party G, G.committee j < 2 ^ 256
instance [h : Lends E G k β π] : Fair G := ⟨h.ok.1, by have := h.caps; omega, h.small⟩
theorem seat_size [h : Fair G] (j : Party G) : (code j).size ≤ 257 := size_le_of_lt (j.isLt.trans h.seats)
instance [Fair G] : _root_.Cost.Small (Party G) 257 := ⟨seat_size⟩
theorem point_le [h : Fair G] (j : Party G) : G.point j ≤ 128 := (h.ok.1 j).2
theorem card_on [h : Fair G] (ρ : ℕ) : #(G.members ρ) ≤ 128 := by
  have := card_le_card_of_injOn (t := Icc 1 128) G.point (fun j _ => by simpa using h.ok.1 j) (h.ok.2 ρ).1.injOn
  simpa using this
theorem on_large [h : Fair G] {ρ : ℕ} (e : ¬ ρ < 2 ^ 256) : G.members ρ = ∅ :=
  eq_empty_of_forall_notMem fun j u => e (by have := h.home j; simp [Setup.members] at u; omega)
theorem f_facts [h : Fair G] {ρ : ℕ} (e : (G.members ρ).Nonempty) :
    1 ≤ G.f ρ ∧ G.f ρ < G.threshold ρ ∧ G.threshold ρ ≤ #(G.members ρ) ∧ 2 * G.f ρ + 1 ≤ #(G.members ρ) ∧ #(G.members ρ) ≤ 128 := by
  rcases (h.ok.2 ρ).2.2 with u | u
  · exact absurd u e.ne_empty
  · exact ⟨u.1.1, u.1.2, (le_max_left ..).trans u.2.1, (le_max_right ..).trans u.2.1, card_on ρ⟩
theorem t_le [h : Fair G] {ρ : ℕ} (e : (G.members ρ).Nonempty) : 2 ≤ G.threshold ρ ∧ G.threshold ρ ≤ 128 ∧ ρ < 2 ^ 256 := by
  have := f_facts e
  exact ⟨by omega, by omega, by by_contra g; exact e.ne_empty (on_large g)⟩

instance : Inj (Finset (Party G)) := ⟨fun s t h => by
  have := Inj.out (α := List (Party G)) h; rw [← sort_toFinset s (· ≤ ·), this, sort_toFinset]⟩
instance : Inj KeyInfo := ⟨fun ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ h => by
  have := Inj.out (α := ℕ × ℕ × ℕ × Shared.Gauss.Key × Vec 6 Fq) h; simp_all⟩
instance : Inj Size := ⟨fun ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ h => by have := Inj.out (α := ℕ × ℕ × ℕ × Finset ℕ) (a₁ := (a, b, c, d)) (a₂ := (a', b', c', d')) h; simp_all⟩
instance : Inj (Task G) := ⟨fun x y h => by
  cases x <;> cases y
  all_goals first
    | (have := Inj.out (α := ℕ × ℕ) h; simp_all; done)
    | (have := Inj.out (α := ℕ × Finset (Party G) × KeyInfo × ℕ) h; simp_all; done)
    | (have := Inj.out (α := ℕ × Finset (Party G) × KeyInfo × Size) h; simp_all; done)
    | exact absurd (Val.num.inj (Val.pair.inj h).1) (by simp)⟩
instance : Inj Output := ⟨fun x y h => by cases x <;> cases y <;> simp_all [code]⟩
instance : Inj Use := ⟨fun x y h => by
  cases x <;> cases y
  all_goals first
    | rfl
    | (have := Inj.out (α := ℕ × Bool) h; simp_all)
    | (have := Inj.out (α := ℕ × Fin 32) h; simp_all)
    | (simp [code] at h)⟩
instance : _root_.Cost.Small Use 11 := ⟨fun x => by
  cases x with
  | point b => cases b <;> decide
  | deal b => cases b <;> decide
  | opening i => revert i; decide
  | rounding => decide
  | online => decide⟩
theorem set_size [Fair G] (s : Finset (Party G)) : (code s).size ≤ #s * 258 + 1 := by
  have := list_size (l := s.sort (· ≤ ·)) fun j _ => seat_size j; rwa [length_sort] at this
end MoulinHelped.Adaptive.Code
