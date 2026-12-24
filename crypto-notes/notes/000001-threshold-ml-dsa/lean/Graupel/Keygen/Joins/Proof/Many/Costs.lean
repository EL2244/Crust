import Graupel.Keygen.Joins.Statement.Many
import Graupel.Keygen.Links.Proof.ManyCosts
/-! # The calls of the reduction from many key generations to one -/
noncomputable section
namespace Graupel.Keygen.Links.Joins
open Classical Finset Function Common Whole _root_.Graupel.Keygen.Joins
open Graupel.Proof.Whole (sided costs_add costs_le costs_map costs_then costs_ite costs_elim costs_each costs_via costs_serve costs_drawn
  costs_call costs_of_calls)
namespace Many
open Links.Many (costs_plus low mid low_below mid_step)
variable {Λ : Tools} {T N : ℕ} {C : Finset Party} {loads : Table → Prop} {α : Type} {F : After Λ.Hist α} {a b c k : ℕ}
abbrev Costs {Q α : Type} {R : Q → Type} (w : Q → ℕ) (p : Prog Q R α) (n : ℕ) : Prop := Graupel.Proof.Whole.Costs w p n

variable (a b c) in
/-- A message weighs c. -/
def rate (x : Call Λ F ⊕ Names) : ℕ := a * (isOracle x).toNat + b * (isHash x).toNat + c * (isMessage x).toNat
theorem low_answer (l : 3 * a + 128 * b ≤ k) {n} (x : Call Λ F) (f : x.Fits n) (y) :
    Costs (low a b) ((wire Λ T N C loads F).answer x y) (rate a b k (.inl x)) := by
  obtain ⟨⟨s, g, e⟩, w⟩ := y
  refine costs_map (costs_serve (w := mid a b) low_below ?_ w)
  rcases x with x | z | x | ⟨i, o⟩
  · exact f.elim
  · exact ⟨by simp [mid, rate, isOracle, isHash], fun _ => trivial⟩
  · exact ⟨by simp [mid, rate, isOracle, isHash], fun _ => trivial⟩
  · exact costs_ite (fun _ => trivial) (costs_then (mid_step ..) (by simp [rate, isOracle, isHash, isMessage]; omega))
theorem rate_outside (z) : Costs (sided (rate a b c) 0) (outside Λ F z) (low a b z) := by
  rcases z with (z | z) | z <;> exact ⟨by simp [rate, Links.Many.low, isOracle, isHash, isMessage], fun _ => trivial⟩
variable {Q g : ℕ}
theorem rate_guessing (l : 3 * a + 128 * b ≤ k) (l' : c ≤ k) (x u) : Costs (sided (rate a b c) 0) (guessing Λ T N C loads F Q g x u)
    (a * (among' isOracle x).toNat + b * (among' isHash x).toNat + k * (among' isMessage x).toNat) := by
  have pass (x : Call Λ F ⊕ Names) : rate a b c x ≤ rate a b k x := Nat.add_le_add_left (Nat.mul_le_mul_right _ l') _
  rcases x with (z | n | ⟨n, x⟩ | x) | σ
  · refine costs_then (rate_outside _) ?_
    rcases z with z | z <;> simp [among', Links.Many.low, isOracle, isHash, isMessage]
  · trivial
  · simp only [guessing]
    split_ifs with f
    swap; · trivial
    split
    exacts [costs_map (costs_via rate_outside (costs_map (low_answer l x f _))), ⟨pass _, fun _ => trivial⟩, trivial]
  · exact ⟨pass _, fun _ => trivial⟩
  · exact costs_ite (fun _ => trivial) (costs_ite (fun _ => ⟨pass _, fun _ => trivial⟩) fun _ _ => trivial)
theorem rate_atRun (l : 3 * a + 128 * b ≤ k) (l' : c ≤ k) {A : (many Λ T N C loads F Q).Adversary} {qH q M : ℕ}
    (h : Law.Calls (among' isOracle) (A ()) qH) (h' : Law.Calls (among' isHash) (A ()) q) (h'' : Law.Calls (among' isMessage) (A ()) M) :
    Costs (rate a b c) (atRun g A ()) (a * qH + b * q + k * M) := by
  refine costs_map (costs_serve (w := sided (rate a b c) 0) (fun x t => ?_) (costs_map (costs_serve (rate_guessing l l')
    (costs_plus (costs_plus (costs_of_calls h fun _ => le_rfl) (costs_of_calls h' fun _ => le_rfl)) (costs_of_calls h'' fun _ => le_rfl)) _)) _)
  rcases x with x | z
  · exact ⟨le_rfl, fun _ => trivial⟩
  · unfold keeps; dsimp only; split; exacts [trivial, fun _ _ => trivial]
end Many
open Joins.Many in
theorem guessCosts : GuessCosts := fun _ _ _ _ _ _ _ _ _ _ _ _ _ h h' h'' =>
  ⟨by simpa using (rate_atRun (a := 1) (b := 0) (c := 0) (k := 3) le_rfl (Nat.zero_le _) h h' h'').calls fun _ => by simp [rate],
    by simpa using (rate_atRun (a := 0) (b := 1) (c := 0) (k := 128) le_rfl (Nat.zero_le _) h h' h'').calls fun _ => by simp [rate],
    by simpa using (rate_atRun (a := 0) (b := 0) (c := 1) (k := 1) (Nat.zero_le _) le_rfl h h' h'').calls fun _ => by simp [rate]⟩
end Graupel.Keygen.Links.Joins
