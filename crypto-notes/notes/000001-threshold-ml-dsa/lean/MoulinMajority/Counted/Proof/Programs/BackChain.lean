import MoulinMajority.Counted.Proof.Programs.BackCode
import MoulinMajority.Counted.Proof.Programs.Rep
open Cost
noncomputable section
set_option linter.unusedVariables false
namespace MoulinMajority.Counted.Programs.Back
open Classical Finset Shared.Games Shared.GamesMoulin Cost.Val MoulinMajority
open Cost.Data (code)
variable {β : Type} {r : _root_.Cost.Rep β} {b n : ℕ}

def ends : List (ℕ × ℕ × ℕ) := [
  (21, 854, 43), (20, 573, 41), (21, 539, 43), (20, 780, 40), (21, 533, 42), (20, 1012, 39), (20, 717, 43), (20, 847, 38), (20, 653, 43),
  (19, 829, 40), (20, 603, 43), (19, 766, 40), (20, 563, 43), (19, 715, 40), (20, 530, 43), (19, 673, 40), (20, 1002, 42), (19, 637, 40),
  (20, 953, 42), (19, 606, 40), (20, 910, 42), (19, 579, 40), (20, 872, 42), (19, 555, 40), (20, 838, 42), (19, 534, 40), (20, 808, 42),
  (19, 515, 40), (20, 780, 42), (19, 994, 39), (20, 755, 42), (19, 962, 39), (20, 732, 42), (19, 933, 39), (20, 710, 42), (19, 906, 39),
  (20, 691, 42), (19, 882, 39), (20, 672, 42), (19, 858, 39), (20, 655, 42), (19, 837, 39), (20, 639, 42), (19, 817, 39), (20, 624, 42),
  (19, 798, 39), (20, 610, 42), (19, 780, 39), (20, 596, 42), (19, 763, 39), (20, 584, 42), (19, 747, 39), (20, 571, 42), (19, 732, 39),
  (20, 560, 42), (19, 718, 39), (20, 549, 42), (19, 704, 39), (20, 539, 42), (19, 691, 39), (20, 529, 42), (19, 678, 39), (20, 519, 42),
  (19, 667, 39), (20, 1020, 41), (19, 655, 39), (20, 1002, 41), (19, 644, 39), (20, 985, 41), (19, 634, 39), (20, 969, 41), (19, 624, 39),
  (20, 954, 41), (19, 614, 39), (20, 938, 41), (19, 605, 39), (20, 924, 41), (19, 596, 39), (20, 910, 41), (19, 587, 39), (20, 896, 41),
  (19, 578, 39), (20, 883, 41), (19, 570, 39), (20, 871, 41), (19, 562, 39), (20, 858, 41), (19, 555, 39), (20, 846, 41), (19, 547, 39),
  (20, 835, 41), (19, 540, 39), (20, 824, 41), (19, 533, 39), (20, 813, 41), (19, 526, 39), (20, 802, 41), (19, 520, 39), (20, 792, 41),
  (19, 513, 39), (20, 781, 41), (19, 1014, 38), (20, 772, 41), (19, 1002, 38), (20, 762, 41), (19, 990, 38), (20, 753, 41), (19, 978, 38),
  (20, 744, 41), (19, 967, 38), (20, 735, 41), (19, 956, 38), (20, 726, 41), (19, 945, 38), (20, 717, 41), (19, 935, 38), (20, 709, 41),
  (19, 924, 38), (20, 701, 41), (19, 914, 38), (20, 693, 41), (19, 905, 38), (20, 685, 41), (19, 895, 38), (20, 677, 41), (19, 885, 38)]
def len (n : ℕ) : ℕ := (ends.getD n (1, 0, 0)).1
def tip (n : ℕ) : ℕ := (ends.getD n 0).2.1 * 2 ^ (ends.getD n 0).2.2
def chain (n : ℕ) : List ℕ := Moulin.Sampler.weights (len n - 1) (tip n)
theorem thin_parts : ∀ a < 63, (thinRow (a + 1)).d1 = (len (2 * a) - 1, tip (2 * a)) ∧
    (thinRow (a + 1)).d2 = (len (2 * a + 1) - 1, tip (2 * a + 1)) := by decide +kernel
theorem len_le : ∀ n ≤ 126, len n + n % 2 ≤ 21 ∧ tip n ≤ 715 * 2 ^ 44 ∧ 0 < len n := by decide +kernel
theorem exists_cells {f : ℕ → β} (h : ∀ i ≤ n, ∃ w, r (f i) w ∧ w.size ≤ b) :
    ∃ s, cells n r f s ∧ s.size ≤ (n + 1) * (b + 4 * wd n) + 1 := by
  have key : ∀ k ≤ n + 1, ∃ s : Val, (∀ i < k, r (f i) (s.get (num i).path)) ∧ s.size ≤ k * (b + 4 * wd n) + 1 := fun k hk => by
    induction k with
    | zero => exact ⟨num 0, fun _ e => absurd e (Nat.not_lt_zero _), by simp [Val.size]⟩
    | succ k ih =>
      obtain ⟨s, g, g'⟩ := ih (by omega); obtain ⟨w, e, e'⟩ := h k (by omega)
      refine ⟨s.put (num k).path w, fun i hi => ?_, ?_⟩
      · rw [get_put]; split_ifs with p
        · rw [Val.num.inj p]; exact e
        · exact g i (by have : i ≠ k := fun q => p (congrArg num q); omega)
      · have := size_put w (num k).path s; have := length_path (num k); have := Nat.size_le_size (show k ≤ n by omega)
        simp only [Val.size, wd_eq, Nat.succ_mul] at *; omega
  exact let ⟨s, g, g'⟩ := key _ le_rfl; ⟨s, fun i hi => g i (Nat.lt_succ_of_le hi), g'⟩
theorem ev_cell {E v c c' m m' x} {f : ℕ → β} (h : Ev E v f (cells n r) c m) (h' : Ev E v x (upto n) c' m') :
    Ev E v (f x) r (ap .get c c') (m + m' + 1 + 2 * wd n + 1) :=
  h.op .get h' fun _ _ p q => ⟨q.1 ▸ p x q.2, Nat.mul_le_mul_left 2 (upto_sized q).2⟩
abbrev lens : _root_.Cost.Rep (ℕ → ℕ) := cells 126 (upto 21)
abbrev tips : _root_.Cost.Rep (ℕ → ℕ) := cells 126 (upto (715 * 2 ^ 44))
theorem exists_ends : ∃ s : Val, (lens len s.fst ∧ tips tip s.snd) ∧ s.size ≤ 16000 := by
  obtain ⟨s₁, g₁, h₁⟩ := exists_cells (n := 126) (r := upto 21) (f := len) (b := 6) fun k e =>
    ⟨_, ⟨rfl, by have := (len_le k e).1; omega⟩, size_lt.2 (by have := (len_le k e).1; omega)⟩
  obtain ⟨s₂, g₂, h₂⟩ := exists_cells (n := 126) (r := upto (715 * 2 ^ 44)) (f := tip) (b := 55) fun k e =>
    ⟨_, ⟨rfl, (len_le k e).2.1⟩, size_lt.2 (by have := (len_le k e).2.1; omega)⟩
  refine ⟨pair s₁ s₂, ⟨g₁, g₂⟩, ?_⟩
  have := h₁.trans (show _ ≤ 4830 by decide +kernel); have := h₂.trans (show _ ≤ 11060 by decide +kernel)
  simp only [Val.size]; omega
end MoulinMajority.Counted.Programs.Back
