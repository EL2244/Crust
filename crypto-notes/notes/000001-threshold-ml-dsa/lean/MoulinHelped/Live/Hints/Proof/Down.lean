import MoulinMajority.Live.Hints.Fails
import MoulinHelped.Live.Hints.Fails
/-! # One attempt, from majority Moulin's claims

An attempt reads the task through its row and its bound f on corrupt parties alone. -/
noncomputable section
namespace MoulinHelped.Live
open Classical Finset Shared.Games Moulin.Proof Common
open scoped ENNReal
variable {G : Setup} (π : Past G)

/-- A committee of 2 f + 1 parties of majority Moulin. -/
def ring (f : ℕ) : MoulinMajority.Setup := ⟨2 * f + 1, 0, 0, 0, 0, 0, ∅, fun _ => 0, fun _ => 0, fun _ => 2 * f + 1, fun _ => .c32⟩
theorem ring_f (f : ℕ) : (MoulinMajority.Task.keygen 0 : MoulinMajority.Task (ring f)).f = f := by
  show (2 * f + 1 - 1) / 2 = f
  omega
theorem ring_rounders (f : ℕ) : #(MoulinMajority.Task.keygen 0 : MoulinMajority.Task (ring f)).rounders = 2 * f + 1 := by
  have all : (MoulinMajority.Task.keygen 0 : MoulinMajority.Task (ring f)).parties = univ := eq_univ_of_forall fun j => mem_filter.2 ⟨mem_univ _, rfl⟩
  rw [MoulinMajority.Task.rounders, List.toFinset_card_of_nodup ((sort_nodup _ _).sublist (List.take_sublist ..)), List.length_take, length_sort, all, ring_f]
  exact min_eq_left (Fintype.card_fin _).ge
def Past.down : MoulinMajority.Live.Past (ring π.t.f) := ⟨.keygen 0, π.C, π.o, π.others, π.rest⟩
variable {π} (ok : π.Ok)
include ok
theorem down_y : π.down.y = π.y := by
  funext x δ
  simp only [Past.y, MoulinMajority.Live.Past.y, rounded, MoulinMajority.rounded, ok.1]; rfl
theorem down_rows : π.down.t.roundingRow.d1 = π.t.roundingRow.d1 ∧ π.down.t.roundingRow.d2 = π.t.roundingRow.d2 := by
  rw [ok.2.2.2.2.1, ok.2.2.2.2.2.1, ok.1]
  exact ⟨congrArg (MoulinMajority.narrowChain · _) (ring_f _), congrArg (MoulinMajority.narrowChain · _) (ring_f _)⟩
theorem down_blurred : π.down.t.blurred = π.t.blurred := by
  simp only [Task.blurred, MoulinMajority.Task.blurred, Task.excess, MoulinMajority.Task.excess, down_rows ok, ok.1, show π.down.t.f = π.t.f from ring_f _]; rfl
theorem down_ok : π.down.Ok := by
  have f : π.down.t.f = π.t.f := ring_f _
  refine ⟨rfl, ok.2.1.trans f.ge, f.le.trans ok.2.2.1, (ring_rounders _).trans (congrArg (2 * · + 1) f.symm), rfl, rfl, fun β i δ => ?_, ok.2.2.2.2.2.2.2⟩
  have := ok.2.2.2.2.2.2.1 β i δ
  rw [ok.1, ok.2.2.2.1, ← down_y ok] at this
  rw [show #π.down.t.rounders = 2 * π.t.f + 1 from ring_rounders _]
  exact this
theorem down_fails : π.fails = π.down.fails := by
  funext rho A k i
  rw [Past.fails, Past.mean, MoulinMajority.Live.Past.fails, MoulinMajority.Live.Past.mean, down_y ok, down_blurred ok]; rfl
omit ok
theorem failsFit_down {ρ ε} (h : MoulinMajority.Live.FailsFit ρ ε) : FailsFit ρ ε :=
  le_trans (mean_mono _ fun _ _ => mean_mono _ fun _ _ => ind_mono fun ⟨p, n⟩ => ⟨p, fun f => n fun _ _ rho i ok range pass =>
    down_fails ok ▸ f _ _ rho i (down_ok ok) range pass⟩) h
end MoulinHelped.Live
