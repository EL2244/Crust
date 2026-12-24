import Graupel.Keygen.Whole.Witness.Spec
import Graupel.Keygen.Whole.Proof.Same
/-! # Key generation: the views along a run of the coordinator -/
noncomputable section
namespace Graupel.Keygen.Whole.Relay
open Classical Finset Function Common
open Moulin (Fp)
open Messages (told)

/-- The draws of a run, the public values, and what the coordinator changes: t, the points, the digit sums and the lists. -/
structure Path where
  (d : Drawn) (f : Party → Draw) (x : Party → Party → Point) (K : Party × Party → Key) (P : Public)
  (δ : Vec 6 Fq) (e : Party → Point)
  (sums : View → (Digit → Fp) → Digit → Fp) (lists : View → (Party → Lists) → Party → Lists)
variable (T N : ℕ) (C : Finset Party)
/-- The committee, where each corrupt party is a member. -/
structure Fit : Prop where (room : T ≤ N) (most : N ≤ 128) (few : #C < T) (inside : ∀ c ∈ C, c.val < N)
def uploaders : Finset Party := {i ∈ honest N C | i.val < T}
theorem mem_honest {N C} {j : Party} : j ∈ honest N C ↔ j.val < N ∧ j ∉ C := by simp [honest]
theorem mem_uploaders {T N C} {j : Party} : j ∈ uploaders T N C ↔ j ∈ honest N C ∧ j.val < T := mem_filter
theorem Fit.lead_mem {T N C} (h : Fit T N C) : lead N C ∈ honest N C := by
  have : (honest N C).Nonempty := by
    by_contra e
    have sub : range N ⊆ C.image Fin.val := fun k hk => by
      by_contra hc
      exact e ⟨⟨k, (mem_range.1 hk).trans_le h.most⟩, mem_honest.2 ⟨mem_range.1 hk, fun m => hc (mem_image_of_mem _ m)⟩⟩
    have := (card_le_card sub).trans card_image_le
    rw [card_range] at this
    exact absurd (h.few.trans_le h.room) (not_lt.2 this)
  rw [lead, dif_pos this]; exact min'_mem _ _
/-- The digit sums with the digits of the totals on the claims on t. -/
def falseDigits (v : View) (J : Digit → Fp) (d : Digit) : Fp := match d.1 with
  | .key c => Checks.digit (∑ r, v.weights.2.1 c r * v.table.t r).valMinAbs d.2 | _ => J d

namespace Path
variable (ρ : Path)
/-- The parts of the state that the tests and the messages read. -/
def base : Run := ⟨ρ.f, ρ.x, ρ.K, handed N C 0 ρ.d.whole, fun _ => 22, fun _ _ => none, 0, 0, ρ.e, none⟩
/-- The sums of the integers that the uploaders take, of the values that they deal and of the points that they deal to j. -/
def own : Cell → ℤ := ∑ i ∈ uploaders T N C, (ρ.f i).own
def dealt : Point := ∑ i ∈ uploaders T N C, (ρ.f i).dealt
def point (j : Party) : Point := ∑ i ∈ uploaders T N C, (ρ.base N C).dealing T N C i j
/-- The true value of a form on the view v. -/
def truth (v : View) (φ : Form) : Fp := v.form φ (ρ.d.value + v.shift) 1

/-! ## The views on which the parties send in the rounds 24 to 31 -/
def came (c : Cell) : Fp := ρ.d.value c - ρ.own T N C c
def v24 : View := { View.start with
  came := ρ.came T N C, coin := update View.start.coin 0 (ρ.P.coin 0), table := ρ.P.table
  forms := fun | .bit b => ρ.came T N C (.bit b) | _ => 0 }
def rows : Halves × Vec 6 Fq := ∑ i ∈ uploaders T N C, (ρ.f i).rows ρ.P.table
def v25 : View := let v := ρ.v24 T N C
  { v with
    table := told ρ.P (phi v.opened ρ.P.table v.gamma 0 + (ρ.rows T N C).1)
      (image ρ.P.A (pairOf v.opened) + ((ρ.rows T N C).2 + ρ.δ)) }
def v26 : View := let v := ρ.v25 T N C; { v with coin := update v.coin 1 (ρ.P.coin 1), bits := ρ.P.bits }
def v27 : View := let v := ρ.v26 T N C
  { v with
    shown := fun b => (∑ i ∈ uploaders T N C, (ρ.f i).projected ρ.P.bits) b +
      if b = 54 then Projection.image v.bits (tie v.gamma (autoOf v.opened)) 0 else 0
    forms := fun | .second r => ρ.truth v (.second r) | .third r => ρ.truth v (.third r) | φ => v.forms φ }
def v28 : View := let v := ρ.v27 T N C; { v with coin := update v.coin 2 (ρ.P.coin 2), weights := ρ.P.weights }
def v29 : View := let v := ρ.v28 T N C
  { v with forms := fun | .digit d => ρ.sums v (fun d => ρ.truth v (.digit d)) d | φ => v.forms φ }
/-- The lists that the coordinator collects. -/
def listed (j : Party) : Lists := let v := ρ.v29 T N C
  if j ∈ C then v.list (ρ.point T N C j) else if j.val < N then v.list (ρ.point T N C j + ρ.e j) else 0
def v30 : View := let v := ρ.v29 T N C
  { v with coin := update v.coin 3 (ρ.P.coin 3), lists := ρ.lists v (ρ.listed T N C), factors := ρ.P.factors }
def v31 : View := { ρ.v30 T N C with commits := 0 }
def view : ℕ → View
  | 24 => ρ.v24 T N C | 25 => ρ.v25 T N C | 26 => ρ.v26 T N C | 27 => ρ.v27 T N C | 28 => ρ.v28 T N C
  | 29 => ρ.v29 T N C | 30 => ρ.v30 T N C | 31 => ρ.v31 T N C | 32 => ρ.v31 T N C | _ => .start
/-- The share that party i stores. -/
def share (i : Party) : RQ := coefficientElement fun k => (ρ.v31 T N C).opened (.ok k) + (ρ.point T N C i + ρ.e i).1 k

/-! ## The sums over the integers -/
/-- One draw that stands for all uploaders. -/
def joint : Draw := let U := uploaders T N C; let mask := ∑ i ∈ U, (ρ.f i).mask
  ⟨mask, fun k => 2 ^ 54 * ∑ i ∈ U, (ρ.f i).gamma k - 2 ^ 30 * weight k * mask (.auto k), ∑ i ∈ U, (ρ.f i).m,
    ∑ i ∈ U, (ρ.f i).second, ∑ i ∈ U, (ρ.f i).third, fun d => ρ.own T N C (.bare (.digit d)), ∑ i ∈ U, (ρ.f i).e⟩
/-- The opened values, the projections, the values of K2 and K3 and the digit sums. -/
def seen : Tuple := tuple ρ.P ρ.d.made.value (ρ.joint T N C)
abbrev Sizes : Prop := Control.Sizes T N C ρ.d.made ρ.f ρ.P
/-- The coordinator returns the true digit sums of the claims on rows and on shares. -/
def Keeps : Prop := ∀ v J d, (∀ c, d.1 ≠ .key c) → ρ.sums v J d = J d
end Path
end Graupel.Keygen.Whole.Relay
