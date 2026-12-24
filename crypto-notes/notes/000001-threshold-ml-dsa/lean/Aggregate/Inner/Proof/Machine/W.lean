import Aggregate.Inner.Proof.Machine.A
open Compressed

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Iop.Inner.Trees Aggregate.Iop.Inner.Sum Aggregate.Iop.Front Aggregate.Iop.Complete
open scoped Classical

set_option linter.unusedSectionVars false

namespace Aggregate.Iop.Inner

namespace MachineA

variable {E : Type} [Field E] [CharP E 2]

theorem aff_congr {s : Set ℕ} {f g : (ℕ → E) → E} (hf : AffOn s f) (h : ∀ p, f p = g p) :
    AffOn s g := (funext h : f = g) ▸ hf

def colW (r : ℕ) (tab : ℕ → ℕ → E) (pr : ℕ → E) (y : ℕ) : E :=
  ∑ x ∈ range (2 ^ r), eqv r pr x * tab x y

def wireExt (r c : ℕ) (tab : ℕ → ℕ → E) (pr pc : ℕ → E) : E :=
  ∑ y ∈ range (2 ^ c), eqv c pc y * colW r tab pr y

theorem wire_holds {D : Data E} {ty : Fin 5} {r c : ℕ} (hr : D.rb ty = r) (hc : D.cb ty = c)
    (pr pc : ℕ → E) (v : E) :
    (⟨ty, pr, pc, v⟩ : Leaving E).Holds D ↔ wireExt r c (D.tab ty) pr pc = v := by
  unfold Leaving.Holds wireExt colW
  simp only [hr, hc, mul_sum]
  rw [sum_comm]
  refine Eq.congr_left (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)

theorem aff_wireExt (r c : ℕ) (tab : ℕ → ℕ → E) (pr : ℕ → E) :
    AffOn (Set.Iio c) (wireExt r c tab pr) := aff_ext1 c _

theorem wireExt_bits {r c y : ℕ} (hy : y < 2 ^ c) (tab : ℕ → ℕ → E) (pr : ℕ → E) :
    wireExt r c tab pr (bitsOf y) = colW r tab pr y := sum_eqv_bits hy _

theorem wire_sum {a k c : ℕ} (w : ℕ → ℕ → Option ℕ) (hw : ∀ l h y, w l h = some y → y < 2 ^ c)
    {tab : ℕ → ℕ → E}
    (ht : ∀ x y, tab x y = if w (x % 2 ^ a) (x / 2 ^ a) = some y then 1 else 0) (P : ℕ → E)
    (U : Fin 2 → ℕ → E) :
    ∑ y ∈ range (2 ^ c), colW (a + k) tab (skip a P) y * ((1 + P a) * U 0 y + P a * U 1 y) =
      ∑ h ∈ range (2 ^ k), eqv k (drop (a + 1) P) h *
        extHalves a P (P a) fun π l => (w l h).elim 0 (U π) := by
  have e1 : ∀ x, ∑ y ∈ range (2 ^ c), tab x y * ((1 + P a) * U 0 y + P a * U 1 y) =
      (1 + P a) * (w (x % 2 ^ a) (x / 2 ^ a)).elim 0 (U 0) +
        P a * (w (x % 2 ^ a) (x / 2 ^ a)).elim 0 (U 1) := fun x => by
    simp only [ht]
    rcases hx : w (x % 2 ^ a) (x / 2 ^ a) with _ | y
    · simp
    · simp [mem_range.2 (hw _ _ _ hx)]
  simp only [colW, sum_mul, mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum, e1]
  rw [sum_eqv_add a k]
  refine sum_congr rfl fun h _ => ?_
  rw [extHalves, mul_sum]
  refine sum_congr rfl fun l hl => ?_
  have hl := mem_range.1 hl
  have h1 : (2 ^ a * h + l) % 2 ^ a = l := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hl]
  have h2 : (2 ^ a * h + l) / 2 ^ a = h := by
    rw [Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hl, add_zero]
  have h3 : eqv a (skip a P) l = eqv a P l := eqv_congr (fun b hb => by simp [skip, hb]) l
  have h4 : (fun j => skip a P (a + j)) = drop (a + 1) P := by
    funext j; simp only [skip, drop, if_neg (show ¬ a + j < a by omega)]; congr 1; omega
  rw [h1, h2, h3, h4]; ring

variable [Fintype E]

theorem chance_line {A B s t : E} (h : A ≠ B ∨ s ≠ t) :
    chance {l : E | A + l * s = B + l * t} ≤ 1 / (Fintype.card E : ℚ) := by
  have d : ∀ a b : E, Deg 1 fun l : E => a + l * b := fun a b =>
    (Deg.const 1 a).add ((Deg.id.const_mul b).congr fun l => mul_comm _ _)
  have := (d A s).chance_eq (d B t) fun e => by
    have e0 := e 0
    have e1 := e 1
    simp only [zero_mul, add_zero, one_mul] at e0 e1
    rcases h with h | h
    · exact h e0
    · exact h (by rw [e0] at e1; exact add_left_cancel e1)
  simpa using this

theorem denseWith_end {C : Type} [Fintype C] [Nonempty C] (nr np h : ℕ) {κ : ℚ} (h0 : 0 ≤ κ)
    (R : E × (ℕ → E) → C → Prop) (hR : ∀ o, chance {c | R o c} ≤ κ) (st : E × (ℕ → E)) :
    Doomed (ENNReal.ofReal κ) (fun o => R o.1 o.2) (denseWith C nr np h st) := by
  unfold denseWith
  refine all_bind _ fun s => all_bind _ fun o => fun v => ?_
  refine doomed_draw_of {y : (Fin 2 → E) × C | y.2 ∈ {c | R
    (∑ j : Fin 4, eqv 2 (point y.1) j * v j, shiftIn nr 2 o.2 (point y.1)) c}}
    (chance_snd_le (fun a : Fin 2 → E => {c | R
      (∑ j : Fin 4, eqv 2 (point a) j * v j, shiftIn nr 2 o.2 (point a)) c}) h0 fun a => hR _) ?_
  intro y hy
  exact doomed_check.2 fun _ => hy

end MachineA

end Aggregate.Iop.Inner
