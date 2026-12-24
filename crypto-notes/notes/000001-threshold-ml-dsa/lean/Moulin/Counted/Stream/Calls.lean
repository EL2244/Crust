import Cost.Statement.Sponge
import Moulin.Counted.Stream.Ops
noncomputable section
set_option linter.unusedVariables false
set_option synthInstance.checkSynthOrder false
set_option maxRecDepth 8000
namespace Cost.Circuit
open Shared.Games Shared.GamesMoulin Common Cost.Val Cost.Circuit.Ab'
variable {a g ρ σ : ℕ} {L : Lent} {A B X Y U : Ab'} {T v : Val} {i j p q s k r w z n F Z : ℕ}

class Same (b b' : Bool) : Prop where out : b = b'
instance {b : Bool} : Same b b := ⟨rfl⟩
class Fits (z : ℕ) : Prop where out : z ≤ 32768
instance [h : Same (Nat.ble z 32768) true] : Fits z := ⟨Nat.le_of_ble_eq_true h.out⟩
instance gt_get [l : Live' Y] [h : Wire' Y r] [h' : Txt' Y k] [s : Siz Y z] [f : Fits z] [e : Wire' U i] :
    Gt' L a g (.op .get) (node (tb T U) Y) U ((r + k + i + 2 * a) * a + k + 1) :=
  gt_op' (fun x y v v' _ c _ e => by rw [l.out _ c] at e; cases e) fun x y ⟨u, e', c⟩ c' _ => by
    subst e'
    have := (c'.size.trans s.out).trans f.out
    unfold wired; rw [l.out _ c']
    dsimp only
    rw [if_neg (show ¬ keyBits < y.size from not_lt.2 this)]
    refine gt_laid' c fun d => ?_
    have := c'.whole; have := c.reads d.le_all'; have := h.out; have := h'.out; have := e.out; have := c'.text
    have := Nat.mul_le_mul_right a (show y.whole + u.reads d + 2 * a ≤ r + k + i + 2 * a by omega)
    dsimp only; omega
theorem gt_called {j : Option ℕ} {c : Code} (e : ∀ t, lay L a g c t = called L g j t) [h1 : Wire' A r] [h2 : Txt' A k] [h3 : Siz A z]
    (h : ∀ t, A.Has t → ∃ u, L.out j t = some u ∧ B.Has u ∧ ∀ d, L.fee j t u d ≤ F ∧ L.squeeze j t u d ≤ Z) :
    Gt' L a g c A B (r + k + F + 1 + g * ((z - 1) / 1088 + max 1 Z)) := ⟨fun t p => by
  obtain ⟨u, e1, e2, e3⟩ := h t p
  rw [e, called, e1]
  refine gt_laid' e2 fun d => ?_
  have := p.whole; have := p.size; have := h1.out; have := h2.out; have := h3.out; have := e3 d
  have := Nat.mul_le_mul_left g (show (t.size - 1) / 1088 + max 1 (L.squeeze j t u d) ≤ (z - 1) / 1088 + max 1 Z by omega)
  dsimp only; omega⟩
class Small (n : ℕ) : Prop where out : n.size ≤ 32
instance [h : Same (Nat.ble n 4294967295) true] : Small n := ⟨Nat.size_le.2 (Nat.lt_succ_of_le (Nat.le_of_ble_eq_true h.out))⟩
theorem bits_facts (h : w ≤ n) (d : Need) : (Shape.bits w).reads d ≤ n + 2 ∧ squeezed 0 (Shape.bits w) d ≤ (n + 1087) / 1088 := by
  have c : (Ab'.nat n 0).Has (Shape.bits w) := nat_bits h
  have := c.width; have := d.cut_le' ((Shape.bits w).width + 1)
  exact ⟨c.reads d.le_all', by simp only [squeezed, wid] at *; omega⟩
theorem out_one {t : Shape} (h : t.right.width ≤ 32) :
    (lent ρ σ).out (some 1) t = some (Shape.bits (t.right.value.elim (2 ^ t.right.width - 1) Val.nat)) := if_pos h
class CallsH (A : Ab') : Prop where out : ∀ t, A.Has t → tagged t = some 0
theorem tagged_zero {t : Shape} (h : t.left = .known (num 0)) (h' : t.right.left = .known (num 0)) (h'' : t.right.right.left = .known (num 0)) :
    tagged t = some 0 := by unfold tagged; rw [h, h', h'']; rfl
instance : CallsH (Ab'.nat w s) := ⟨fun
  | .known (.num _), _ => tagged_zero rfl rfl rfl | .table .., p => p.elim
  | .known (.pair ..), p | .node .., p | .cell .., p => tagged_zero p.2.1 (by rw [show Shape.right _ = _ from p.2.2]; rfl)
      (by rw [show Shape.right _ = _ from p.2.2]; rfl)⟩
end Cost.Circuit
