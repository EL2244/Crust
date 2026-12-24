import Graupel.Keygen.Program.Statement.Gives
import Graupel.Keygen.Program.Proof.Meaning
/-! # The values of all places, and the free choices of a run -/
noncomputable section
namespace Graupel.Keygen.Program
open Classical Finset Layout
open Moulin (Fp coords)
open Moulin.Proof (psi)
open MoulinUnaided.Box (root unity cubeRoot)
open Common Whole

/-- A value for each cell of the engine. -/
abbrev Cells := Moulin.Engine.Spot → Fp
/-- The values of all places, from the values of the cells. -/
def places (x : Cells) (a : ℕ) : Fp :=
  if a < 16384 * 95 then x (spot a) else if a < one then let p := pairs.getD (a / 16384 - 95) 0
    x (spot (16384 * p.1 + a % 16384)) * x (spot (16384 * p.2 + a % 16384))
  else if a = one then 1 else 0
theorem places_low (x : Cells) {a : ℕ} (h : a < 16384 * 95) : places x a = x (spot a) := if_pos h
theorem places_one (x : Cells) : places x one = 1 := by
  rw [places, if_neg (by decide), if_neg (lt_irrefl _), if_pos rfl]
theorem pairs_lt : ∀ p ∈ pairs, p.1 ≤ p.2 ∧ p.2 < 95 := by decide +kernel
theorem places_prod (x : Cells) (a b : ℕ) (m : (a / 16384, b / 16384) ∈ pairs) (e : a % 16384 = b % 16384) :
    places x (prod a b) = places x a * places x b := by
  have lt := List.idxOf_lt_length_of_mem m
  have g : pairs.getD (pairs.idxOf (a / 16384, b / 16384)) 0 = (a / 16384, b / 16384) := by
    rw [List.getD_eq_getElem _ _ lt, List.getElem_idxOf]
  have := pairs_lt _ m
  rw [pairs_len] at lt
  dsimp only at this
  rw [places_low x (a := a) (by omega), places_low x (a := b) (by omega), places, if_neg (by unfold prod; omega),
    if_pos (by unfold prod one; omega), show prod a b / 16384 - 95 = pairs.idxOf (a / 16384, b / 16384) by unfold prod; omega, g]
  dsimp only
  rw [show 16384 * (a / 16384) + prod a b % 16384 = a by unfold prod; omega,
    show 16384 * (b / 16384) + prod a b % 16384 = b by unfold prod; omega]
theorem spot_inj {a b : ℕ} (ha : a < 16384 * 176) (hb : b < 16384 * 176) (e : spot a = spot b) : a = b := by
  simp only [spot, Prod.mk.injEq, Fin.ext_iff, Fin.val_ofNat] at e
  omega
/-- The cells that a task deals, which nothing else reads. -/
def Idle (a : ℕ) : Prop := ∃ n, 347409 ≤ n ∧ n < 347409 + 5901 ∧ a = free n

/-- The bare masks, the values of the small rows, the first key and the keys of the small rows. -/
abbrev Free := (Fin 34188 → Fp) × (Fin 16 → Fin 3 → Fp) × (Fin 3 → Fp) × (Fin 16 → Fin 3 → Fp)
/-- The bits of the first 163,200 free values and of the twins that thin sk, the trits raised by 1, and the free values. -/
abbrev Picks := (Fin 163200 → Bool) × (Fin 184320 → Bool) × (Fin 5632 → Fin 3) × Free
instance : Fintype Picks := inferInstance
def picks (V τ : ℕ → Fp) : Picks :=
  (fun n => decide (bit V (free n) τ = 1), fun t => decide (bit V (twin (159360 + t) 0) τ = 1),
    fun i => .ofNat 3 (trit V i τ + 1).val, fun k => τ (longMask (222786 + k)), fun r k => τ (stack (small r) (3 + k)),
    fun l => τ (stack 0 l), fun r l => τ (stack (small r) l))
namespace Picks
variable (p : Picks)
def sign (n : ℕ) : ℤ := (p.1 (.ofNat _ n)).toNat
def thin (t : ℕ) : ℤ := (p.2.1 (.ofNat _ t)).toNat
def trit (i : ℕ) : ℤ := (p.2.2.1 (.ofNat _ i)).val - 1
def made : Made where
  sk a k := let i := 15360 * a.val + k.val
    (p.sign i + p.sign (61440 + i) - 1) * p.thin i * p.thin (61440 + i) * p.thin (122880 + i)
  ok k := p.sign (122880 + k) + p.sign (138240 + k) - 1
  g j i := let n := 960 * j.val + 240 * (i.val / 256) + i.val % 256
    if i.val % 256 < 240 then p.sign (153600 + n) + p.sign (158400 + n) - 1 else 0
  s := (fun i => p.trit i + 3 * p.trit (2816 + i), fun i => p.trit (1280 + i) + 3 * p.trit (4096 + i))
def drawn : Whole.Drawn := ⟨p.made, fun x => p.2.2.2.1 (.ofNat _ x.no), fun k r => p.2.2.2.2.1 (finProdFinEquiv (k, r)),
  coords.symm p.2.2.2.2.2.1, fun k r => coords.symm (p.2.2.2.2.2.2 (finProdFinEquiv (k, r)))⟩
end Picks

/-- The place a lies in a ciphertext, and it masks no opening outside the lines ls. -/
def Early (ls : List Line) (a : ℕ) : Prop := a < 16384 * 95 ∧ ∀ l ∈ order, ∀ i < l.len, l.mask i = some a → l ∈ ls
/-- The places whose values are fixed once the masks of the lines ls are. -/
def known (ls : List Line) : Set ℕ := {a | a = one ∨ Early ls a ∨ ∃ b c, Early ls b ∧ Early ls c ∧ Meets b c ∧ a = prod b c}
/-- The linear forms in these places. -/
def On (ls : List Line) : Submodule Fp Val := .span Fp (cell '' known ls)
/-- The place masks an opening. -/
def Masks (a : ℕ) : Prop := ∃ l ∈ order, ∃ i < l.len, l.mask i = some a
/-- All masked openings are true. -/
def Masked (τ V : ℕ → Fp) : Prop := ∀ {l i a}, l ∈ order → i < l.len → l.mask i = some a → told V l i = value V l i τ - τ a
end Graupel.Keygen.Program
