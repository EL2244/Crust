import Graupel.Keygen.Program.Proof.Equal
import Graupel.Keygen.Program.Proof.Same
/-! # The cells that the free choices fix, and their values -/
noncomputable section
namespace Graupel.Keygen.Program
open Classical Finset Layout
open Moulin (Fp coords)
open Moulin.Proof (psi)
open MoulinUnaided.Box (root unity cubeRoot)
open Common Whole
namespace Fibres
variable {V : ℕ → Fp} {k k' u u' : ℕ}

/-- The number u names a cell of the kind k. -/
def Named (k u : ℕ) : Prop := k ≤ 1 ∧ u < 257022 ∨ k = 2 ∧ u < 687360 ∨ k = 3 ∧ u < 353310
theorem Named.lt (h : Named k u) : site k u < 16384 * 95 := by
  unfold site longMask twin free stack Named at *
  split_ifs <;> omega
theorem Named.inj (h : Named k u) (h' : Named k' u') (e : spot (site k u) = spot (site k' u')) : k = k' ∧ u = u' := by
  replace e := spot_inj (h.lt.trans (by norm_num)) (h'.lt.trans (by norm_num)) e
  unfold site longMask Named at *
  split_ifs at e <;> first
    | (have := stack_inj (by omega) (by omega) e; omega)
    | (have := twin_inj (by omega) (by omega) e; omega)
    | (have := free_inj e; omega)
    | exact absurd e (stack_ne_twin (by omega) (by omega) (by omega))
    | exact absurd e.symm (stack_ne_twin (by omega) (by omega) (by omega))
    | exact absurd e (stack_ne_free (by omega) (by omega))
    | exact absurd e.symm (stack_ne_free (by omega) (by omega))
    | exact absurd e (twin_ne_free (by omega) (by omega))
    | exact absurd e.symm (twin_ne_free (by omega) (by omega))
/-- The numbers that masks take. -/
def Taken (k u : ℕ) : Prop := k = 0 ∧ 3 ≤ u ∧ u < 256974 ∨ k = 1 ∧ u < 222786 ∨ k = 3 ∧ 163464 ≤ u ∧ u < 347409 ∨
  k = 2 ∧ (u < 307456 ∨ u < 318720 ∧ u % 2 = 0 ∨ 318720 ≤ u ∧ u < 687360 ∧ u % 2 = 1)
theorem ranges : ∀ l ∈ order, kind l < 4 → let a := low l; let b := a + step l * l.len; odd l < step l ∧
    (kind l = 0 ∧ 3 ≤ a ∧ b ≤ 256974 ∨ kind l = 1 ∧ b ≤ 222786 ∨ kind l = 3 ∧ 163464 ≤ a ∧ b ≤ 347409 ∨ kind l = 2 ∧
      (b ≤ 307456 ∨ step l = 2 ∧ a % 2 = 0 ∧ (b ≤ 318720 ∧ odd l = 0 ∨ 318720 ≤ a ∧ b ≤ 687360 ∧ odd l = 1))) := by decide +kernel
theorem Named.bare (h : Named k u) (n : ¬ Taken k u) : ¬ ∃ a, Masks a ∧ spot (site k u) = spot a := by
  rintro ⟨_, ⟨l, hl, i, hi, hm⟩, e⟩
  obtain ⟨c, rfl⟩ := mask_site hm
  obtain ⟨o, r⟩ := ranges l hl c
  have b := number_lt hi o
  have p : step l = 2 → number l i = low l + 2 * i + odd l := fun s => by rw [number, s]
  have := h.inj (by unfold Named; omega) e
  unfold Taken at n
  omega

/-- The cells that the picks and the two tests fix. -/
inductive Index
  | sign (n : Fin 163200) | thin (t : Fin 184320) | trit (i : Fin 5632) | bare (k : Fin 34188) | coin (r : Fin 16) (k : Fin 3)
  | key (l : Fin 3) | keys (r : Fin 16) (l : Fin 3) | test (z : Fin 2) (j : Fin 44)
namespace Index
variable (V)
def place : Index → ℕ
  | sign n => free n | thin t => twin (159360 + t) 0 | trit i => twin (153728 + i) 1 | bare k => longMask (222786 + k)
  | coin r k => stack (small r) (3 + k) | key l => stack 0 l | keys r l => stack (small r) l
  | test z j => free (163200 + 44 * chosen V z + j)
def kind : Index → ℕ | key _ | keys .. => 0 | bare _ | coin .. => 1 | thin _ | trit _ => 2 | sign _ | test .. => 3
def no : Index → ℕ
  | sign n => n | thin t => 2 * (159360 + t) | trit i => 2 * (153728 + i) + 1 | bare k => 222786 + k
  | coin r k | keys r k => 3 * (85658 + r) + k | key l => l | test z j => 163200 + 44 * chosen V z + j
/-- The value of the cell for the picks p. The mask of a test is the opened sum less the tested value. -/
def new (p : Picks) : Index → Fp
  | sign n => signed (p.1 n) (sq V (free n))
  | thin t => signed (p.2.1 t) (sq V (twin (159360 + t) 0))
  | trit i => cubeRoot (told V .cubes i) * turn (p.2.2.1 i)
  | bare k => p.2.2.2.1 k
  | coin r k => p.2.2.2.2.1 r k
  | key l => p.2.2.2.2.2.1 l
  | keys r l => p.2.2.2.2.2.2 r l
  | test z j => signed ((told V .masked z - p.made.tested z).val.testBit j) (sq V (free (163200 + 44 * chosen V z + j)))
variable (i : Index)
theorem place_eq : i.place V = site i.kind (i.no V) := by
  cases i <;> simp only [place, kind, no, site, longMask, small, reduceIte, Nat.reduceEqDiff] <;> congr 1 <;> omega
theorem named : Named i.kind (i.no V) ∧ ¬ Taken i.kind (i.no V) := by
  unfold Named Taken
  cases i <;> dsimp only [kind, no] <;> first | omega | (rename_i z _; have := chosen_lt V z; omega)
end Index
theorem chosen_inj (two : 2 ≤ (goods V).length) {z z' : Fin 2} (e : chosen V z = chosen V z') : z = z' := by
  rw [chosen, chosen, List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at e
  exact Fin.ext ((List.nodup_range.filter _).getElem_inj_iff.1 e)
theorem place_inj (two : 2 ≤ (goods V).length) : Function.Injective fun i : Index => spot (i.place V) := fun i j e => by
  simp only [Index.place_eq] at e
  obtain ⟨a, b⟩ := (i.named V).1.inj (j.named V).1 e
  cases i <;> cases j <;> simp only [Index.kind, Index.no, Nat.reduceEqDiff] at a b <;> first
    | omega
    | (congr 1 <;> omega)
    | (congr 1; exacts [chosen_inj two (by omega), by omega])
/-- A free value that is idle, or a bit of a candidate that no test takes, is no mask and takes no new value. -/
theorem free_stays {n : ℕ} (h : 347409 ≤ n ∧ n < 353310 ∨ 163200 ≤ n ∧ n < 163464 ∧ ∀ z : Fin 2, chosen V z ≠ (n - 163200) / 44) :
    (¬ ∃ a, Masks a ∧ spot (free n) = spot a) ∧ ¬ ∃ i : Index, spot (i.place V) = spot (free n) := by
  have m : Named 3 n := by unfold Named; omega
  rw [show free n = site 3 n by simp [site]]
  refine ⟨m.bare (by unfold Taken; omega), fun ⟨i, e⟩ => ?_⟩
  obtain ⟨a, b⟩ := (i.named V).1.inj m (i.place_eq V ▸ e)
  cases i <;> simp only [Index.kind, Index.no, Nat.reduceEqDiff] at a b
  · omega
  · rename_i z _
    have := chosen_lt V z
    rcases h with h | ⟨-, -, h⟩
    exacts [by omega, h z (by omega)]
end Fibres
end Graupel.Keygen.Program
