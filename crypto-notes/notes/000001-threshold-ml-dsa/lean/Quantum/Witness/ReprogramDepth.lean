import Quantum.Witness.ReprogramTwo
import Common.Prog
import Common.Oracle
/-! # The control on the depth of routines -/
noncomputable section
namespace Quantum.ReprogramWit
open Classical Common Joint Reset Finset Matrix
abbrev bit : Regs := { X := Unit, V := ZMod 2, W := Unit, K := 1 }
def code (b : Bool) : ZMod 2 := if b then 1 else 0
/-- The routine that adds the values at the listed points. -/
def parity : List (Fin 64) → ZMod 2 → Prog (Reprogram.Call (Fin 64) Unit) (Reprogram.Call.Reply Bool) (ZMod 2)
  | [], a => .ret a
  | x :: l, a => .ask (.ask x) fun r => parity l (a + code r)
theorem plain_parity (l a) : Law.Plain (· matches .ask _) (parity l a) l.length := by
  induction l generalizing a with
  | nil => trivial
  | cons x l ih => exact ⟨rfl, Nat.succ_pos _, fun r => ih _⟩
theorem value_parity (h : Fin 64 → Bool) (l a) :
    value (rd h) (tr toFresh fromFresh (parity l a)) = a + (l.map fun i => code (h i)).sum := by
  induction l generalizing a with
  | nil => simp [parity, tr, value]
  | cons x l ih => exact (ih _).trans (by simp [fromFresh, add_assoc])
/-- The basis vector whose answer is a. -/
def at' (a : ZMod 2) : bit.Basis → ℂ := fun z => if z.2.1 0 = a then 1 else 0
theorem dot_at (a b : ZMod 2) : star (at' a) ⬝ᵥ at' b = if a = b then 1 else 0 := by
  rw [dotProduct, sum_eq_single (fun _ => (), fun _ => a, ()) (fun z _ hz => ?_) (by simp)]
  · simp [at']
  · have : z.2.1 0 ≠ a := fun e => hz (Prod.ext rfl (Prod.ext (funext fun i => by rw [Subsingleton.elim i 0]; exact e) rfl))
    simp [at', this]
theorem shift_at (v a : ZMod 2) : shift (S := bit) univ (fun _ => v) (at' a) = at' (a + v) := by
  funext z; simp [shift, at', sub_eq_iff_eq_add]
theorem sums (x : Fin 64) (h h' : Fin 64 → Bool) (e : ∀ c, c ≠ x → h' c = h c) :
    ∑ i, code (h' i) + ∑ i, code (h i) = code (h' x) + code (h x) := by
  rw [← sum_add_distrib]
  exact sum_eq_single x (fun c _ hc => by rw [e c hc]; exact CharTwo.add_self_eq_zero _) (by simp)
theorem needsDepth : NeedsDepth := by
  let f : Unit → Prog (Reprogram.Call (Fin 64) Unit) (Reprogram.Call.Reply Bool) (ZMod 2) := fun _ => parity (List.finRange 64) 0
  have hf (i) : Law.Plain (· matches .ask _) (f i) 64 := by simpa using plain_parity (List.finRange 64) 0
  have unit : star (at' 0) ⬝ᵥ at' 0 = 1 := by rw [dot_at, if_pos rfl]
  have one : mass (at' 0) = 1 := Complex.ofReal_injective ((mass_eq_dot _).trans unit)
  let A : Attacker Unit (Reprogram.Call (Fin 64) Unit) (Reprogram.Call.Reply Bool) Bool :=
    ⟨bit, at' 0, fun _ => twice f (.set (unif (Fin 64 × Unit))) fun _ => along (at' 0)⟩
  have caps : A.Caps (· matches .ask _) 64 2 2 0 := ⟨one, fun _ => caps_twice rfl hf rfl fun _ => along_keeps unit⟩
  obtain ⟨g, m⟩ := set_twice (S := bit) (f := f) (p := unif (Fin 64 × Unit)) (op := fun _ => along (at' 0)) (ψ := at' 0)
    (by simp) one rfl hf (fun _ => along_keeps unit) (a := 1) (b := 0) zero_le_one le_rfl fun z h h' e => by
      simp only [f, value_parity, ← Fin.sum_univ_def, zero_add]
      rw [shift_at, shift_at, mass_along unit, dot_at, zero_add, sums z.1 h h' e]
      cases h z.1 <;> cases h' z.1 <;> simp [code, CharTwo.add_self_eq_zero]
  have m' : Reprogram.masses (A.shadow ()) (fun _ => none) = .ofReal (1 / 64) := m.trans (by simpa using top_unif 64)
  refine ⟨A, caps, fun r => ?_⟩
  have := r _ _ _ (through _) (fits_twice _ (by rintro (_ | _) <;> simp) (by rintro (_ | _) <;> simp))
  rw [run_it] at this
  have := this (calls_twice (S := bit) (f := f) (x := .set _) (op := fun _ => along (at' 0)) (ψ := at' 0) (caps.2 ())
    (by rintro (_ | _) <;> simp)) m'.le
  have g' : Reprogram.gap (A.shadow ()) = 1 / 2 := g.trans (by norm_num [abs_of_pos])
  have r : √(1 * 2 * (1 / 64 : ℝ)) < 1 / 4 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  linarith
end Quantum.ReprogramWit
