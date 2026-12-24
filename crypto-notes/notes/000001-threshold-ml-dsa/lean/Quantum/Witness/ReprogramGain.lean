import Quantum.Witness.ReprogramTwo
import Common.Prog
import Common.Oracle
/-! # The witnesses Gains and GainsFresh -/
noncomputable section
namespace Quantum.ReprogramWit
open Classical Common Joint Reset Finset Matrix
open scoped ENNReal
abbrev wide : Regs := { X := Fin 101, V := ZMod 2, W := Unit, K := 1 }
/-- The sign of a bit. -/
def sg (a : ZMod 2) : ℝ := if a = 0 then 1 else -1
theorem sg_sub (a b : ZMod 2) : sg (a - b) = sg a * sg b := by
  revert a b; have : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  intro a b
  rcases this a with rfl | rfl <;> rcases this b with rfl | rfl <;> simp [sg]
theorem sg_sq (a : ZMod 2) : sg a * sg a = 1 := by unfold sg; split <;> norm_num
theorem sg_ne {a b : ZMod 2} (h : a ≠ b) : sg a * sg b = -1 := by
  rw [← sg_sub, sg, if_neg (sub_ne_zero.2 h)]
/-- The vector with the real weight c i on input i, and the answer in the state |0> - |1>. -/
def vec (c : Fin 101 → ℝ) : wide.Basis → ℂ := fun z => (c (z.1 0) * sg (z.2.1 0) : ℝ)
theorem dot_vec (c d : Fin 101 → ℝ) : star (vec c) ⬝ᵥ vec d = (2 * ∑ i, c i * d i : ℝ) := by
  have (z : wide.Basis) : star (vec c) z * vec d z = (c (z.1 0) * d (z.1 0) : ℝ) := by
    rw [Pi.star_apply, vec, vec, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, mul_mul_mul_comm, sg_sq, mul_one]
  rw [dotProduct, sum_congr rfl fun z _ => this z, ← Complex.ofReal_sum, Fintype.sum_prod_type,
    Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 101)) _ (fun i => 2 * (c i * d i)) fun x => by simp, mul_sum]
theorem mass_vec (c : Fin 101 → ℝ) : mass (vec c) = 2 * ∑ i, c i * c i :=
  Complex.ofReal_injective ((mass_eq_dot _).trans (dot_vec c c))
theorem shift_vec (v : Fin 101 → ZMod 2) (c : Fin 101 → ℝ) : shift (S := wide) univ v (vec c) = vec fun i => c i * sg (v i) := by
  funext z
  simp only [shift, vec, mem_univ, if_true, sg_sub]
  congr 1; ring
/-- The weights of the vector that is measured, for the drawn point x. -/
def aim (x i : Fin 101) : ℝ := if i = x then 1 / 2 else 1 / 20
theorem sum_aim (x : Fin 101) (s t : ℝ) : ∑ i, aim x i * (if i = x then s else t) = s / 2 + 5 * t := by
  rw [← add_sum_erase _ _ (mem_univ x), sum_congr rfl (g := fun _ => t / 20) fun i hi => by
    simp only [aim, if_neg (ne_of_mem_erase hi)]; ring, sum_const, card_erase_of_mem (mem_univ x)]
  simp [aim]; ring
theorem dot_aim (x : Fin 101) : star (vec (aim x)) ⬝ᵥ vec (aim x) = 1 := by
  rw [dot_vec, show ∑ i, aim x i * aim x i = _ from sum_aim x (1 / 2) (1 / 20)]; norm_num
def test (x : Fin 101) : Fin 2 → Matrix wide.Basis wide.Basis ℂ := along (vec (aim x))
theorem mass_test (x : Fin 101) (c : Fin 101 → ℝ) : mass (test x 0 *ᵥ vec c) = (2 * ∑ i, aim x i * c i) ^ 2 := by
  rw [test, mass_along (dot_aim x), dot_vec, Complex.norm_real, Real.norm_eq_abs, sq_abs]
def first : wide.Basis → ℂ := vec fun _ => √(1 / 202)
theorem mass_first : mass first = 1 := by
  rw [first, mass_vec, Real.mul_self_sqrt (by norm_num)]; simp; norm_num
/-- The squared norm of the accepted part, after the layers on h' and h. -/
theorem last (x : Fin 101) (h h' : Fin 101 → ZMod 2) (e : ∀ c, c ≠ x → h' c = h c) :
    mass (test x 0 *ᵥ shift (S := wide) univ h (shift (S := wide) univ h' first)) = if h x = h' x then 121 / 202 else 81 / 202 := by
  have w (i : Fin 101) : √(1 / 202) * sg (h' i) * sg (h i) = if i = x then √(1 / 202) * (sg (h' x) * sg (h x)) else √(1 / 202) := by
    split
    · subst i; ring
    · rw [e i ‹_›, mul_assoc, sg_sq, mul_one]
  have r : √(1 / 202) ^ 2 = (1 / 202 : ℝ) := Real.sq_sqrt (by norm_num)
  rw [first, shift_vec, shift_vec, mass_test, sum_congr rfl fun i _ => by rw [w i], sum_aim]
  split
  · rw [‹h x = h' x›, sg_sq]; nlinarith
  · rw [sg_ne (Ne.symm ‹_›)]; nlinarith
theorem root {x a b : ℝ} (hb : 0 < b) (h : a ^ 2 ≤ x) (h' : x < b ^ 2) : a ≤ √x ∧ √x < b :=
  ⟨Real.le_sqrt_of_sq_le h, (Real.sqrt_lt' hb).2 h'⟩

/-- The adversary in Set. -/
def setter : Attacker Unit (Reprogram.Call (Fin 101) Unit) (Reprogram.Call.Reply (ZMod 2)) Bool :=
  ⟨wide, first, fun _ => twice (fun i => .ask (.ask i) .ret) (.set (unif (Fin 101 × Unit))) fun z => test z.1⟩
theorem setter_caps (o : Reprogram.Call (Fin 101) Unit → Bool) (h : ∀ i, o (.ask i)) (h' : ∀ p, o (.set p) = false) :
    setter.Caps o 1 2 2 0 :=
  ⟨mass_first, fun _ => caps_twice rfl (fun i => ⟨h i, Nat.one_pos, fun _ => trivial⟩) (h' _) fun _ => along_keeps (dot_aim _)⟩
theorem setter_sets (c : Reprogram.Call (Fin 101) Unit → Bool) (h : ∀ i, c (.ask i) = false) : Law.Calls c (setter.shadow ()) 1 :=
  calls_twice (o := (· matches .ask _)) ((setter_caps _ (fun _ => rfl) fun _ => rfl).2 ()) (by rintro (_ | _) <;> simp [h])
theorem setter_gap : Reprogram.gap (setter.shadow ()) = 10 / 101 ∧ Reprogram.masses (setter.shadow ()) (fun _ => none) = .ofReal (1 / 101) := by
  obtain ⟨g, m⟩ := set_twice (S := wide) (f := fun i => .ask (.ask i) .ret) (p := unif (Fin 101 × Unit))
    (op := fun z => test z.1) (ψ := first) (J := 1) (ZMod.card 2) mass_first rfl (fun _ => ⟨rfl, Nat.one_pos, fun _ => trivial⟩)
    (fun _ => along_keeps (dot_aim _)) (a := 121 / 202) (b := 81 / 202) (by norm_num) (by norm_num) fun z h h' e => by
      refine (last z.1 h h' e).trans ?_
      split <;> simp only [*, if_true, if_false]
  exact ⟨g.trans (by norm_num [abs_of_pos]), m.trans ((top_unif 101).trans (by norm_num))⟩
attribute [local irreducible] setter in
theorem gains : Gains := by
  obtain ⟨g, m⟩ := setter_gap
  have low (e : ℝ) (he : e < 10 / 101) : ¬ Reprogram.Resists (· matches .ask _) (setter.shadow ()) 1 0 1 (1 / 101) e := fun r => by
    have := r _ _ _ (through _) (fits_twice _ (by rintro (_ | _) <;> simp) (by rintro (_ | _) <;> simp))
    rw [run_it] at this
    linarith [this (setter_sets _ fun _ => rfl) m.le]
  have r := root (x := 1 * 2 * (1 / 101)) (a := 14 / 100) (b := 15 / 100) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨setter, setter_caps _ (fun _ => rfl) fun _ => rfl, fits_twice _ (fun _ h => h) (by rintro (_ | _) <;> simp), ?_, ?_, ?_,
    low _ (by norm_num), low _ (by norm_num), ?_, ?_, by linarith [r.2]⟩
  · rw [run_it]; exact setter_sets _ fun _ => rfl
  · rw [run_it]; exact m
  · rw [run_it]; exact g
  · rw [run_it, g]; norm_num
  · rw [run_it, g]; linarith [r.1]

/-- The law of one uniform point, and the adversary in ReprogramMany. -/
def pick : PMF (List (Fin 101) × Unit) := (unif (Fin 101)).map fun i => ([i], ())
def fresher : Attacker Unit (ReprogramMany.Call (Fin 101) Unit) (ReprogramMany.Call.Reply (ZMod 2)) Bool :=
  ⟨wide, first, fun _ => twice (fun i => .ask (.ask i) .ret) (.set pick) fun z => test (z.1.headD 0)⟩
theorem fresher_caps (o : ReprogramMany.Call (Fin 101) Unit → Bool) (h : ∀ i, o (.ask i)) (h' : ∀ p, o (.set p) = false) :
    fresher.Caps o 1 2 2 0 :=
  ⟨mass_first, fun _ => caps_twice rfl (fun i => ⟨h i, Nat.one_pos, fun _ => trivial⟩) (h' _) fun _ => along_keeps (dot_aim _)⟩
theorem pick_mass (x : Fin 101) : (pick.map fun z => x ∈ z.1) True = .ofReal (1 / 101) := by
  rw [pick, PMF.map_comp]
  exact (unif_map _ True x (fun z => by simp [eq_comm]) (n := 101) (Fintype.card_fin _)).trans (by norm_num)
attribute [local irreducible] ReprogramMany.Sets in
theorem fresher_sets : ReprogramMany.Sets (.ofReal (1 / 101)) (fresher.shadow ()) 1 :=
  sets_twice (S := wide) (f := fun i => .ask (.ask i) .ret) (p := pick) (op := fun z => test (z.1.headD 0)) (ψ := first) (J := 1)
    (fun _ => ⟨rfl, Nat.one_pos, fun _ => trivial⟩) fun x => (pick_mass x).le
theorem fresher_chances : ReprogramMany.chance false (fresher.shadow ()) = 1 / 2 + 10 / 101 ∧ ReprogramMany.chance true (fresher.shadow ()) = 1 / 2 := by
  obtain ⟨c0, c1, -⟩ := fresh_twice (S := wide) (f := fun i => .ask (.ask i) .ret) (p := pick)
    (op := fun z => test (z.1.headD 0)) (ψ := first) (ZMod.card 2) mass_first ((fresher_caps isAsk (fun _ => rfl) fun _ => rfl).2 ())
    (fun z => z.1.headD 0) (a := 121 / 202) (b := 81 / 202) (by norm_num) (by norm_num)
    (fun z hz => by obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz; rfl) fun z h h' e => by
      refine (last _ h h' e).trans ?_
      split <;> simp only [*, if_true, if_false]
  exact ⟨c0.trans (by norm_num), c1.trans (by norm_num)⟩
attribute [local irreducible] fresher ReprogramMany.Sets in
theorem gainsFresh : GainsFresh := by
  obtain ⟨c0, c1⟩ := fresher_chances
  have r := root (x := 2 * 1 * (1 / 101)) (a := 14 / 100) (b := 15 / 100) (by norm_num) (by norm_num) (by norm_num)
  have r' := root (x := 1 / 2 + 2 * 1 * (1 / 101)) (a := 7 / 10) (b := 73 / 100) (by norm_num) (by norm_num) (by norm_num)
  have r'' := root (x := 1 / 2 + 10 / 101) (a := 0) (b := 8 / 10) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨fresher, fresher_caps _ (fun _ => rfl) fun _ => rfl, fits_twice _ (fun _ h => h) (by rintro (_ | _) <;> simp), ?_, ?_, ?_,
    fun r => ?_, ?_, by linarith [r.2, r'.2]⟩
  · rw [run_it]; exact fresher_sets
  · rw [run_it]; exact c0
  · rw [run_it]; exact c1
  · have := r _ _ _ (through _) (fits_twice _ (by rintro (_ | _) <;> simp) (by rintro (_ | _) <;> simp))
    rw [run_it] at this
    have := (this fresher_sets).1
    rw [Near, add_zero, c0, c1, Real.sqrt_le_sqrt_iff (by norm_num)] at this
    norm_num at this
  · unfold Near; linarith [r.1, r'.1, r''.2]
end Quantum.ReprogramWit
