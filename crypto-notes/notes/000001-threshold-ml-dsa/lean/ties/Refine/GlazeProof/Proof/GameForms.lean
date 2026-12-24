import Refine.GlazeProof.Statement.Game
/-! # A form of the game as a function of a reading -/
noncomputable section
namespace Refine.Glaze.Argument
open Classical Rust Finset MvPolynomial
open Common (Bytes Seed Dig fixed)
open Fips204.Keccak (encodeString)
open _root_.Glaze.Game hiding Proof entry digit slack
variable {Γ : Setting}

/-- A monomial, read with the weight of its column. The constant reads as zero. -/
def term (R : Reading) (m : Spot →₀ ℕ) : Score :=
  if m = 0 then 0 else
    R.weight ((if h : m.support.Nonempty then h.choose.2 else 0 : Fin 16) : ℕ) * m.prod fun c k => R.value (c.1, c.2) ^ k
def readOf (R : Reading) : Form →ₗ[Score] Score := (basisMonomials Spot Score).constr Score (term R)
theorem read_monomial (R : Reading) (m : Spot →₀ ℕ) (a : Score) : readOf R (monomial m a) = a * term R m := by
  have : (monomial m a : Form) = a • basisMonomials Spot Score m := by rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [this, map_smul, readOf, Module.Basis.constr_basis, smul_eq_mul]
theorem read_sum (R : Reading) (g : Form) : readOf R g = ∑ m ∈ g.support.erase 0, g.coeff m * term R m := by
  conv_lhs => rw [g.as_sum, map_sum]
  simp only [read_monomial]
  exact (sum_erase _ (by simp [term])).symm
theorem read_spread (wt row : ℕ → F) (g : Form) :
    spread (S := Score) g (fun c => wt c) (fun r => row r) = readOf ⟨wt, fun p => row p.1⟩ g := by
  rw [read_sum, spread]
  exact sum_congr rfl fun m hm => by rw [term, if_neg (ne_of_mem_erase hm), smul_eq_mul]
theorem read_eval (w : Place → F) (g : Form) : MvPolynomial.eval (onSpots w) g = readOf ⟨1, w⟩ g + g.coeff 0 := by
  induction g using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [read_monomial, eval_monomial, coeff_monomial, term]
    by_cases h : m = 0
    · subst h; simp
    · rw [if_neg h, if_neg h, add_zero]
      exact congrArg (a * ·) (one_mul _).symm
  | add p q hp hq => rw [map_add, map_add, MvPolynomial.coeff_add, hp, hq]; ring

/-- The form g reads as φ and has the constant k. -/
def Is (g : Form) (φ : Reading → Score) (k : Score) : Prop := (∀ R, readOf R g = φ R) ∧ g.coeff 0 = k
namespace Is
variable {g g' : Form} {φ φ' : Reading → Score} {k k' : Score}
theorem congr (h : Is g φ k) (e : ∀ R, φ R = φ' R) (e' : k = k') : Is g φ' k' := ⟨fun R => (h.1 R).trans (e R), h.2.trans e'⟩
theorem add (h : Is g φ k) (h' : Is g' φ' k') : Is (g + g') (fun R => φ R + φ' R) (k + k') :=
  ⟨fun R => by rw [map_add, h.1, h'.1], by rw [MvPolynomial.coeff_add, h.2, h'.2]⟩
theorem sub (h : Is g φ k) (h' : Is g' φ' k') : Is (g - g') (fun R => φ R - φ' R) (k - k') :=
  ⟨fun R => by rw [map_sub, h.1, h'.1], by rw [coeff_sub, h.2, h'.2]⟩
theorem neg (h : Is g φ 0) : Is (-g) (fun R => -φ R) 0 := ⟨fun R => by rw [map_neg, h.1], by rw [coeff_neg, h.2, neg_zero]⟩
theorem zero : Is 0 (fun _ => 0) 0 := ⟨fun _ => map_zero _, rfl⟩
theorem sum {ι : Type} (s : Finset ι) {f : ι → Form} {ψ : ι → Reading → Score} (h : ∀ i ∈ s, Is (f i) (ψ i) 0) :
    Is (∑ i ∈ s, f i) (fun R => ∑ i ∈ s, ψ i R) 0 :=
  ⟨fun R => by rw [map_sum]; exact sum_congr rfl fun i hi => (h i hi).1 R, by
    rw [coeff_sum]; exact sum_eq_zero fun i hi => (h i hi).2⟩
theorem const {c : Form} (a : Score) (e : c = C a) : Is c (fun _ => 0) a :=
  ⟨fun R => by rw [e, C_apply, read_monomial]; simp [term], by rw [e]; simp⟩
theorem scale {c : Form} (a : Score) (e : c = C a) (h : Is g φ 0) : Is (c * g) (fun R => a * φ R) 0 :=
  ⟨fun R => by rw [e, ← smul_eq_C_mul, map_smul, h.1, smul_eq_mul], by rw [e, coeff_C_mul, h.2, mul_zero]⟩
end Is

theorem spot_place {n f i : ℕ} (e : n = 16 * f + i) (h : n < 2336) : (((spot n).1 : ℕ), ((spot n).2 : ℕ)) = entry f i := by
  show (n / 16 % 146, n % 16) = (f + i / 16, i % 16)
  congr 1 <;> omega
theorem Is.at {n : ℕ} (f i : ℕ) (e : n = 16 * f + i) (h : n < 2336) :
    Is (Glaze.Game.entry n) (fun R => R.one (entry f i)) 0 := by
  refine ⟨fun R => ?_, by simp [Glaze.Game.entry, coeff_X]⟩
  have ne : (Finsupp.single (spot n) 1).support.Nonempty := by simp
  have ch : ne.choose = spot n := mem_singleton.1 (Finsupp.support_single_subset ne.choose_spec)
  beta_reduce
  rw [Glaze.Game.entry, X, read_monomial, one_mul, term, if_neg (by simp), dif_pos ne, ch, Finsupp.prod_single_index (by simp),
    pow_one, Reading.one, ← spot_place e h]
theorem Is.pair {n n' : ℕ} (f i f' i' : ℕ) (e : n = 16 * f + i) (h : n < 2336) (e' : n' = 16 * f' + i') (h' : n' < 2336)
    (c : i % 16 = i' % 16) : Is (Glaze.Game.entry n * Glaze.Game.entry n') (fun R => R.two (entry f i) (entry f' i')) 0 := by
  have nz : Finsupp.single (spot n) 1 + Finsupp.single (spot n') 1 ≠ 0 := fun z => by
    have := congrArg (· (spot n)) z
    simp at this
  simp only [Glaze.Game.entry, X, monomial_mul, mul_one]
  refine ⟨fun R => ?_, by rw [coeff_monomial, if_neg nz]⟩
  have ne : (Finsupp.single (spot n) 1 + Finsupp.single (spot n') 1).support.Nonempty := Finsupp.support_nonempty_iff.2 nz
  have same : (spot n').2 = (spot n).2 := Fin.ext (by show n' % 16 = n % 16; omega)
  have ch : ne.choose.2 = (spot n).2 := by
    obtain k | k := mem_union.1 (Finsupp.support_add ne.choose_spec) <;> rw [mem_singleton.1 (Finsupp.support_single_subset k)]
    exact same
  beta_reduce
  rw [read_monomial, one_mul, term, if_neg nz, dif_pos ne, ch, Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp), pow_one, pow_one, Reading.two, ← spot_place e h,
    ← spot_place e' h', mul_assoc]
theorem nine_C (k : ℕ) : (9 ^ k : Form) = C (9 ^ k) := by rw [map_pow, map_ofNat]
theorem Is.digits {n : ℕ} (f i m : ℕ) (e : n = 16 * f + i) (h : n + m ≤ 2336) :
    Is (Glaze.Game.digits n m) (fun R => R.digits (entry f) i m) 0 :=
  .sum _ fun k hk => .scale _ (nine_C k) (.at f (i + k) (by omega) (by have := mem_range.1 hk; omega))
theorem Is.dir (t : ℕ) (h : t < 257) :
    Is (∑ k ∈ range 4, 9 ^ k * Glaze.Game.entry (272 * k + t)) (fun R => R.a t) 0 :=
  .sum _ fun k hk => .scale _ (nine_C k) (.at 0 (272 * k + t) (by omega) (by have := mem_range.1 hk; omega))
theorem Is.square (t : ℕ) (h : t < 257) : Is ((∑ k ∈ range 4, 9 ^ k * Glaze.Game.entry (272 * k + t)) ^ 2)
    (fun R => ∑ k ∈ range 4, ∑ k' ∈ range 4, 9 ^ (k + k') * R.two (aDigit k t) (aDigit k' t)) 0 := by
  rw [pow_two, sum_mul_sum]
  refine .sum _ fun k hk => .sum _ fun k' hk' => ?_
  have := mem_range.1 hk
  have := mem_range.1 hk'
  rw [mul_mul_mul_comm, ← pow_add]
  exact .scale _ (nine_C _) (.pair 0 _ 0 _ (by omega) (by omega) (by omega) (by omega) (by omega))

end Refine.Glaze.Argument
