import Aggregate.Circuit.Proof.Fidelity.Place
import Aggregate.Circuit.Statement.Fidelity.Context
/-! # From a recording to the rows of a run at the fixed fields

This module fixes the fields `K` and `E4` of section 1 of specs/aggregate-proof-system.md as a model of the circuit's
arithmetic, with bitwise AND and the call of the permutation of item 5 of the constraint system. It proves that 1, Y,
Y^2, Y^3 are linearly independent over `K` and that every element of `K` is a square. It then takes an assignment that
meets a recording `R` in the bit basis `β`, with a statement whose word 0 is 1, and a recorded run of a circuit
that raised no failure, left no pending form and has all its rows, calls and ANDs in `R` (`Within`).
`good_of_meets` proves that such an assignment
meets every row, call and AND of the run
in this model (`Good`). -/
open Aggregate.Iop.Keccak Aggregate.Iop.Placement

open Finset Polynomial Classical

namespace Aggregate.Iop.Fidelity

open Aggregate.Iop.Fields Aggregate.Iop.Placement

/-- The element of K whose 64 bits in the basis `β` are given by `f`. Bit i is the coefficient of X^i. -/
noncomputable def ofBits (f : Fin 64 → ZMod 2) : K := β.equivFun.symm f

/-- Column `c` of one call instance of the permutation, computed from its input columns `col`, as in item 5 of the
constraint system. Input lane l is column l for l < 16, column l - 1 for l from 17 to 24, and lane 16 is zero. The
function runs both halves of six rounds and returns lane c - 49 if `c` < 56, and lane c - 39 otherwise. -/
noncomputable def perm (col : ℕ → K) (c : ℕ) : K :=
  let l := if c < 56 then c - 49 else c - 39
  ofBits (Keccak.half 1 (Keccak.half 0 (fun x y z =>
    if Keccak.lane x y < 16 then bit β (col (Keccak.lane x y)) z
    else if 17 ≤ Keccak.lane x y then bit β (col (Keccak.lane x y - 1)) z else 0))
    (Fin.ofNat 5 l) (Fin.ofNat 5 (l / 5)))

theorem powers_free (f : ℕ → K) (h : ∑ p ∈ range 4, algebraMap K E4 (f p) * Y ^ p = 0) :
    ∀ p < 4, f p = 0 := by
  have hq : AdjoinRoot.mk mod4 (∑ p ∈ range 4, monomial p (f p)) = 0 := by
    rw [← h, map_sum]
    exact sum_congr rfl fun p _ => by rw [← C_mul_X_pow_eq_monomial]; simp [Y, AdjoinRoot.algebraMap_eq]
  have hz : ∑ p ∈ range 4, monomial p (f p) = (0 : K[X]) := by
    refine eq_zero_of_dvd_of_degree_lt (AdjoinRoot.mk_eq_zero.1 hq) ?_
    rw [degree_eq_natDegree mod4_monic.ne_zero, mod4_natDegree]
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe 4)).2 fun p hp => ?_)
    exact (degree_monomial_le _ _).trans_lt (by exact_mod_cast mem_range.1 hp)
  intro p hp
  have := congrArg (fun q => q.coeff p) hz
  simpa [finsetSum_coeff, coeff_monomial, hp] using this

theorem roots_K (k : K) : ∃ s, s * s = k := by
  have : Finite K := Finite.of_injective _ (algebraMap K E2).injective
  have two : (2 : K) = 0 := (algebraMap K E4).injective (by rw [map_ofNat, map_zero]; exact CharTwo.two_eq_zero)
  refine Finite.surjective_of_injective (f := fun s : K => s * s) (fun a b h => ?_) k
  have : (a - b) * (a - b) = 0 := by
    dsimp only at h; linear_combination h + (b * b - a * b) * two
  exact sub_eq_zero.1 (mul_self_eq_zero.1 this)

/-- The model of the circuit's arithmetic at the fields K and E4. It tests for zero and for membership in K, takes
constants as embedded words and uses the powers of Y, with bitwise AND as `band` and `perm` as the call of the
permutation. It proves characteristic two, that the constant word 1 is one, that 1, Y, Y^2, Y^3 are free over K, and
that every element of K is a square. -/
noncomputable def pinned : Model K E4 where
  O := ⟨fun c => decide (c = 0), fun c => decide (∃ k, c = algebraMap K E4 k),
    fun n => algebraMap K E4 (Fields.word n), fun i => Y ^ i⟩
  wd := Fields.word
  band a b := ofBits fun z => bit β a z * bit β b z
  U := perm
  two := CharTwo.two_eq_zero
  zero _ h := of_decide_eq_true h
  isK _ h := of_decide_eq_true h
  ck _ := rfl
  one := by
    rw [Fields.word, sum_eq_single 0 (fun k _ hk => by simp [Nat.testBit_one_eq_true_iff_self_eq_zero, hk]) (by simp)]
    simp
  free := powers_free
  roots := roots_K

/-- The recording `R` holds every row, call of the permutation and AND instance of the recorded run `s`. The field `ok`
says that `s` raised no failure and left no pending row. The fields `plain` and `lin` put each plain and each linear
row of `s` in `R`, and `grp` puts each grouped row of at most 16 products, padded to 16, in `R.groups`. The field
`ran` puts each call of the permutation in `R.units` with `R.unitA` true, and `ands` puts each AND instance below
`R.nand`. -/
structure Within (s : Sh E4) (R : Recorded E4) : Prop where
  ok : s.bad = false ∧ s.pend = []
  plain : ∀ r ∈ s.plain, r.2 ∈ R.plain
  grp : ∀ r ∈ s.grp, r.2.1.length ≤ 16 ∧ (fun i : Fin 16 => ((r.2.1.getD i ([], [])).1,
    (r.2.1.getD i ([], [])).2, if i = 0 then r.2.2 else [])) ∈ R.groups
  lin : ∀ r ∈ s.lin, r.2 ∈ R.lins
  ran : ∀ u ∈ s.ran, u ∈ R.units ∧ R.unitA u = true
  ands : ∀ n ∈ s.ands, n < R.nand

theorem eq_ofBits {a : K} {f : Fin 64 → ZMod 2} (h : ∀ z, bit β a z = f z) : a = ofBits f := by
  rw [ofBits, LinearEquiv.eq_symm_apply]; exact funext h

theorem sum_pad (σ : ℕ → K) (l : List (Lc E4 × Lc E4)) (n : ℕ) (h : l.length ≤ n) :
    ∑ i ∈ range n, ev σ (l.getD i ([], [])).1 * ev σ (l.getD i ([], [])).2 =
      (l.map fun p => ev σ p.1 * ev σ p.2).sum := by
  induction l generalizing n with
  | nil => simp
  | cons a l ih =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at h; omega⟩
    rw [sum_range_succ', List.map_cons, List.sum_cons, ← ih n (by simpa using h), add_comm]
    simp

theorem good_of_meets {s : Sh E4} {R : Recorded E4} {sl : ℕ} {st : List K} {σ : ℕ → K}
    (h : Meets β R sl st σ) (w : Within s R) (h1 : st.head? = some 1) : Good pinned σ s := by
  refine ⟨w.ok.1, ?_, fun r hr => h.plain _ (w.plain r hr), fun r hr => ?_,
    fun r hr => h.lins _ (w.lin r hr), by simp [w.ok.2], fun u hu c h49 h64 => ?_, fun n hn => ?_⟩
  · have := h.stmt 0 (by positivity)
    cases st with
    | nil => simp at h1
    | cons a t => simp at h1; simpa [h1, stmt, Placement.var, kStmt] using this
  · have := h.groups _ (w.grp r hr).2
    rw [← sum_pad σ _ 16 (w.grp r hr).1, ← Fin.sum_univ_eq_sum_range
      (fun i => ev σ (r.2.1.getD i ([], [])).1 * ev σ (r.2.1.getD i ([], [])).2)]
    refine this.trans ?_
    rw [sum_eq_single 0 (fun i _ hi => by simp [hi, Placement.eval]) (by simp)]; rfl
  · have hu' := h.units u (w.ran u hu).1
    rw [(w.ran u hu).2] at hu'
    have e : ∀ c, Placement.var kUnit (64 * u + c) = unitCol u c := fun c => by
      simp [Placement.var, kUnit, unitCol, add_assoc]
    simp only [Placement.UnitRel, e] at hu'
    refine eq_ofBits fun z => ?_
    set l := if c < 56 then c - 49 else c - 39 with hl
    have hl25 : l < 25 := by rw [hl]; split_ifs <;> omega
    have lane : Keccak.lane (Fin.ofNat 5 l) (Fin.ofNat 5 (l / 5)) = l := by
      simp only [Keccak.lane, Fin.val_ofNat]; omega
    have hs : Keccak.half 0 (fun x y z =>
        if Keccak.lane x y < 16 then bit β (if Keccak.lane x y < 24 then σ (unitCol u (Keccak.lane x y)) else 0) z
        else if 17 ≤ Keccak.lane x y then bit β (if Keccak.lane x y - 1 < 24 then
          σ (unitCol u (Keccak.lane x y - 1)) else 0) z else 0) =
        fun x y z => bit β (σ (unitCol u (24 + Keccak.lane x y))) z := by
      rw [← hu'.1]; congr 1; funext x y z
      have := lane_lt x y
      by_cases a : Keccak.lane x y < 16
      · rw [if_pos a, if_pos a, if_pos (by omega)]
      by_cases b : 17 ≤ Keccak.lane x y
      · rw [if_neg a, if_neg a, if_pos b, if_pos (by omega), if_pos ⟨trivial, b⟩]
      · rw [if_neg a, if_neg a, if_neg b, if_neg (fun h => b h.2), if_neg (by omega)]
    rw [hs]
    have t := hu'.2 (Fin.ofNat 5 l) (Fin.ofNat 5 (l / 5))
    rw [lane] at t
    by_cases hc : c < 56
    · rw [t.1 (by rw [hl, if_pos hc]; omega), show 49 + l = c by rw [hl, if_pos hc]; omega]
    · rw [t.2 trivial (by rw [hl, if_neg hc]; omega), show 39 + l = c by rw [hl, if_neg hc]; omega]
  · refine eq_ofBits fun z => ?_
    simpa [Placement.var, kAnd, andCol, add_assoc] using h.ands n (w.ands n hn) z

end Aggregate.Iop.Fidelity
