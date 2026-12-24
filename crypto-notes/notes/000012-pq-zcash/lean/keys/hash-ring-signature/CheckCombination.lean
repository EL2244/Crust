import Mathlib
open Finset MvPolynomial
namespace RingRelationChecks
variable {K : Type*} [Field K]

/-! ## A random combination of constraints -/

/-- The fraction of all points at which p holds. -/
noncomputable def frac {α : Type*} [Fintype α] (p : α → Prop) : ℚ≥0 :=
  open Classical in ((univ.filter p).card : ℚ≥0) / Fintype.card α

/-- Γ: the constraints, polynomials in the challenges indexed by σ, combined with one coefficient λ each. -/
noncomputable def comb {Cn σ : Type*} [Fintype Cn] (chk : Cn → MvPolynomial σ K) (x : Cn ⊕ σ → K) : K :=
  ∑ c, x (.inl c) * eval (fun i => x (.inr i)) (chk c)

theorem combine [Fintype K] {Cn σ : Type*} [Fintype Cn] [Fintype σ] [DecidableEq (Cn ⊕ σ)] (d : ℕ)
    (chk : Cn → MvPolynomial σ K) (hd : ∀ c, (chk c).totalDegree ≤ d) :
    frac (fun x => comb chk x = 0) ≤ (d + 1 : ℕ) / Fintype.card K ∨ ∀ c ρ, eval ρ (chk c) = 0 := by
  classical
  let e := Fintype.equivFin (Cn ⊕ σ)
  let G : MvPolynomial (Fin _) K := ∑ c, X (e (.inl c)) * rename (fun i => e (.inr i)) (chk c)
  have ev : ∀ x, eval x G = comb chk (x ∘ e) := fun x => by
    simp [G, comb, eval_rename, Function.comp_def]
  by_cases z : G = 0
  · refine .inr fun c ρ => ?_
    have := ev fun j => Sum.elim (Pi.single c 1) ρ (e.symm j)
    simpa [z, comb, Pi.single_apply] using this.symm
  · have hG : G.totalDegree ≤ d + 1 := totalDegree_finsetSum_le fun c _ => (totalDegree_mul _ _).trans (by
      have := (totalDegree_rename_le (fun i => e (.inr i)) (chk c)).trans (hd c)
      rw [totalDegree_X]; omega)
    have := schwartz_zippel_totalDegree z (univ : Finset K)
    simp only [Fintype.piFinset_univ, card_univ, ev] at this
    refine .inl (le_trans (le_of_eq ?_) (this.trans (by gcongr)))
    unfold frac
    congr 1
    · norm_cast
      exact (card_equiv (e.arrowCongr (Equiv.refl K)) (by
        intro x; simp [Equiv.arrowCongr, Function.comp_def]))
    · simp

/-! ## Selectors -/

section
variable {σ I : Type*} [Fintype I] [DecidableEq I]
/-- The bit vector with support S. -/
def bit (S : Finset I) (i : I) : K := if i ∈ S then 1 else 0
/-- e_d(ρ_1 b_1, ρ_2 b_2, …) for the bit vector b with support S, where entry i has the challenge j i. -/
noncomputable def es (j : I → σ) (d : ℕ) (S : Finset I) : MvPolynomial σ K :=
  ∑ T ∈ powersetCard d univ, ∏ i ∈ T, (X (j i) * C (bit S i))
theorem es_deg (j : I → σ) (d S) : (es (K := K) j d S).totalDegree ≤ d :=
  totalDegree_finsetSum_le fun T hT => (totalDegree_finsetProd _ _).trans ((sum_le_card_nsmul _ _ 1 fun i _ =>
    (totalDegree_mul _ _).trans (by simp)).trans (by simp [(mem_powersetCard.mp hT).2]))
omit [Fintype I] in
theorem prod_bit (T S : Finset I) : ∏ i ∈ T, (bit S i : K) = if T ⊆ S then 1 else 0 := by
  simp only [bit, prod_ite_zero, prod_const_one]; rfl
theorem es_weight (j : I → σ) (hj : j.Injective) (d S) (h : ∀ ρ, eval ρ (es (K := K) j d S) = 0) : S.card < d := by
  by_contra n
  obtain ⟨T0, a, b⟩ := exists_subset_card_eq (not_lt.mp n)
  have := h (Function.extend j (bit T0) 0)
  simp only [es, map_sum, map_prod, map_mul, eval_X, eval_C, hj.extend_apply, prod_mul_distrib, prod_bit] at this
  rw [sum_eq_single T0 (fun T hT n => ?_) (by simp [b])] at this
  · simp [a] at this
  · rw [if_neg fun s => n (eq_of_subset_of_card_le s (by rw [b, (mem_powersetCard.mp hT).2])), zero_mul]
theorem es_zero (j : I → σ) (d S) (h : S.card < d) : es (K := K) j d S = 0 :=
  sum_eq_zero fun T hT => by
    rw [prod_mul_distrib, ← map_prod, prod_bit, if_neg fun s => by
      have := card_le_card s; rw [(mem_powersetCard.mp hT).2] at this; omega]
    simp
end

/-- A table. Each row has a subset of size dt of the tile selector's entries I and one of size db of the cell
selector's entries J. Z and χ have the coordinates Option M. Entry i of either selector takes the challenge ρ
at an index in L. -/
structure Tab (K I J L M Rw : Type*) (dt db : ℕ) where
  (rows : Finset Rw) (top : Rw → Finset I) (bot : Rw → Finset J) (ht : ∀ r, (top r).card = dt)
  (hb : ∀ r, (bot r).card = db) (inj : ∀ r r', top r = top r' → bot r = bot r' → r = r')
  (Z χ : Rw → Option M → K) (c : Rw → K) (ρt : I ↪ L) (ρb : J ↪ L)
/-- An input: the supports of its two selectors, and its line. -/
structure Inp (K I J M : Type*) where
  (S : Finset I) (S' : Finset J) (α : Option M → K) (u : K)

variable {I J L M Rw : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype M] {dt db : ℕ}
  (t : Tab K I J L M Rw dt db) (w : Inp K I J M)

/-- Polynomials in the challenges r_2, …, r_m, r' and ρ. -/
abbrev P (K L M : Type*) [Field K] := MvPolynomial (Option M ⊕ L) K
noncomputable def r : Option M → P K L M
  | none => 1
  | some e => X (.inl (some e))
noncomputable def r' : P K L M := X (.inl none)
/-- The bracket ⟨φ⟩. -/
noncomputable def br (φ : Rw → P K L M) : P K L M :=
  ∑ E ∈ t.rows, C ((∏ i ∈ t.top E, bit w.S i) * ∏ i ∈ t.bot E, bit w.S' i) * φ E
noncomputable def rsum (a : Option M → K) : P K L M := ∑ e, r e * C (a e)
/-- The three constraints of an input: membership g, and the two weights. -/
noncomputable def three (g : P K L M) : Fin 3 → P K L M :=
  ![g, es (fun i => .inr (t.ρt i)) (dt + 1) w.S, es (fun i => .inr (t.ρb i)) (db + 1) w.S']
/-- Membership for a transaction's input of value v. -/
noncomputable def mem (v : K) : P K L M :=
  br t w (fun E => rsum (t.Z E) + r' * C (t.c E)) + br t w (fun E => rsum (t.χ E)) * C w.u
    + br t w 1 * (rsum w.α + r' * C w.u) + r' * C v
/-- Membership for a ring. -/
noncomputable def memRing : P K L M := br t w (fun E => rsum (t.Z E)) + rsum w.α + r' * (br t w 1 + 1)
noncomputable def chk (v : K) := three t w (mem t w v)
/-- The row E lies on the input's line and carries the value v. -/
def On (E : Rw) (v : K) : Prop := E ∈ t.rows ∧ (∀ e, t.Z E e = w.α e + t.χ E e * w.u) ∧ v = t.c E + w.u
/-- The input is real, or a dummy (I = 0) of value zero. -/
def Ok (v : K) : Prop := (∃ E, On t w E v) ∨ br t w 1 = 0 ∧ v = 0

omit [Fintype I] [Fintype J] [Fintype M] in
theorem br_row {E} (hE : E ∈ t.rows) (a : t.top E = w.S) (b : t.bot E = w.S') (φ) : br t w φ = φ E := by
  rw [br, sum_eq_single_of_mem E hE fun E' _ n => ?_]
  · simp [prod_bit, a, b]
  · simp only [prod_bit]
    split_ifs with u v
    · exact absurd (t.inj _ _ (eq_of_subset_of_card_le (a ▸ u) (by rw [t.ht, t.ht]))
        (eq_of_subset_of_card_le (b ▸ v) (by rw [t.hb, t.hb]))) n
    all_goals simp
omit [Fintype I] [Fintype J] [Fintype M] in
theorem br_cases (a : w.S.card ≤ dt) (b : w.S'.card ≤ db) :
    (∃ E ∈ t.rows, ∀ φ, br t w φ = φ E) ∨ ∀ φ, br t w φ = 0 := by
  by_cases e : ∃ E ∈ t.rows, t.top E ⊆ w.S ∧ t.bot E ⊆ w.S'
  · obtain ⟨E, hE, u, v⟩ := e
    exact .inl ⟨E, hE, br_row t w hE (eq_of_subset_of_card_le u (by rwa [t.ht]))
      (eq_of_subset_of_card_le v (by rwa [t.hb]))⟩
  · refine .inr fun φ => sum_eq_zero fun E hE => ?_
    simp only [prod_bit]
    split_ifs with u v
    · exact absurd ⟨E, hE, u, v⟩ e
    all_goals simp
theorem rsum_deg (a : Option M → K) : (rsum a : P K L M).totalDegree ≤ 1 :=
  totalDegree_finsetSum_le fun e _ => (totalDegree_mul _ _).trans (by cases e <;> simp [r])
omit [Fintype M] in
theorem r'_deg (a : P K L M) (h : a.totalDegree ≤ 0) : (r' * a).totalDegree ≤ 1 :=
  (totalDegree_mul _ _).trans (by simp [r']; omega)
omit [Fintype I] [Fintype J] [Fintype M] in
theorem br_deg (φ d) (h : ∀ E, (φ E).totalDegree ≤ d) : (br t w φ).totalDegree ≤ d :=
  totalDegree_finsetSum_le fun E _ => (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact h E)
omit [Fintype M] in
theorem three_deg (g) (h : g.totalDegree ≤ 1) (c) : (three t w g c).totalDegree ≤ max dt db + 1 := by
  fin_cases c
  · exact h.trans (by omega)
  · exact (es_deg _ _ _).trans (by omega)
  · exact (es_deg _ _ _).trans (by omega)
theorem add_deg {σ} {a b : MvPolynomial σ K} {d} (x : a.totalDegree ≤ d) (y : b.totalDegree ≤ d) :
    (a + b).totalDegree ≤ d := (totalDegree_add _ _).trans (max_le x y)
theorem chk_deg (v c) : (chk t w v c).totalDegree ≤ max dt db + 1 := by
  have z := br_deg t w 1 0 (by simp)
  refine three_deg t w _ (add_deg (add_deg (add_deg (br_deg _ _ _ _ fun E => add_deg (rsum_deg _) (r'_deg _ (by simp)))
    ((totalDegree_mul _ _).trans ?_)) ((totalDegree_mul _ _).trans ?_)) (r'_deg _ (by simp))) c
  · simpa using br_deg t w _ 1 fun E => rsum_deg (t.χ E)
  · have := add_deg (rsum_deg (L := L) w.α) (r'_deg (C w.u) (by simp)); omega
/-- A form Σ r_e a_e + r' b that vanishes for all challenges has zero coefficients. -/
theorem coeffs (a : Option M → K) (b : K) (h : ∀ ρ, eval ρ (rsum a + r' * C b : P K L M) = 0) :
    (∀ e, a e = 0) ∧ b = 0 := by
  classical
  have z := h 0
  simp [rsum, r, r', Fintype.sum_option] at z
  refine ⟨fun e => ?_, ?_⟩
  · cases e with
    | none => exact z
    | some e => simpa [rsum, r, r', Fintype.sum_option, Pi.single_apply, z] using h (Pi.single (.inl (some e)) 1)
  · simpa [rsum, r, r', Fintype.sum_option, Pi.single_apply, z] using h (Pi.single (.inl none) 1)
omit [Fintype M] in
theorem three_cases (g) (h : ∀ c ρ, eval ρ (three t w g c) = 0) :
    (∃ E ∈ t.rows, ∀ φ, br t w φ = φ E) ∨ ∀ φ, br t w φ = 0 :=
  br_cases t w (Nat.lt_succ_iff.mp (es_weight _ (fun a b e => by simpa using e) _ _ (h 1)))
    (Nat.lt_succ_iff.mp (es_weight _ (fun a b e => by simpa using e) _ _ (h 2)))
omit [Fintype I] [Fintype J] in
theorem mem_row {E} (i : ∀ φ, br t w φ = φ E) (v) : mem t w v =
    rsum (fun e => t.Z E e + (w.α e + t.χ E e * w.u)) + r' * C (v + (t.c E + w.u)) := by
  simp only [mem, i, rsum, Pi.one_apply, map_add, map_mul, mul_add, sum_add_distrib, sum_mul, mul_assoc]; ring
variable [CharP K 2]
theorem chk_ok (v) (h : ∀ c ρ, eval ρ (chk t w v c) = 0) : Ok t w v := by
  have g : ∀ ρ, eval ρ (mem t w v) = 0 := h 0
  rcases three_cases t w _ h with ⟨E, hE, i⟩ | i
  · rw [mem_row t w i] at g
    have := coeffs _ _ g
    exact .inl ⟨E, hE, fun e => CharTwo.add_eq_zero.mp (this.1 e), CharTwo.add_eq_zero.mp this.2⟩
  · exact .inr ⟨i _, (coeffs (L := L) (M := M) 0 v (by simpa [mem, i, rsum] using g)).2⟩

/-! ## Lemma 2 for a ring -/

/-- Lemma 2(b) for a ring. -/
theorem ring_sound [Fintype K] [Fintype L] [DecidableEq (Fin 3 ⊕ Option M ⊕ L)] (h : ∀ E ∈ t.rows, t.Z E ≠ w.α) :
    frac (fun x => comb (three t w (memRing t w)) x = 0) ≤ (max dt db + 2 : ℕ) / Fintype.card K := by
  have z := br_deg t w 1 0 (by simp)
  refine (combine _ _ (three_deg t w _ (add_deg (add_deg (br_deg _ _ _ _ fun E => rsum_deg _) (rsum_deg _))
    (r'_deg _ (add_deg z (by simp)))))).resolve_right fun a => ?_
  have g : ∀ ρ, eval ρ (memRing t w) = 0 := a 0
  rcases three_cases t w _ a with ⟨E, hE, i⟩ | i
  · refine h E hE (funext fun e => CharTwo.add_eq_zero.mp ((coeffs (L := L) (fun e => t.Z E e + w.α e) (1 + 1) ?_).1 e))
    simpa [memRing, i, rsum, mul_add, sum_add_distrib] using g
  · exact one_ne_zero (coeffs (L := L) w.α 1 (by simpa [memRing, i] using g)).2
/-- Lemma 2(a) for a ring. -/
theorem ring_complete {E} (hE : E ∈ t.rows) (a : t.top E = w.S) (b : t.bot E = w.S') (h : t.Z E = w.α) (x) :
    comb (three t w (memRing t w)) x = 0 := by
  have : memRing t w = 0 := by simp [memRing, br_row t w hE a b, h, CharTwo.add_self_eq_zero]
  simp [comb, three, Fin.sum_univ_three, this, ← a, ← b, es_zero, t.ht, t.hb]

/-! ## The adder

A vector of bits is written as the natural number with those binary digits. There are n chunks of k bits. -/

/-- A bit as an element of K. -/
def bk (b : Bool) : K := if b then 1 else 0
/-- The factor 1 + b ξ^(2^a). -/
noncomputable def fac (b : Bool) (a : ℕ) : Polynomial K := 1 + Polynomial.C (bk b) * Polynomial.X ^ 2 ^ a
/-- The adder's data: output values, the first input's value, the public f and φ, and the carry variables. -/
structure Add where
  (o1 o2 v1 f φ : ℕ) (cy : ℕ → ℕ)
variable (k n : ℕ) (A : Add)
/-- The carry into chunk j: none for the first, φ after the last. Only its two low bits are read. -/
def cin (j : ℕ) : ℕ := if j = 0 then 0 else if j = n then A.φ else A.cy j
/-- The polynomial Π_j. -/
noncomputable def chunk (j : ℕ) : Polynomial K :=
  (∏ i ∈ range k, fac (A.o1.testBit (k * j + i)) i * fac (A.o2.testBit (k * j + i)) i * fac (A.f.testBit (k * j + i)) i
    * fac (!A.v1.testBit (k * j + i)) i) * fac ((cin n A j).testBit 0) 0 * fac ((cin n A j).testBit 1) 1
/-- The second input's value in K, as the adder defines it, for the embedding θ of the bits. -/
noncomputable def val2 (θ : ℕ → K) : K := ∑ j ∈ range n, ∑ i ∈ range k, θ (k * j + i) * (chunk k n A j).coeff (2 ^ i)
/-- The defects, combined with the coefficients β. -/
noncomputable def defects (β : ℕ × ℕ → K) : K := ∑ p ∈ range n ×ˢ range 2,
  β p * ((chunk k n A p.1).coeff (2 ^ (k + p.2)) + bk ((cin n A (p.1 + 1)).testBit p.2))
/-- The embedding of values of N bits in K. -/
def emb (θ : ℕ → K) (N v : ℕ) : K := ∑ i ∈ range N, θ i * bk (v.testBit i)
/-- Independence over F_2: no nonempty subset sums to zero. -/
def Indep {ι : Type*} (s : Finset ι) (β : ι → K) : Prop := ∀ u ⊆ s, ∑ i ∈ u, β i = 0 → u = ∅

theorem fac_eq (b a) : (fac b a : Polynomial K) = (1 + Polynomial.X) ^ (2 ^ a * b.toNat) := by
  cases b <;> simp [fac, bk, add_pow_char_pow]
/-- Lucas: bit j of S < 16 is the coefficient of ξ^(2^j) in (1+ξ)^S. -/
theorem lucas (S : ℕ) (h : S < 16) (j : ℕ) (hj : j < 4) :
    ((1 + Polynomial.X : Polynomial K) ^ S).coeff (2 ^ j) = bk (S.testBit j) := by
  rw [Polynomial.coeff_one_add_X_pow, CharP.cast_eq_mod K 2]
  have : ∀ n < 16, ∀ j < 4, Nat.choose n (2 ^ j) % 2 = (n.testBit j).toNat := by decide
  rw [this S h j hj]; cases S.testBit j <;> simp [bk]
omit [CharP K 2] in
theorem indep_bits {ι : Type*} {s : Finset ι} {β : ι → K} (h : Indep s β) (b : ι → Bool)
    (z : ∑ i ∈ s, β i * bk (b i) = 0) : ∀ i ∈ s, b i = false := by
  have := h (s.filter (b · = true)) (filter_subset _ _) (by simpa [sum_filter, bk] using z)
  simpa [filter_eq_empty_iff] using this
theorem bk_add (a b) : (bk a + bk b : K) = bk (a ^^ b) := by
  cases a <;> cases b <;> simp [bk, CharTwo.add_self_eq_zero]

/-- The complement of v1, the sum of the four summands below chunk j, and their digits in chunk j. -/
def nv : ℕ := 2 ^ (k * n) - (A.v1 + 1)
def low (j : ℕ) : ℕ := A.o1 % 2 ^ (k * j) + A.o2 % 2 ^ (k * j) + A.f % 2 ^ (k * j) + nv k n A % 2 ^ (k * j)
def dig (j : ℕ) : ℕ :=
  A.o1 / 2 ^ (k * j) % 2 ^ k + A.o2 / 2 ^ (k * j) % 2 ^ k + A.f / 2 ^ (k * j) % 2 ^ k + nv k n A / 2 ^ (k * j) % 2 ^ k
theorem low_succ (j) : low k n A (j + 1) / 2 ^ (k * j) = dig k n A j + low k n A j / 2 ^ (k * j) := by
  have : low k n A (j + 1) = low k n A j + 2 ^ (k * j) * dig k n A j := by
    simp only [low, dig, mul_add, mul_one, pow_add, Nat.mod_mul]; ring
  rw [this, Nat.add_mul_div_left _ _ (by positivity), add_comm]
theorem low_le (j) : low k n A j / 2 ^ (k * j) < 4 := by
  have p : 0 < 2 ^ (k * j) := by positivity
  have := Nat.mod_lt A.o1 p; have := Nat.mod_lt A.o2 p; have := Nat.mod_lt A.f p; have := Nat.mod_lt (nv k n A) p
  rw [Nat.div_lt_iff_lt_mul p, low]; omega
theorem digit (hk : k = 1 ∨ k = 2) (a j : ℕ) :
    ∑ i ∈ range k, 2 ^ i * (a.testBit (k * j + i)).toNat = a / 2 ^ (k * j) % 2 ^ k := by
  rcases hk with rfl | rfl <;> simp only [sum_range_succ, sum_range_zero, Nat.toNat_testBit, pow_add,
    ← Nat.div_div_eq_div_mul] <;> omega
theorem chunk_eq (hk : k = 1 ∨ k = 2) (hv : A.v1 < 2 ^ (k * n)) {j} (hj : j < n) :
    (chunk k n A j : Polynomial K) = (1 + Polynomial.X) ^ (dig k n A j + cin n A j % 4) := by
  have c : ∀ i ∈ range k, (!A.v1.testBit (k * j + i)) = (nv k n A).testBit (k * j + i) := fun i hi => by
    have : k * j + i < k * n := by have := mem_range.mp hi; nlinarith
    simp [nv, Nat.testBit_two_pow_sub_succ hv, this]
  rw [chunk, prod_congr rfl fun i hi => by rw [c i hi]]
  simp only [fac_eq, ← pow_add, prod_pow_eq_pow_sum, sum_add_distrib, digit k hk, dig]
  congr 1; simp only [Nat.toNat_testBit]; omega
theorem chunk_coeff (hk : k = 1 ∨ k = 2) (hv : A.v1 < 2 ^ (k * n)) {j s} (hj : j < n) (hs : s < 4) :
    (chunk k n A j : Polynomial K).coeff (2 ^ s) = bk ((dig k n A j + cin n A j % 4).testBit s) := by
  rw [chunk_eq k n A hk hv hj, lucas _ _ _ hs]
  rcases hk with rfl | rfl <;> simp only [dig] <;> omega
/-- The defects vanish exactly if every carry is the true one. -/
theorem defects_iff (hk : k = 1 ∨ k = 2) (hv : A.v1 < 2 ^ (k * n)) {β : ℕ × ℕ → K} (hβ : Indep (range n ×ˢ range 2) β) :
    defects k n A β = 0 ↔ ∀ j ≤ n, cin n A j % 4 = low k n A j / 2 ^ (k * j) := by
  have e : defects k n A β = ∑ p ∈ range n ×ˢ range 2, β p *
      bk (((dig k n A p.1 + cin n A p.1 % 4) / 2 ^ k).testBit p.2 ^^ (cin n A (p.1 + 1)).testBit p.2) :=
    sum_congr rfl fun p hp => by
      simp only [mem_product, mem_range] at hp
      rw [chunk_coeff k n A hk hv hp.1 (by omega), bk_add, Nat.testBit_div_two_pow, add_comm p.2]
  have s : ∀ j, low k n A (j + 1) / 2 ^ (k * (j + 1)) = (dig k n A j + low k n A j / 2 ^ (k * j)) / 2 ^ k := fun j => by
    rw [← low_succ, Nat.div_div_eq_div_mul, mul_add, pow_add, mul_one]
  rw [e]
  constructor
  · intro z j
    have z := indep_bits hβ _ z
    induction j with
    | zero => simp [cin, low, Nat.mod_one]
    | succ j ih =>
      intro hj
      have a := z (j, 0) (by simp; omega)
      have b := z (j, 1) (by simp; omega)
      have l := low_le k n A (j + 1)
      rw [ih (by omega), ← s] at a b
      simp only [Bool.xor, bne_eq_false_iff_eq, Nat.testBit_eq_decide_div_mod_eq, decide_eq_decide] at a b
      generalize low k n A (j + 1) / 2 ^ (k * (j + 1)) = y at a b l ⊢
      omega
  · refine fun h => sum_eq_zero fun p hp => ?_
    simp only [mem_product, mem_range] at hp
    rw [h p.1 hp.1.le, ← s, ← h _ hp.1, show 4 = 2 ^ 2 by rfl, Nat.testBit_mod_two_pow]
    simp [hp.2, bk]
omit [CharP K 2] in
theorem sum_chunks (g : ℕ → K) : ∑ j ∈ range n, ∑ i ∈ range k, g (k * j + i) = ∑ i ∈ range (k * n), g i := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, mul_add, mul_one, sum_range_add]
/-- With the true carries, the adder's output is the sum of the four summands modulo 2^(kn). -/
theorem val2_eq (hk : k = 1 ∨ k = 2) (hv : A.v1 < 2 ^ (k * n)) (θ : ℕ → K)
    (h : ∀ j ≤ n, cin n A j % 4 = low k n A j / 2 ^ (k * j)) :
    val2 k n A θ = emb θ (k * n) (low k n A n % 2 ^ (k * n)) := by
  rw [val2, emb, ← sum_chunks]
  refine sum_congr rfl fun j hj => sum_congr rfl fun i hi => ?_
  rw [mem_range] at hj hi
  have a : k * (j + 1) ≤ k * n := Nat.mul_le_mul_left _ hj
  have b : k * j + i < k * (j + 1) := by rw [mul_add]; omega
  have m : low k n A n % 2 ^ (k * (j + 1)) = low k n A (j + 1) % 2 ^ (k * (j + 1)) := by
    have d := Nat.pow_dvd_pow 2 a
    have e : ∀ x, x % 2 ^ (k * n) ≡ x % 2 ^ (k * (j + 1)) [MOD 2 ^ (k * (j + 1))] := fun x => by
      simp [Nat.ModEq, Nat.mod_mod_of_dvd _ d]
    exact (((e _).add (e _)).add (e _)).add (e _)
  have m := congrArg (·.testBit (k * j + i)) m
  simp only [Nat.testBit_mod_two_pow, b, decide_true, Bool.true_and] at m
  rw [chunk_coeff k n A hk hv hj (by omega), h j hj.le, ← low_succ, Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow,
    m, add_comm i]
  simp [b.trans_le a]
/-- The public f and φ encode net, and the values have kn bits. -/
structure Fits (net : ℤ) : Prop where
  (hk : k = 1 ∨ k = 2) (hn : 0 < n) (o1 : A.o1 < 2 ^ (k * n)) (o2 : A.o2 < 2 ^ (k * n)) (v1 : A.v1 < 2 ^ (k * n))
  (f : A.f < 2 ^ (k * n)) (φ : A.φ = 1 ∨ A.φ = 2) (net : net + 1 = A.f - 2 ^ (k * n) * (A.φ - 1 : ℤ))
variable {k n A} {net : ℤ}
theorem Fits.low (h : Fits k n A net) : low k n A n + A.v1 + 1 = A.o1 + A.o2 + A.f + 2 ^ (k * n) := by
  have := h.v1
  have l : nv k n A < 2 ^ (k * n) := by unfold nv; omega
  rw [RingRelationChecks.low, Nat.mod_eq_of_lt h.o1, Nat.mod_eq_of_lt h.o2, Nat.mod_eq_of_lt h.f, Nat.mod_eq_of_lt l, nv]
  omega
theorem Fits.last (h : Fits k n A net) : cin n A n % 4 = A.φ := by
  rcases h.φ with e | e <;> simp [cin, h.hn.ne', e]
/-- If the defects vanish, the adder's output is a value v2 that balances over the integers. -/
theorem adder (h : Fits k n A net) (θ : ℕ → K) {β : ℕ × ℕ → K} (hβ : Indep (range n ×ˢ range 2) β)
    (z : defects k n A β = 0) :
    ∃ v2 < 2 ^ (k * n), val2 k n A θ = emb θ (k * n) v2 ∧ (A.o1 + A.o2 + net : ℤ) = A.v1 + v2 := by
  have c := (defects_iff k n A h.hk h.v1 hβ).mp z
  refine ⟨_, Nat.mod_lt _ (by positivity), val2_eq k n A h.hk h.v1 θ c, ?_⟩
  have d := Nat.div_add_mod (low k n A n) (2 ^ (k * n))
  rw [← c n le_rfl, h.last] at d
  have l := h.low
  have := h.net
  generalize low k n A n % 2 ^ (k * n) = y at d ⊢
  zify at d l
  linear_combination this - d - l
/-- Balanced values have carries for which the defects vanish and the adder's output is v2. -/
theorem adder_complete (h : Fits k n A net) (θ : ℕ → K) {β : ℕ × ℕ → K} (hβ : Indep (range n ×ˢ range 2) β)
    {v2 : ℕ} (hv : v2 < 2 ^ (k * n)) (b : (A.o1 + A.o2 + net : ℤ) = A.v1 + v2)
    (cy : ∀ j, A.cy j = low k n A j / 2 ^ (k * j)) :
    defects (K := K) k n A β = 0 ∧ val2 k n A θ = emb θ (k * n) v2 := by
  have e : low k n A n = v2 + 2 ^ (k * n) * A.φ := by
    have l := h.low
    have := h.net
    zify at l ⊢
    linear_combination l + b - this
  have c : ∀ j ≤ n, cin n A j % 4 = low k n A j / 2 ^ (k * j) := fun j _ => by
    by_cases x : j = n
    · rw [x, h.last, e, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hv, zero_add]
    · by_cases y : j = 0
      · simp [y, cin, low, Nat.mod_one]
      · simp [cin, x, y, cy, Nat.mod_eq_of_lt (low_le k n A j)]
  exact ⟨(defects_iff k n A h.hk h.v1 hβ).mpr c, by
    rw [val2_eq k n A h.hk h.v1 θ c, e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv]⟩

/-! ## Lemma 2 for a transaction -/

/-- The constraints of two inputs with values v in K, and one element κ for the adder's defects. -/
noncomputable def cons (w : Fin 2 → Inp K I J M) (v : Fin 2 → K) (κ : K) : Option (Fin 2 × Fin 3) → P K L M
  | none => C κ
  | some p => chk t (w p.1) (v p.1) p.2
theorem coin_part_count [Fintype K] [Fintype L] [DecidableEq (Option (Fin 2 × Fin 3) ⊕ Option M ⊕ L)]
    (w : Fin 2 → Inp K I J M) (v : Fin 2 → K) (κ : K) :
    frac (fun x => comb (cons t w v κ) x = 0) ≤ (max dt db + 2 : ℕ) / Fintype.card K ∨
      (∀ s, Ok t (w s) (v s)) ∧ κ = 0 :=
  (combine _ _ (by rintro (_ | p); exacts [by simp [cons], chk_deg _ _ _ _])).imp_right fun h =>
    ⟨fun s => chk_ok t _ _ fun c => h (some (s, c)), by simpa [cons] using h none 0⟩

variable (k n A net)
/-- All the constraints of a transaction. -/
noncomputable def tx (w : Fin 2 → Inp K I J M) (θ : ℕ → K) (β : ℕ × ℕ → K) :=
  cons t w ![emb θ (k * n) A.v1, val2 k n A θ] (defects k n A β)
/-- The values balance over the integers, and each input is real or a dummy of value zero. -/
def IsTrue (w : Fin 2 → Inp K I J M) (θ : ℕ → K) : Prop := ∃ v2 : ℕ, v2 < 2 ^ (k * n) ∧ (A.o1 + A.o2 + net : ℤ) = A.v1 + v2 ∧
  ∀ s, (∃ E, On t (w s) E (emb θ (k * n) (![A.v1, v2] s))) ∨ br t (w s) 1 = 0 ∧ ![A.v1, v2] s = 0
variable {k n A net}
/-- Lemma 2(b) for a transaction. -/
theorem tx_sound [Fintype K] [Fintype L] [DecidableEq (Option (Fin 2 × Fin 3) ⊕ Option M ⊕ L)] (h : Fits k n A net)
    (w : Fin 2 → Inp K I J M) {θ β} (hθ : Indep (range (k * n)) θ) (hβ : Indep (range n ×ˢ range 2) β)
    (no : ¬ IsTrue t k n A net w θ) :
    frac (fun x => comb (tx t k n A w θ β) x = 0) ≤ (max dt db + 2 : ℕ) / Fintype.card K := by
  refine (coin_part_count t w _ _).resolve_right fun ⟨a, z⟩ => no ?_
  obtain ⟨v2, l, e, b⟩ := adder h θ hβ z
  have q : ∀ v < 2 ^ (k * n), emb θ (k * n) v = 0 → v = 0 := fun v l z => Nat.zero_of_testBit_eq_false fun i => by
    by_cases x : i < k * n
    · exact indep_bits hθ _ z i (mem_range.mpr x)
    · exact Nat.testBit_lt_two_pow (l.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
  refine ⟨v2, l, b, fun s => ?_⟩
  have := a s
  rw [e] at this
  fin_cases s
  exacts [this.imp_right (.imp_right (q _ h.v1)), this.imp_right (.imp_right (q _ l))]
omit [Fintype I] [Fintype J] [Fintype M] [CharP K 2] in
/-- The hypothesis of tx_sound can hold: value out of nothing is not true. -/
theorem not_true_of_empty (w : Fin 2 → Inp K I J M) (θ) (e : t.rows = ∅) (h : (A.o1 + A.o2 + net : ℤ) ≠ 0) :
    ¬ IsTrue t k n A net w θ := fun ⟨v2, _, b, c⟩ => by
  have x := c 0
  have y := c 1
  simp [On, e] at x y
  omega
/-- The selectors name a row that lies on the input's line, or are zero for a dummy. -/
def Honest (v : K) : Prop :=
  (∃ E, On t w E v ∧ t.top E = w.S ∧ t.bot E = w.S') ∨ (w.S = ∅ ∧ w.S' = ∅ ∧ v = 0)
theorem chk_honest (hd : 0 < dt) (v) (h : Honest t w v) (c) : chk t w v c = 0 := by
  rcases h with ⟨E, ⟨hE, x, y⟩, a, b⟩ | ⟨a, b, z⟩
  · have : mem t w v = 0 := by
      simp [mem_row t w (br_row t w hE a b), x, y, CharTwo.add_self_eq_zero, rsum]
    fin_cases c <;> simp [chk, three, this, ← a, ← b, es_zero, t.ht, t.hb]
  · have i : ∀ φ, br t w φ = 0 := fun φ => sum_eq_zero fun E _ => by
      have : t.top E ≠ ∅ := fun e => by have := t.ht E; simp [e] at this; omega
      simp [prod_bit, a, this]
    fin_cases c
    exacts [by simp [chk, three, mem, i, z], es_zero _ _ _ (by simp [a]), es_zero _ _ _ (by simp [b])]
/-- Lemma 2(a) for a transaction. -/
theorem tx_complete (hd : 0 < dt) (h : Fits k n A net) (w : Fin 2 → Inp K I J M) (θ) {β}
    (hβ : Indep (range n ×ˢ range 2) β) {v2 : ℕ} (hv : v2 < 2 ^ (k * n)) (b : (A.o1 + A.o2 + net : ℤ) = A.v1 + v2)
    (cy : ∀ j, A.cy j = low k n A j / 2 ^ (k * j)) (hw : ∀ s, Honest t (w s) (emb θ (k * n) (![A.v1, v2] s))) (x) :
    comb (tx t k n A w θ β) x = 0 := by
  obtain ⟨z, e⟩ := adder_complete h θ hβ hv b cy
  refine sum_eq_zero fun c _ => ?_
  rcases c with _ | ⟨s, c⟩
  · simp [tx, cons, z]
  · have : chk t (w s) (![emb θ (k * n) A.v1, emb θ (k * n) v2] s) c = 0 :=
      chk_honest t _ hd _ (by have := hw s; fin_cases s <;> exact this) c
    simp [tx, cons, e, this]

/-! ## The parameters of P1 -/

theorem indep_exists {ι : Type*} (s : Finset ι) (h : s.card ≤ 128) : ∃ β : ι → GaloisField 2 128, Indep s β := by
  classical
  let b := Module.finBasisOfFinrankEq (ZMod 2) (GaloisField 2 128) (GaloisField.finrank 2 (by norm_num))
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := s) (β := Fin 128) (by simpa using h)
  refine ⟨fun i => if x : i ∈ s then b (e ⟨i, x⟩) else 0, fun u hu z => eq_empty_of_forall_notMem fun i hi => ?_⟩
  have := congrArg (fun y => b.repr y (e ⟨i, hu hi⟩)) z
  simp only [map_sum, Finsupp.finset_sum_apply, map_zero, Finsupp.zero_apply] at this
  rw [sum_eq_single_of_mem i hi fun j hj ne => by simp [hu hj, Finsupp.single_apply, ne]] at this
  simp [hu hi] at this
/-- Any values and any net in the allowed range have an encoding f, φ and true carries. -/
theorem fits_exists {k n o1 o2 v1 : ℕ} {net : ℤ} (hk : k = 1 ∨ k = 2) (hn : 0 < n) (a : o1 < 2 ^ (k * n))
    (b : o2 < 2 ^ (k * n)) (c : v1 < 2 ^ (k * n)) (l : -2 ^ (k * n) ≤ net + 1) (u : net + 1 < 2 ^ (k * n)) :
    ∃ A : Add, A.o1 = o1 ∧ A.o2 = o2 ∧ A.v1 = v1 ∧ Fits k n A net ∧ ∀ j, A.cy j = low k n A j / 2 ^ (k * j) := by
  have : ∃ f φ : ℕ, f < 2 ^ (k * n) ∧ (φ = 1 ∨ φ = 2) ∧ net + 1 = f - 2 ^ (k * n) * (φ - 1 : ℤ) := by
    have e : ((2 ^ (k * n) : ℕ) : ℤ) = 2 ^ (k * n) := by simp
    by_cases s : 0 ≤ net + 1
    · exact ⟨(net + 1).toNat, 1, by omega, .inl rfl, by simp; omega⟩
    · exact ⟨(net + 1 + 2 ^ (k * n)).toNat, 2, by omega, .inr rfl, by norm_num; omega⟩
  obtain ⟨f, φ, x, y, z⟩ := this
  exact ⟨⟨o1, o2, v1, f, φ, fun j => low k n ⟨o1, o2, v1, f, φ, 0⟩ j / 2 ^ (k * j)⟩, rfl, rfl, rfl,
    ⟨hk, hn, a, b, c, x, y, z⟩, fun _ => rfl⟩
/-- The field with 2^128 elements has independent coefficients for values of 52 bits and for their defects, and the
shape with 3 of 75 and 2 of 46 entries holds any 2^26 rows. -/
theorem instance_P1 {k n : ℕ} (h : k * n = 52) :
    Nat.card (GaloisField 2 128) = 2 ^ 128 ∧
    (∃ θ : ℕ → GaloisField 2 128, Indep (range (k * n)) θ) ∧
    (∃ β : ℕ × ℕ → GaloisField 2 128, Indep (range n ×ˢ range 2) β) ∧
    ∀ (Z χ : Fin (2 ^ 26) → Option Unit → GaloisField 2 128) (c : Fin (2 ^ 26) → GaloisField 2 128),
      ∃ t : Tab (GaloisField 2 128) (Fin 75) (Fin 46) (Fin 75) Unit (Fin (2 ^ 26)) 3 2,
        t.rows = univ ∧ t.Z = Z ∧ t.χ = χ ∧ t.c = c := by
  refine ⟨GaloisField.card 2 128 (by norm_num), indep_exists _ (by simp [h]), indep_exists _ ?_, fun Z χ c => ?_⟩
  · have : n ≤ 52 := Nat.le_of_dvd (by norm_num) (Dvd.intro_left _ h)
    simp; omega
  · obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (2 ^ 26))
      (β := powersetCard 3 (univ : Finset (Fin 75)) × powersetCard 2 (univ : Finset (Fin 46))) (by
        simp only [Fintype.card_prod, Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin,
          Nat.choose_eq_descFactorial_div_factorial]
        decide)
    exact ⟨⟨univ, fun r => (e r).1, fun r => (e r).2, fun r => (mem_powersetCard.mp (e r).1.2).2,
      fun r => (mem_powersetCard.mp (e r).2.2).2, fun r r' a b => e.injective (Prod.ext (Subtype.ext a) (Subtype.ext b)),
      Z, χ, c, .refl _, Fin.castLEEmb (by norm_num)⟩, rfl, rfl, rfl, rfl⟩
end RingRelationChecks
#print axioms RingRelationChecks.ring_sound
#print axioms RingRelationChecks.ring_complete
#print axioms RingRelationChecks.tx_sound
#print axioms RingRelationChecks.tx_complete
#print axioms RingRelationChecks.fits_exists
#print axioms RingRelationChecks.instance_P1
