import Mathlib
import RingModQ
import ClosePairBound
/-! The proof system of Section B: rows, statements, the verifier, openings; Lemmas B7 and B9. -/
open Finset Module MeasureTheory

namespace FieldChallenge
open OneWordPerRow SlopeRowCount RingModQ OpeningExtraction
variable {d : ℕ} [NeZero d] {K : Type*} [CommRing K] [Algebra ℝ K] {P : Neg d K} {F : Type*} [Field F]

/-- ⌊x + 1/2⌋ on each coefficient -/
noncomputable def rnd (P : Neg d K) (x : K) : P.R := (bZ P).equivFun.symm fun i => ⌊P.b.repr x i + 1 / 2⌋
/-- h div m and h mod m on each coefficient -/
noncomputable def dv (m : ℕ+) (h : P.R) : P.R := (bZ P).equivFun.symm fun i => (bZ P).repr h i / (m : ℕ)
noncomputable def md (m : ℕ+) (h : P.R) : P.R := (bZ P).equivFun.symm fun i => (bZ P).repr h i % (m : ℕ)

theorem md_add_dv (m : ℕ+) (h : P.R) : md m h + (m : ℕ) * dv m h = h := by
  apply (bZ P).equivFun.injective
  funext i
  rw [← nsmul_eq_mul, map_add, map_nsmul]
  simp only [md, dv, LinearEquiv.apply_symm_apply, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
  exact Int.emod_add_mul_ediv _ _

/-- the share of a finite type that a set takes -/
noncomputable def dens {α : Type*} (s : Set α) : ℝ := s.ncard / Nat.card α

/-- the type of a row: word row (G = g) or plain row (G = 1), list row (maximum norm) or not, the precisions D
and m, and the norm bound -/
structure RowType where
  word : Bool
  list : Bool
  D : ℕ+
  m : ℕ+
  β : ℝ

structure Params (P : Neg d K) (F : Type*) [Field F] where
  q : ℕ
  lift : Rq P q → P.R
  g : P.R
  φ : P.R →+* F
  n : ℕ
  M : ℕ
  key : RowType
  sz : ℝ
  τ : ℝ
  B : ℝ
  nstar : ℕ
  τ' : ℝ
  B' : ℝ

/-- the conditions of Sections A and B on the parameters; s_f is the bound of the key's type -/
structure Params.Valid (pp : Params P F) : Prop where
  pow2 : ∃ k, d = 2 ^ (k + 1)
  prime : pp.q.Prime
  mod8 : pp.q % 8 = 5
  lift : ∀ a, Ideal.Quotient.mk _ (pp.lift a) = a
  quot : IsQuot P pp.g pp.φ
  q_ne : (pp.q : F) ≠ 0
  plain : pp.key.word = false
  n_pos : 0 < pp.n
  triple : (pp.nstar = 17 ∧ pp.τ' = 2 * pp.τ ∧ pp.B' = Rk 17 * pp.B) ∨
    (pp.nstar = 165 ∧ pp.τ' = Rk 4 * pp.τ ∧ pp.B' = Rk 9 * pp.B)
  sz_pos : 0 < pp.sz
  sf_pos : 0 < pp.key.β
  B'_pos : 0 < pp.B'
  sf_lt : √2 * pp.B' * pp.key.β < 1
  τ'_ge : 1 ≤ pp.τ'
  τ'_lt : pp.τ' < √pp.q
  Bz_lt : 2 * pp.τ' * (pp.B' * pp.sz) < pp.q

abbrev Params.Vec (pp : Params P F) := Fin pp.n → Rq P pp.q

/-- a row: its type, its vector and the posted value -/
structure Row (pp : Params P F) where
  ty : RowType
  a : pp.Vec
  u : P.R

variable {pp : Params P F}
def Params.G (pp : Params P F) (t : RowType) : P.R := if t.word then pp.g else 1
/-- G⟨a, z⟩/q -/
noncomputable def Row.lin (r : Row pp) (z : Fin pp.n → P.R) : K :=
  (pp.q : ℝ)⁻¹ • ((pp.G r.ty * ∑ k, pp.lift (r.a k) * z k : P.R) : K)
/-- u/D -/
noncomputable def Row.frac (r : Row pp) : K := ((r.ty.D : ℕ) : ℝ)⁻¹ • (r.u : K)
/-- f has norm at most t, in the maximum norm on a list row -/
def Row.Bd (r : Row pp) (t : ℝ) (f : K) : Prop :=
  if r.ty.list then ∀ i, |P.b.repr f i| ≤ t else P.nrm f ≤ t
/-- ‖(z, f)‖_* -/
noncomputable def Params.star (pp : Params P F) (z : Fin pp.n → P.R) (f : Fin pp.M → K) : ℝ :=
  √(∑ k, P.nrm (z k) ^ 2 / pp.sz ^ 2 + ∑ j, P.nrm (f j) ^ 2 / pp.key.β ^ 2)

/-- a set of rows that includes the key t₁, whose vectors form the matrix A -/
structure Rows (pp : Params P F) (ρ : Type*) where
  A : Fin pp.M → pp.Vec
  t1 : Fin pp.M → P.R
  row : ρ → Row pp

variable {ρ ρ' Y : Type*} [AddCommGroup Y] [Module F Y]
def Rows.all (S : Rows pp ρ) : Fin pp.M ⊕ ρ → Row pp := Sum.elim (fun j => ⟨pp.key, S.A j, S.t1 j⟩) S.row

/-- a statement: rows and an affine system L μ = U on the words -/
structure Stmt (pp : Params P F) (ρ Y : Type*) [AddCommGroup Y] [Module F Y] extends Rows pp ρ where
  L : (ρ → F) →ₗ[F] Y
  U : Y

/-- a proof: z₀, z₁ and one hint per row -/
structure Proof (pp : Params P F) (ρ : Type*) where
  z0 : P.R
  z1 : Fin pp.n → P.R
  hint : Fin pp.M ⊕ ρ → P.R

namespace Proof
variable (π : Proof pp ρ) (S : Rows pp ρ)
noncomputable def hbar (r : Fin pp.M ⊕ ρ) : K := (S.all r).lin π.z1 - π.z0 * (S.all r).frac
noncomputable def h (r : Fin pp.M ⊕ ρ) : P.R := rnd P ((((S.all r).ty.m : ℕ) : ℝ) • π.hbar S r) + π.hint r
noncomputable def f (r : Fin pp.M ⊕ ρ) : K := (((S.all r).ty.m : ℕ) : ℝ)⁻¹ • (π.h S r : K) - π.hbar S r
noncomputable def W (r : Fin pp.M ⊕ ρ) : P.R := md (S.all r).ty.m (π.h S r)
noncomputable def ζ (r : ρ) : F := - pp.φ (dv (S.row r).ty.m (π.h S (.inr r)))
/-- the norm checks, step 3 of Verify -/
def Norms : Prop := P.nrm π.z0 ≤ pp.τ ∧ pp.star π.z1 (fun j => π.f S (.inl j)) ≤ pp.B ∧
  ∀ r, (S.row r).Bd (S.row r).ty.β (π.f S (.inr r))
/-- the last part L ζ - c U of the hash input -/
noncomputable def Θ (S : Stmt pp ρ Y) : Y := S.L (π.ζ S.toRows) - pp.φ π.z0 • S.U
/-- π answers the challenge c at the hash input (S, W, Θ) -/
def Answers (S : Stmt pp ρ Y) (W : Fin pp.M ⊕ ρ → P.R) (Θ : Y) (c : F) : Prop :=
  π.Norms S.toRows ∧ pp.φ π.z0 = c ∧ π.W S.toRows = W ∧ π.Θ S = Θ
end Proof

structure Opening (S : Rows pp ρ) where
  c : P.R
  z : Fin pp.n → P.R
  f : Fin pp.M ⊕ ρ → K
  I : Fin pp.M ⊕ ρ → P.R
  eq : ∀ r, c * (S.all r).frac = (S.all r).lin z + f r - I r
  unit : pp.φ c ≠ 0
  hc : P.nrm c ≤ pp.τ'
  hz : pp.star z (fun j => f (.inl j)) ≤ pp.B'
  hf : ∀ r, (S.row r).Bd (2 * (S.row r).ty.β) (f (.inr r))

variable {S : Rows pp ρ} {S' : Rows pp ρ'}
noncomputable def Opening.word (o : Opening S) (r : ρ) : F := - pp.φ (o.I (.inr r)) / pp.φ o.c
def Opening.OneSlope (o : Opening S) (o' : Opening S') : Prop := o'.c • o.z = o.c • o'.z

section geometry
noncomputable def emb (pp : Params P F) (z : Fin pp.n → P.R) (f : Fin pp.M → K) :
    EuclideanSpace ℝ ((Fin pp.n ⊕ Fin pp.M) × Fin d) :=
  WithLp.toLp 2 fun p => p.1.elim (fun k => P.b.repr (z k) p.2 / pp.sz) fun j => P.b.repr (f j) p.2 / pp.key.β
omit [NeZero d] in
theorem norm_emb (z f) : ‖emb pp z f‖ = pp.star z f := by
  rw [EuclideanSpace.norm_eq, Fintype.sum_prod_type, Fintype.sum_sum_type, Params.star]
  congr 2 <;> refine sum_congr rfl fun j _ => ?_ <;>
    rw [Neg.nrm, Real.sq_sqrt (by positivity), sum_div] <;>
    exact sum_congr rfl fun k _ => by rw [Real.norm_eq_abs, sq_abs, ← div_pow]; rfl
omit [NeZero d] in
theorem emb_sub (z f z' f') : emb pp z f - emb pp z' f' = emb pp (z - z') (f - f') := by
  ext ⟨_ | _, i⟩ <;> simp [emb, sub_div]
omit [NeZero d] in
theorem nrm_sub_le (x y : K) : P.nrm (x - y) ≤ P.nrm x + P.nrm y := by
  simp only [← co_norm, map_sub]; exact norm_sub_le _ _
omit [NeZero d] in
theorem Row.Bd.sub {r : Row pp} {t : ℝ} {f f' : K} (h : r.Bd t f) (h' : r.Bd t f') : r.Bd (2 * t) (f - f') := by
  unfold Row.Bd at *
  split_ifs at *
  · intro i
    have := abs_sub (P.b.repr f i) (P.b.repr f' i)
    have := h i; have := h' i
    rw [map_sub, Finsupp.sub_apply]; linarith
  · have := nrm_sub_le (P := P) f f'; linarith
omit [NeZero d] in
theorem Row.lin_sub (r : Row pp) (z z') : r.lin (z - z') = r.lin z - r.lin z' := by
  simp [Row.lin, mul_sub, sum_sub_distrib, smul_sub]
omit [NeZero d] in
theorem Row.lin_smul (r : Row pp) (c : P.R) (z) : r.lin (c • z) = c * r.lin z := by
  simp only [Row.lin, mul_smul_comm, Pi.smul_apply, smul_eq_mul]
  rw [← MulMemClass.coe_mul, mul_left_comm c, mul_sum (a := c)]
  simp only [mul_left_comm c]
omit [NeZero d] in
theorem Row.lin_eq (r : Row pp) (z) : r.lin z =
    ∑ k, ((pp.q : ℝ)⁻¹ • ((pp.G r.ty * pp.lift (r.a k) : P.R) : K)) * (z k : K) := by
  simp [Row.lin, mul_sum, smul_sum, mul_assoc]
end geometry

/-- Lemma B7. Among answers to n* distinct challenges at one input, the difference of some two is an opening of
all rows; its words are (ζ - ζ')/(c - c') and satisfy L μ = U. -/
theorem extraction (hv : pp.Valid) (S : Stmt pp ρ Y) (W : Fin pp.M ⊕ ρ → P.R) (Θ : Y) (C : Finset F)
    (π : F → Proof pp ρ) (h : ∀ c ∈ C, (π c).Answers S W Θ c) (hn : pp.nstar ≤ #C) :
    ∃ c ∈ C, ∃ c' ∈ C, c ≠ c' ∧ ∃ o : Opening S.toRows, o.c = (π c).z0 - (π c').z0 ∧ o.z = (π c).z1 - (π c').z1 ∧
      (∀ r, o.word r = ((π c).ζ S.toRows r - (π c').ζ S.toRows r) / (c - c')) ∧ S.L o.word = S.U := by
  let x := fun c => co P ((π c).z0 : K)
  let y := fun c => emb pp (π c).z1 fun j => (π c).f S.toRows (.inl j)
  have hx : ∀ c ∈ C, ‖x c‖ ≤ pp.τ := fun c hc => by rw [co_norm]; exact (h c hc).1.1
  have hy : ∀ c ∈ C, ‖y c‖ ≤ pp.B := fun c hc => by rw [norm_emb]; exact (h c hc).1.2.1
  obtain ⟨i, hi, j, hj, hij, h0, h1⟩ : ∃ i ∈ C, ∃ j ∈ C, i ≠ j ∧ ‖x i - x j‖ ≤ pp.τ' ∧ ‖y i - y j‖ ≤ pp.B' := by
    rcases hv.triple with ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> rw [a] at hn <;> rw [b, c]
    · obtain ⟨T, h1, h2⟩ := exists_subset_card_eq hn
      obtain ⟨i, hi, j, hj, hij, e⟩ := close_pair T y pp.B 17 (by norm_num) h2 fun i hi => hy i (h1 hi)
      refine ⟨i, h1 hi, j, h1 hj, hij, ?_, e⟩
      have := norm_sub_le (x i) (x j); have := hx i (h1 hi); have := hx j (h1 hj); linarith
    · exact close_both 3 8 (by norm_num) (by norm_num) C x y _ _ (by simpa [Nat.choose] using hn) hx hy
  obtain ⟨⟨-, -, a4⟩, a1, a5, a6⟩ := h i hi
  obtain ⟨⟨-, -, b4⟩, b1, b5, b6⟩ := h j hj
  have hc : pp.φ ((π i).z0 - (π j).z0) = i - j := by rw [map_sub, a1, b1]
  have hne : i - j ≠ 0 := sub_ne_zero.mpr hij
  let o : Opening S.toRows :=
    { c := (π i).z0 - (π j).z0
      z := (π i).z1 - (π j).z1
      f := (π i).f S.toRows - (π j).f S.toRows
      I := fun r => dv (S.all r).ty.m ((π i).h S.toRows r) - dv (S.all r).ty.m ((π j).h S.toRows r)
      eq := fun r => by
        have e1 := congrArg Subtype.val (md_add_dv (S.all r).ty.m ((π i).h S.toRows r))
        have e2 := congrArg Subtype.val (md_add_dv (S.all r).ty.m ((π j).h S.toRows r))
        have e3 : md _ _ = md _ _ := congrFun (a5.trans b5.symm) r
        rw [e3] at e1
        have m0 : (((S.all r).ty.m : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (S.all r).ty.m.ne_zero
        have e4 : algebraMap ℝ K (((S.all r).ty.m : ℕ) : ℝ)⁻¹ * ((S.all r).ty.m : ℕ) = 1 := by
          rw [← map_natCast (algebraMap ℝ K), ← map_mul, inv_mul_cancel₀ m0, map_one]
        simp only [Proof.f, Proof.hbar, Pi.sub_apply, Row.lin_sub, Algebra.smul_def]
        push_cast at e1 e2 ⊢
        linear_combination (algebraMap ℝ K (((S.all r).ty.m : ℕ) : ℝ)⁻¹) * (e1 - e2) -
          ((dv (S.all r).ty.m ((π i).h S.toRows r) : K) - dv (S.all r).ty.m ((π j).h S.toRows r)) * e4
      unit := hc ▸ hne
      hc := by rw [← co_norm, AddSubgroupClass.coe_sub, map_sub]; exact h0
      hz := by rw [emb_sub, norm_emb] at h1; exact h1
      hf := fun r => (a4 r).sub (b4 r) }
  have w : ∀ r, o.word r = ((π i).ζ S.toRows r - (π j).ζ S.toRows r) / (i - j) := fun r => by
    simp only [Opening.word, o, hc, Proof.ζ, map_sub, Rows.all, Sum.elim_inr]; ring
  refine ⟨i, hi, j, hj, hij, o, rfl, rfl, w, ?_⟩
  have e : o.word = (i - j)⁻¹ • ((π i).ζ S.toRows - (π j).ζ S.toRows) := by
    funext r; rw [w, div_eq_inv_mul]; rfl
  unfold Proof.Θ at a6 b6
  rw [e, map_smul, map_sub, sub_eq_iff_eq_add.mp a6, sub_eq_iff_eq_add.mp b6, a1, b1,
    add_sub_add_left_eq_sub, ← sub_smul, smul_smul, inv_mul_cancel₀ hne, one_smul]

/-- Lemma B9. On a row that is not a list row and has 4τ'β < 1, whatever its vector and posted value, two openings with one slope give the same word. -/
theorem one_word (o : Opening S) (o' : Opening S') (h : o.OneSlope o') (r : ρ) (r' : ρ')
    (e : S.row r = S'.row r') (hl : (S.row r).ty.list = false) (hβ : 4 * pp.τ' * (S.row r).ty.β < 1) :
    o.word r = o'.word r' := by
  have a := o.eq (.inr r); have b := o'.eq (.inr r')
  have c := o.hf r; have c' := o'.hf r'
  simp only [Rows.all, Sum.elim_inr, Row.lin_eq, ← e, Row.Bd, hl] at a b c c'
  exact cover_lemma P pp.φ _ _ _ _ hβ _ _ _ _ _ _ _ _ a b o.unit o'.unit o.hc o'.hc c c' (congrFun h)

#print axioms extraction
#print axioms one_word
end FieldChallenge
