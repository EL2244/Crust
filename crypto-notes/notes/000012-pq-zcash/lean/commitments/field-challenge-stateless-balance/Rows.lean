import Mathlib
import ProofSystem
/-! The prover's side of Section B.1: honest rows, correctness, and Lemma B1 for all rows at once. -/
open Finset

namespace FieldChallenge
open OneWordPerRow SlopeRowCount RingModQ
variable {d : ℕ} [NeZero d] {K : Type*} [CommRing K] [Algebra ℝ K] {P : Neg d K} {F : Type*} [Field F]
  {pp : Params P F} {ρ Y : Type*} [AddCommGroup Y] [Module F Y]

theorem rnd_add (x : K) (k : P.R) : rnd P (x + k) = rnd P x + k := by
  apply (bZ P).equivFun.injective
  funext i
  simp only [rnd, map_add, LinearEquiv.apply_symm_apply, Pi.add_apply, Finsupp.add_apply, ← bZ_cast]
  rw [add_right_comm, Int.floor_add_intCast]; rfl
theorem dv_add (m : ℕ+) (h k : P.R) : dv m (h + ((m : ℕ) : P.R) * k) = dv m h + k := by
  apply (bZ P).equivFun.injective
  funext i
  simp only [dv, ← nsmul_eq_mul (m : ℕ) k, map_add, map_nsmul, LinearEquiv.apply_symm_apply, Pi.add_apply,
    Finsupp.add_apply, Finsupp.smul_apply]
  rw [nsmul_eq_mul, Int.add_mul_ediv_left _ _ (by exact_mod_cast m.ne_zero)]; rfl
theorem md_add (m : ℕ+) (h k : P.R) : md m (h + ((m : ℕ) : P.R) * k) = md m h := by
  have a := md_add_dv m (h + ((m : ℕ) : P.R) * k)
  rw [dv_add] at a
  linear_combination a - md_add_dv m h

/-- ⌊m x / q⌉ -/
noncomputable def Params.scale (pp : Params P F) (m : ℕ+) (x : P.R) : P.R :=
  rnd P (((m : ℕ) : ℝ) • (pp.q : ℝ)⁻¹ • (x : K))
theorem scale_add (hv : pp.Valid) (m : ℕ+) (x k : P.R) :
    pp.scale m (x + pp.q * k) = pp.scale m x + (m : ℕ) * k := by
  have q0 : (pp.q : ℝ) ≠ 0 := by exact_mod_cast hv.prime.ne_zero
  rw [Params.scale, Params.scale, ← rnd_add]
  congr 1
  simp only [← nsmul_eq_mul, AddMemClass.coe_add, AddSubmonoidClass.coe_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_add,
    smul_smul, inv_mul_cancel₀ q0, mul_one]

/-! u, ψ, t̂ and μ of a row of precision D with Γ = G⟨a, s⟩ + ε -/
noncomputable def Params.u (pp : Params P F) (D : ℕ+) (Γ : P.R) : P.R := md D (pp.scale D Γ)
noncomputable def Params.ψ (pp : Params P F) (D : ℕ+) (Γ : P.R) : P.R := dv D (pp.scale D Γ)
noncomputable def Params.that (pp : Params P F) (D : ℕ+) (Γ : P.R) : P.R := Γ - pp.q * pp.ψ D Γ
noncomputable def Params.μ (pp : Params P F) (D : ℕ+) (Γ : P.R) : F := - pp.φ (pp.ψ D Γ)
/-- what a row shows: t̂ and u -/
noncomputable def Params.view (pp : Params P F) (D : ℕ+) (Γ : P.R) : P.R × P.R := (pp.that D Γ, pp.u D Γ)

theorem view_add (hv : pp.Valid) (D : ℕ+) (Γ k : P.R) : pp.view D (Γ + pp.q * k) = pp.view D Γ := by
  simp only [Params.view, Params.that, Params.u, Params.ψ, scale_add hv, md_add, dv_add]
  congr 1; ring
theorem μ_add (hv : pp.Valid) (D : ℕ+) (Γ k : P.R) : pp.μ D (Γ + pp.q * k) = pp.μ D Γ - pp.φ k := by
  simp only [Params.μ, Params.ψ, scale_add hv, dv_add, map_add]; ring

section correctness
variable (S : Rows pp ρ) (s : Fin pp.n → P.R) (ε : Fin pp.M ⊕ ρ → P.R)
/-- Γ = G⟨a, s⟩ + ε -/
def Rows.Γ (r : Fin pp.M ⊕ ρ) : P.R := pp.G (S.all r).ty * ∑ k, pp.lift ((S.all r).a k) * s k + ε r

/-- a mask or a response x = (x₀, x₁, x_e) -/
abbrev Point (pp : Params P F) (ρ : Type*) := P.R × (Fin pp.n → P.R) × (Fin pp.M ⊕ ρ → P.R)
/-- h(x), W(x) and wd(x) -/
noncomputable def Rows.h (x : Point pp ρ) (r : Fin pp.M ⊕ ρ) : P.R :=
  pp.scale (S.all r).ty.m (S.Γ x.2.1 x.2.2 r - x.1 * pp.that (S.all r).ty.D (S.Γ s ε r))
noncomputable def Rows.W (x : Point pp ρ) (r : Fin pp.M ⊕ ρ) : P.R := md (S.all r).ty.m (S.h s ε x r)
noncomputable def Rows.wd (x : Point pp ρ) (r : ρ) : F := - pp.φ (dv (S.row r).ty.m (S.h s ε x (.inr r)))
/-- the proof that step 3 of Prove makes from a response z -/
noncomputable def Rows.proof (z : Point pp ρ) : Proof pp ρ :=
  ⟨z.1, z.2.1, fun r => S.h s ε z r - rnd P ((((S.all r).ty.m : ℕ) : ℝ) • Proof.hbar ⟨z.1, z.2.1, 0⟩ S r)⟩

theorem proof_h (hv : pp.Valid) (y : Point pp ρ) (κ : P.R) (r) : (S.proof s ε (y + κ • (1, s, ε))).h S r =
    S.h s ε y r + ((S.all r).ty.m : ℕ) * (κ * pp.ψ (S.all r).ty.D (S.Γ s ε r)) := by
  rw [Rows.h, ← scale_add hv, show (S.proof s ε (y + κ • (1, s, ε))).h S r = S.h s ε (y + κ • (1, s, ε)) r from
    add_sub_cancel _ _, Rows.h]
  congr 1
  simp only [Rows.Γ, Params.that, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, mul_add, sum_add_distrib, mul_left_comm _ κ, ← mul_sum]
  ring

/-- ζ = η + c μ -/
theorem proof_ζ (hv : pp.Valid) (y : Point pp ρ) (κ : P.R) : (S.proof s ε (y + κ • (1, s, ε))).ζ S =
    S.wd s ε y + pp.φ κ • fun r => pp.μ (S.row r).ty.D (S.Γ s ε (.inr r)) := funext fun r => by
  rw [Proof.ζ, proof_h S s ε hv]
  erw [dv_add]
  simp only [Rows.wd, Params.μ, map_add, map_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  change _ = _ + _ * -pp.φ (pp.ψ (S.all (.inr r)).ty.D _)
  ring

/-- Correctness. Let the words μ of the rows satisfy L μ = U, let φ(y₀) = 0 and z = y + κ S with S = (1, s, ε).
If the proof made from z passes the norm checks, it answers the challenge φ(κ) at the input (W(y), L η). -/
theorem correct (hv : pp.Valid) (S : Stmt pp ρ Y) (s ε) (y : Point pp ρ) (κ : P.R) (hy : pp.φ y.1 = 0)
    (hL : S.L (fun r => pp.μ (S.row r).ty.D (S.Γ s ε (.inr r))) = S.U)
    (hn : (S.proof s ε (y + κ • (1, s, ε))).Norms S.toRows) :
    (S.proof s ε (y + κ • (1, s, ε))).Answers S (S.W s ε y) (S.L (S.wd s ε y)) (pp.φ κ) := by
  have c : pp.φ (S.proof s ε (y + κ • (1, s, ε))).z0 = pp.φ κ := by simp [Rows.proof, hy]
  refine ⟨hn, c, funext fun r => by rw [Proof.W, proof_h _ s ε hv, md_add]; rfl, ?_⟩
  rw [Proof.Θ, proof_ζ _ s ε hv, c, map_add, map_smul, hL, add_sub_cancel_right]
end correctness

/-- rep(r) = r̃ - g⌊r̃/g⌉, where g' is the inverse of g in K, is a lift of φ(r̃) that depends on φ(r̃) alone -/
theorem rep_lift (hv : pp.Valid) (g' : K) (hg : g' * pp.g = 1) (x x' : P.R) :
    pp.φ (x - pp.g * rnd P (g' * x)) = pp.φ x ∧
    (pp.φ x = pp.φ x' → x - pp.g * rnd P (g' * x) = x' - pp.g * rnd P (g' * x')) := by
  refine ⟨by simp [(hv.quot.ker _).2 dvd_rfl], fun h => ?_⟩
  obtain ⟨k, hk⟩ := (hv.quot.ker (x - x')).1 (by rw [map_sub, h, sub_self])
  rw [sub_eq_iff_eq_add'.1 hk, AddMemClass.coe_add, MulMemClass.coe_mul, mul_add, ← mul_assoc, hg, one_mul, rnd_add]
  ring

section B1
variable (rep : F → P.R)
/-- Γ = g b̄ + rep(r) on a word row, from a residue b̄ mod q and a word r -/
def Params.wordΓ (pp : Params P F) (rep : F → P.R) (ω : Rq P pp.q × F) : P.R := pp.g * pp.lift ω.1 + rep ω.2

theorem mk_eq {q : ℕ} {a b : P.R} : (Ideal.Quotient.mk _ a : Rq P q) = Ideal.Quotient.mk _ b ↔ ∃ k, a = b + q * k := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  exact exists_congr fun k => sub_eq_iff_eq_add'

/-- Lemma B1, first and last parts: on a word row μ, t̂ and u are functions of (b̄ mod q, r); on a plain row t̂ and
u are functions of b̄ mod q, and t̂ ≡ b̄. -/
theorem row_functions (hv : pp.Valid) (D : ℕ+) (b r : P.R) :
    pp.view D (pp.g * b + r) = pp.view D (pp.g * pp.lift (Ideal.Quotient.mk _ b) + r) ∧
    pp.μ D (pp.g * b + r) = pp.μ D (pp.g * pp.lift (Ideal.Quotient.mk _ b) + r) ∧
    pp.view D b = pp.view D (pp.lift (Ideal.Quotient.mk _ b)) ∧
    (Ideal.Quotient.mk _ (pp.that D b) : Rq P pp.q) = Ideal.Quotient.mk _ b := by
  obtain ⟨k, hk⟩ := mk_eq.1 (hv.lift (Ideal.Quotient.mk _ b))
  rw [hk, show pp.g * (b + pp.q * k) + r = pp.g * b + r + pp.q * (pp.g * k) by ring, view_add hv, view_add hv,
    μ_add hv, (hv.quot.ker _).2 (dvd_mul_right _ _), sub_zero]
  exact ⟨rfl, rfl, rfl, mk_eq.2 ⟨-pp.ψ D b, by rw [Params.that]; ring⟩⟩

theorem word_bij [Finite F] (hv : pp.Valid) (hr : ∀ r, pp.φ (rep r) = r) (D : ℕ+) : Function.Bijective
    fun ω => ((Ideal.Quotient.mk _ (pp.wordΓ rep ω) : Rq P pp.q), pp.μ D (pp.wordΓ rep ω)) := by
  have := (card_Rq P _ hv.prime.pos).1
  refine Finite.injective_iff_bijective.1 fun ⟨b, r⟩ ⟨b', r'⟩ h => ?_
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  obtain ⟨k, hk⟩ := mk_eq.1 h1
  rw [hk, μ_add hv, sub_eq_self] at h2
  have g0 := (hv.quot.ker _).2 dvd_rfl
  obtain rfl : r = r' := by simpa [Params.wordΓ, g0, hr, h2] using congrArg pp.φ hk
  simp only [Params.wordΓ, map_add, map_mul, hv.lift, add_left_inj] at h1
  rw [(hv.quot.unit P _ hv.q_ne).mul_left_cancel h1]

/-- Lemma B1 for all word rows at once: if the pairs (b̄ mod q, r) are uniform, the words μ are uniform and
independent of all (t̂, u). -/
theorem words_uniform [Finite F] [Fintype ρ] (hv : pp.Valid) (hr : ∀ r, pp.φ (rep r) = r) (D : ρ → ℕ+)
    (V : Set (ρ → P.R × P.R)) (m : ρ → F) :
    dens {ω : ρ → Rq P pp.q × F | (fun r => pp.view (D r) (pp.wordΓ rep (ω r))) ∈ V ∧
        ∀ r, pp.μ (D r) (pp.wordΓ rep (ω r)) = m r} =
      dens {ω : ρ → Rq P pp.q × F | (fun r => pp.view (D r) (pp.wordΓ rep (ω r))) ∈ V} /
        Nat.card F ^ Fintype.card ρ := by
  let e := (Equiv.piCongrRight fun r => Equiv.ofBijective _ (word_bij rep hv hr (D r))).trans
    (Equiv.arrowProdEquivProdArrow ..)
  let V' : Set (ρ → Rq P pp.q) := {a | (fun r => pp.view (D r) (pp.lift (a r))) ∈ V}
  have hV : ∀ ω, (fun r => pp.view (D r) (pp.wordΓ rep (ω r))) ∈ V ↔ (e ω).1 ∈ V' := fun ω =>
    iff_of_eq (congrArg (· ∈ V) (funext fun r => (row_functions hv _ _ 0).2.2.1))
  have c : ∀ T : Set (ρ → F), {ω | (e ω).1 ∈ V' ∧ (e ω).2 ∈ T}.ncard = V'.ncard * T.ncard := fun T => by
    rw [← Set.ncard_prod]
    exact Set.ncard_preimage_of_injective_subset_range (s := V' ×ˢ T) e.injective (by simp)
  have c1 := c {m}; have c2 := c Set.univ
  simp only [Set.mem_singleton_iff, funext_iff, Set.mem_univ, and_true, Set.ncard_singleton, Set.ncard_univ,
    Nat.card_fun, Nat.card_eq_fintype_card (α := ρ)] at c1 c2
  have n0 : (Nat.card F : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  simp only [hV, dens]
  rw [c2]; erw [c1]; push_cast; field_simp

/-- Without rep(r), the row shows its word: μ = φ(t̂)/q. -/
theorem no_rep (hv : pp.Valid) (D : ℕ+) (b : P.R) :
    pp.μ D (pp.g * b) = pp.φ (pp.view D (pp.g * b)).1 / pp.q := by
  rw [eq_div_iff hv.q_ne]
  simp [Params.view, Params.that, Params.μ, (hv.quot.ker _).2 dvd_rfl, mul_comm]
end B1

#print axioms correct
#print axioms rep_lift
#print axioms row_functions
#print axioms words_uniform
#print axioms no_rep
end FieldChallenge
