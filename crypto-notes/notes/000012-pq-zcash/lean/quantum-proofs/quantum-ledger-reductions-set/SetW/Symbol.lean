import SevenRoundProof.ZeroKnowledge
import QuantumLedger.FreeSymbol
/-! Lemma S14.2: the map L takes the polynomial part of a fraction and reads one entry at one phase. -/
open Finset Classical Polynomial
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option autoImplicit false
noncomputable section
namespace FlatLedger.PaymentProof
theorem div_add {k : Type} [Field k] (a b c : k[X]) : (a + b) / c = a / c + b / c := by simp only [Polynomial.div_def, add_divByMonic, add_mul, mul_add]
theorem div_smul {k : Type} [Field k] (x : k) (a c : k[X]) : (x • a) / c = x • (a / c) := by simp only [Polynomial.div_def, smul_divByMonic, mul_smul_comm]
theorem div_scale {k : Type} [Field k] (a : k[X]) {c d : k[X]} (c0 : c ≠ 0) (d0 : d ≠ 0) : (d * a) / (d * c) = a / c := by
  conv_lhs => rw [← EuclideanDomain.div_add_mod a c, mul_add, ← mul_assoc, div_add, mul_div_cancel_left₀ _ (mul_ne_zero d0 c0)]
  rw [(Polynomial.div_eq_zero_iff (mul_ne_zero d0 c0)).2 (by
    rw [degree_mul, degree_mul]; exact WithBot.add_lt_add_left (degree_ne_bot.2 d0) (degree_mod_lt a c0)), add_zero]
namespace Par
variable {k B K F Inst U Ph : Type} [Field k] [Field B] [Field K] [Field F] [Algebra k B] [Algebra k K] [Algebra B F]
  [Fintype K] [Fintype F] [Fintype B] [Fintype U] [Fintype Ph] (P : Par k B K F Inst) (e : Module.Basis U k B) (q : U × Ph ≃ P.C)
  (b : Ph → B[X]) (hel : ∀ u p, P.R.el (q (u, p)) = Polynomial.C (e u) * b p) (p : Ph) (I : Fin P.k0)
theorem comp_mul (c g f) : P.R.comp c (P.R.io g * f) = g * P.R.comp c f := by rw [← P.R.rd_du, mul_left_comm, P.R.rd_io, P.R.rd_du]
/-- Entry I of the polynomial parts of the components of ψ/χ at phase p, as one symbol. -/
def part (ψ : B[X]) (χ : k[X]) : B := ∑ u, P.co (P.R.comp (q (u, p)) ψ / χ) I • e u
theorem part_eq {ψ ψ' χ χ'} (c : χ ≠ 0) (c' : χ' ≠ 0) (h : P.R.io χ' * ψ = P.R.io χ * ψ') : P.part e q p I ψ χ = P.part e q p I ψ' χ' :=
  sum_congr rfl fun u _ => by rw [← div_scale _ c c', ← comp_mul, h, comp_mul, mul_comm χ', div_scale _ c' c]
theorem frac (f : RatFunc B) : ∃ x : B[X] × k[X], x.2 ≠ 0 ∧ Sev.fr (P.R.io x.2) * f = Sev.fr x.1 := by
  obtain ⟨χ, c, -, w, h⟩ := P.R.norm f.denom f.denom_ne_zero
  refine ⟨(w * f.num, χ), c, ?_⟩
  have := (div_eq_iff (RatFunc.algebraMap_ne_zero f.denom_ne_zero)).1 f.num_div_denom
  simp only [Sev.fr, h, map_mul, this]; ring
def sym0 (f : RatFunc B) : B := P.part e q p I (P.frac f).choose.1 (P.frac f).choose.2
theorem sym0_eq {f ψ χ} (c : χ ≠ 0) (h : Sev.fr (P.R.io χ) * f = Sev.fr ψ) : P.sym0 e q p I f = P.part e q p I ψ χ := by
  obtain ⟨a, d⟩ := (P.frac f).choose_spec
  refine P.part_eq e q p I a c (RatFunc.algebraMap_injective B ?_)
  simp only [Sev.fr] at h d
  rw [map_mul, map_mul, ← h, ← d]; ring
/-- The map L. -/
def ppRead : RatFunc B →ₗ[B] B where
  toFun := P.sym0 e q p I
  map_add' f g := by
    obtain ⟨⟨ψ, χ⟩, c, h⟩ := P.frac f
    obtain ⟨⟨ψ', χ'⟩, c', h'⟩ := P.frac g
    simp only [Sev.fr] at h h' c c'
    have a : Sev.fr (P.R.io (χ * χ')) * f = Sev.fr (P.R.io χ' * ψ) := by simp only [map_mul]; rw [← h]; ring
    have d : Sev.fr (P.R.io (χ * χ')) * g = Sev.fr (P.R.io χ * ψ') := by simp only [map_mul]; rw [← h']; ring
    rw [P.sym0_eq e q p I (mul_ne_zero c c') a, P.sym0_eq e q p I (mul_ne_zero c c') d,
      P.sym0_eq e q p I (mul_ne_zero c c') (ψ := P.R.io χ' * ψ + P.R.io χ * ψ') (by rw [mul_add, a, d]; exact (map_add _ _ _).symm)]
    simp only [part, map_add, div_add, co_add, Pi.add_apply, add_smul, sum_add_distrib]
  map_smul' a f := by
    obtain ⟨⟨ψ, χ⟩, c, h⟩ := P.frac f
    rw [P.sym0_eq e q p I c h, P.sym0_eq e q p I c (ψ := a • ψ) (by
      rw [mul_smul_comm, h, Sev.fr, Sev.fr, Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply])]
    have s : ∀ (x : U → k) (g : U → k[X]), P.co ((∑ u, x u • g u) / χ) I = ∑ u, x u * P.co (g u / χ) I := fun x g => by
      let D : k[X] →ₗ[k] k[X] := ⟨⟨(· / χ), fun a b => div_add a b χ⟩, fun x a => div_smul x a χ⟩
      rw [show (∑ u, x u • g u) / χ = ∑ u, x u • (g u / χ) from (map_sum D _ _).trans (sum_congr rfl fun u _ => D.map_smul _ _)]
      simp [co]
    simp only [part, P.comp_smul e q b hel, s, sum_smul, RingHom.id_apply, smul_eq_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [mul_smul_comm, ← e.sum_repr (a * e u), smul_sum]
    simp [smul_smul, mul_comm]
/-- On a fraction of the decoder, L gives the bits of the decoded rows. -/
theorem sym_rows {S : Sev P} {w T s} (r : S.Rep w T s) (i : P.I) (a : U → Pt K) (h : ∀ u, P.loc (.inl (.inl (a u))) = some (i, q (u, p))) :
    P.ppRead e q b hel p I (Sev.fr (s.N (some i)) / Sev.fr s.D) = ∑ u, s.wit (a u) I • e u := by
  have d := RatFunc.algebraMap_ne_zero r.D0
  refine (P.sym0_eq e q p I r.χ0 (ψ := s.ψ (some i)) ?_).trans (sum_congr rfl fun u _ => by
    simp only [Sev.Sol.wit, Sev.Sol.tab, Sev.Sol.row, h, Option.elim_some])
  rw [← mul_div_assoc, div_eq_iff d, ← map_mul, ← map_mul, mul_comm (s.ψ _), r.eq]
end Par
end FlatLedger.PaymentProof
