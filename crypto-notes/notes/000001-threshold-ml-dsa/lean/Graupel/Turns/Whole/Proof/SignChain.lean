import Graupel.Proof.LastMessage.SignCore
import Graupel.Proof.SignTopBuilt
import Graupel.Turns.Whole.Proof.SignLabel
import Graupel.Turns.Whole.Proof.SignLock
import Graupel.Turns.Whole.Proof.SignSet
/-! # Graupel with tokens: the bound on the game with one ideal signer with tokens -/
noncomputable section
namespace Graupel.Proof.Sign.Tokens
open Classical Finset Function Common
open Graupel.Reductions (toCore toInner)
open Graupel.Proof.Two.Sign (Blind.plain Blind.hop13 Blind.hop14 Blind.hop15 Blind.tried)
variable {C : Caps} {E : Two.Sign.Engine} {L : Constants} {v : Gains}
theorem core_le (up : Raised) (P : Premises C E L) (B : Caller E) (p : Positive v)
    (b : ∀ r, v.Bounds Sign.Call.isOra ((toCore E).run ((toTokens E r).run B)))
    (few : Paid (fresh E none B)) {y : ℝ}
    (hy : (Blind.plain C E fun A => Stock.key.map (Common.image A)).chance (fresh E none B) ≤ y) :
    (core C E).chance ((toCore E).run ((toTokens E flag).run B)) ≤ (√(inner C E L v B y) + xb C v) ^ 2 := by
  obtain ⟨cg, es, -, fρ, -⟩ := P.signs
  have b2 (r) : (v.under (max · 1) 0).Bounds Sign.Call.isOra (fresh E r B) := (Sign.through v).2 _ (b r)
  have a12 := hop12 C E _ v p (b flag)
  have a7 := chains.1 _ _ _ (hop7 C E (fresh E flag B))
  have a8 := hop8 C E _ _ (b2 flag)
  have a9 := hop9 C E _ _ P.grid p.under (b2 flag)
  have a16 := chains.1 _ _ _ (up C E B P.grid)
  have a10 := chains.1 _ _ _ (blind_hidden C E few)
  have u : (Blind.tried C E .sim).chance (fresh E none B) ≤ L.eγ + L.Fρ * keyTestRate⁻¹ * y := (Blind.hop15 C E L P _).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hy (mul_nonneg fρ (inv_nonneg.2 ENNReal.toReal_nonneg))) _)
  have a13 := chains.1 _ _ _ ((Blind.hop13 C E (fresh E none B)).trans (add_le_add_left (mul_le_mul_of_nonneg_left
    ((Blind.hop14 C E L P _).trans (add_le_add_left (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (chance_nonneg ..) u (by norm_num)) cg) _)) (pow_nonneg phi_nonneg _)) _))
  simp only [Gains.under, max_self, mul_zero, add_zero] at a8 a9
  have s (μ : ℝ) (m : ℕ) (h : 0 ≤ μ) := p 1 (own C) m μ h
  have ⟨_, e1, _⟩ := s eTau C.blocks (by unfold eTau; positivity)
  have ⟨_, e2, _⟩ := s eName C.blocks (by unfold eName; positivity)
  have ⟨x3, e3, _⟩ := s eCell C.tries (by unfold eCell; positivity)
  have ⟨x4, e4, _⟩ := s Lock.mass C.tries (by unfold Lock.mass; positivity)
  have e5 : 0 ≤ (C.tries + C.tries) * eSeed := by unfold eSeed; positivity
  have g3 : 0 ≤ gap (blocks E) ((toBlocks C E).run ((toCore E).run ((toTokens E flag).run B)) ()) := abs_nonneg _
  have g4 : 0 ≤ Lock.advantages (setup C E) ((toLock C E).run (fresh E flag B)) := sum_nonneg fun _ _ => abs_nonneg _
  have m1 : 0 ≤ eSmooth := by unfold eSmooth; positivity
  have m2 : 0 ≤ eApart := by unfold eApart; positivity
  have m3 : 0 ≤ C.tries * eToken := by unfold eToken; positivity
  have y0 : 0 ≤ L.eγ + L.Fρ * keyTestRate⁻¹ * y := (chance_nonneg ..).trans u
  have tail : 0 ≤ phi ^ C.tries * (L.CG * (L.eγ + L.Fρ * keyTestRate⁻¹ * y) ^ (1 - 1 / 450 : ℝ) + L.est) :=
    mul_nonneg (pow_nonneg phi_nonneg _) (add_nonneg (mul_nonneg cg (Real.rpow_nonneg y0 _)) es)
  have two {x : ℝ} (h : 0 ≤ x) : 0 ≤ 2 * x := mul_nonneg zero_le_two h
  have a11 := join a16 a10 (chance_nonneg _ _) (chance_nonneg _ _) m3 e5 le_rfl
  have j := six a12 a7 a8 a9 a11 a13 (chance_nonneg _ _) (chance_nonneg _ _) (chance_nonneg _ _)
    (chance_nonneg _ _) (chance_nonneg _ _) tail (add_nonneg (add_nonneg (two e1) e2) g3) (add_nonneg m1 m2) e3
    (add_nonneg (two e4) g4) (add_nonneg m3 e5) m1 x3 (two x4) (add_nonneg le_rfl le_rfl)
  have := chains.2.2.1 _ _ (inner C E L v B y) _ (xb C v) _ 0 (by unfold inner eb hard fresh; linarith) (by unfold xb; linarith) j
  simpa only [add_zero] using chains.2.2.2 _ _ _ _ (chance_nonneg _ _) this
theorem lower : Lower := fun carried up C E L v B f rows y P p b few f0 table hy => by
  have c := core_le up P B p.under (fun r => (Sign.through v).1 E _ (b r)) few hy
  have e : xb C (v.under (max · 1) 0) = xb C v ∧ eb C (v.under (max · 1) 0) = eb C v := by
    simp only [xb, eb, Gains.under, max_self, mul_zero, add_zero, and_self]
  rw [inner, e.1, e.2] at c
  exact (carried C E B).trans (add_le_add_left
    (table.trans (mul_le_mul_of_nonneg_left ((add_le_add_left c _).trans_eq (add_comm ..)) f0)) _)
end Graupel.Proof.Sign.Tokens
