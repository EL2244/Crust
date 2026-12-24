import Sylvanite.Proof.Math.Protocol.Omu.KeyGen
import Sylvanite.Proof.Math.Protocol.Omu.Ideal
import Sylvanite.Spec.Reductions
import Sylvanite.Proof.Math.Ring.Params
import Sylvanite.Proof.Math.Oracle.Tweak
/-! One-more unforgeability, per tag. -/
open ENNReal
namespace Sylvanite.Suite
open Privacy
variable {S : Suite}

/-- The advantages of the three reductions against Module-LWE and the power-residue PRF.
`Ck` bounds the ratio of the key sampler to the uniform law. -/
noncomputable def Setup.hard (C : S.Setup) [Nonempty (Fin S.P.m)] (Ck : ℝ≥0∞) : ℝ≥0∞ :=
  S.P.m * mlweAdv S.P S.η (Fin S.P.n) (oneColumn S.P S.η C.redB)
    + ((S.P.e + 1) * S.P.m : ℕ) *
      mlweAdv S.P S.η (Fin S.P.n ⊕ Fin S.P.m) (oneColumn S.P S.η C.redUV)
    + Ck ^ (S.P.e + 1) * prfAdv S.P C.redPrf

/-- The terms that need no assumption: tag collisions, guessing. -/
noncomputable def statTerms (S : Suite) (Ck ε₁ εT : ℝ≥0∞) (qH qE qV : ℕ) : ℝ≥0∞ :=
  Ck ^ (S.P.e + 1) * ((S.symQueries qE qV : ℝ≥0∞) ^ 2 / (2 * S.P.p)
    + S.idealBound ε₁ εT qH qE qV)

/-- What the theorem asks of a suite, its extractor and its simulator. -/
structure OmuHyp (C : S.Setup) (cp cv cp' cv' : ℕ) (ε δ : ℕ → ℝ≥0∞) (φ : ℝ≥0∞ → ℝ≥0∞)
    (Ck ε₁ εT : ℝ≥0∞) : Prop where
  noWrap : S.P.NoWrap
  fold : ∀ e, 0 < e → e < 2 ^ S.P.f → Nat.Coprime e S.P.l
  clCosts : S.cl.Costs cp cv
  pkCosts : S.pk.Costs cp' cv'
  extracts : S.cl.Extracts S.RelCl C.ext ε
  zk : C.X.ZK S.HonPk cp' δ
  mono : Monotone φ
  hides : S.PkHides C.X C.Z φ
  expands : S.ExpandsUniformly C.resample
  key : ∀ a, S.Dk a ≤ Ck * PMF.uniformOfFintype S.P.F a
  spread : S.H.Spread ε₁ εT

variable [Nonempty (Fin S.P.m)] {C : S.Setup} {cp cv cp' cv' : ℕ} {ε δ : ℕ → ℝ≥0∞}
  {φ : ℝ≥0∞ → ℝ≥0∞} {Ck ε₁ εT : ℝ≥0∞} {qH qE qV : ℕ}

theorem real_le (h : OmuHyp C cp cv cp' cv' ε δ φ Ck ε₁ εT) (hA : C.A.Bounded qH qE qV)
    {T₀ : ℕ} (hL : ∀ L ∈ C.DL.support, S.Leftover T₀ L) :
    C.real true ≤ C.hard Ck + S.statTerms Ck ε₁ εT qH qE qV := by
  refine (Setup.real_le_ideal C h.key hA).trans ?_
  grw [Setup.ideal_le h.spread h.fold C hA hL]
  exact le_of_eq (by simp only [Setup.hard, statTerms]; ring)

/-- A bound on the one-more advantage when one KeyGen attempt succeeds with probability at least `a`. -/
theorem omu_le_rate (h : OmuHyp C cp cv cp' cv' ε δ φ Ck ε₁ εT)
    (hD : C.DL = S.startLogs S.P.keyTries S.noLogs) (hA : C.A.Bounded qH qE qV) {T₀ : ℕ}
    (h₀ : S.P.keyTries * (cp' + 1) ≤ T₀) {a : ℝ≥0∞} (ha0 : a ≠ 0)
    (ha : ∀ L, S.Leftover T₀ L → a ≤ Pr (S.keyAttempt.run S.rom L) fun o => o.1.isSome = true) :
    S.omuAdv C.A ≤ ε (qH + qE * cv) + (δ (T₀ + qH) + T₀ / Fintype.card S.H.Seed
        + φ (C.hard Ck + S.statTerms Ck ε₁ εT qH qE qV)) / a := by
  refine (omuAdv_le_rate h.noWrap h.clCosts h.pkCosts C h.extracts hA h.zk h.mono h.hides h.expands
    h₀ hD ha0 ha).trans ?_
  gcongr
  exact h.mono (real_le h hA fun L hL =>
    leftover_startLogs h.pkCosts _ 0 _ (leftover_nil 0) L (hD ▸ hL))

end Sylvanite.Suite

theorem Sylvanite.div_rate (x : ℝ≥0∞) {a : ℕ} (ha : a ≠ 0) :
    x / ((a : ℝ≥0∞) / 1000) = ENNReal.ofReal ((1000 / a : ℚ) : ℝ) * x := by
  have h : (0 : ℝ) < a := by positivity
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, ENNReal.ofReal_div_of_pos h,
    ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat, div_eq_mul_inv x,
    ENNReal.inv_div (.inl (by simp)) (.inl (by simp)), mul_comm]

namespace Sylvanite.Toy

theorem coprime_of_factors {f l : ℕ} (h : ∀ r, r.Prime → r ∣ l → 2 ^ f < r) (e : ℕ) (h0 : 0 < e)
    (he : e < 2 ^ f) : Nat.Coprime e l :=
  Nat.coprime_of_dvd fun r hr h1 h2 => by
    have := h r hr h2; have := Nat.le_of_dvd h0 h1; omega

end Sylvanite.Toy
