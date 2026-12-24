import Sylvanite.Spec.Suite
import Sylvanite.Witness.Par
import Meta.Num
import Sylvanite.Witness.NizkGrindKey
import Sylvanite.Witness.NizkKeyControl
/-!
What grinding buys in the key proof. With `2^41` hash calls, a key without a witness is accepted
with probability at least `2^(30 - oddsBare)` if the verifier asks for no grinding, which is above
the bound of the claim (about `2^(43 - level)`). The same strategy, aimed at the real verifier,
succeeds with probability at least `2^(30 - odds)`.
-/
open ENNReal
namespace Sylvanite.Witness.Cheat
open Nizk Suites Final Final.Scheme Bridge Consts
set_option maxRecDepth 8000

section
variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P} (T : Setting C (proofs C.hashes c k))

/-- Without grinding the key game is lost with probability at least `2^-e`, and the claim is false. -/
def NoGrind (e : ℕ) : Prop :=
  (∃ A, AtClients A (oneLoad (2 ^ 41)) ∧ 1 / 2 ^ e ≤ keyLoss T (grinding C k 0) A) ∧
    KeyFails T (grinding C k 0)

/-- The real clients lose the key game of the claim with probability at least `2^-e`. -/
def Tight (e : ℕ) : Prop :=
  ∃ A, AtClients A (oneLoad (2 ^ 41)) ∧ 1 / 2 ^ e ≤ keyLoss T (keyReal C k) A

variable {T} (r : KeyReady T) (z : LazyFits c k) {a E : ℕ} (ok : k.Ok num(level) a)
  (hβ : T.β = bridge r.fits (proofBytes r.fits r.proofFits)) {mat : P.PubMat}
  (hm : ∀ A, ¬ ∃ w : P.PkWit, w.Encrypts ⟨mat, A⟩ ∧ T.Good w)
include z ok hβ hm

set_option exponentiation.threshold 500 in
theorem noGrind (o : Odds k 0 E) (hE : E ≤ num(level - 14)) : NoGrind T (E - 30) := by
  obtain ⟨gen, q, p⟩ := grinding_lost ok o r.fits r.proofFits r.small z r.W hβ r.toA r.card hm
  refine ⟨⟨_, at_loader q, p⟩, keyFails_of q p (lt_of_lt_of_le (b := 1 / 2 ^ num(level - 44)) ?_ ?_)⟩
  · rw [← ENNReal.toReal_lt_toReal (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness)]
    simp; norm_num
  · gcongr
    exacts [one_le_two, by omega]

theorem tight (o : Odds k k.g E) : Tight T (E - 30) := by
  obtain ⟨gen, q, p⟩ := grinding_lost ok o r.fits r.proofFits r.small z r.W hβ r.toA r.card hm
  refine ⟨_, at_loader q, p.trans_eq (congrArg (keyLoss T · _) (funext fun A => ?_))⟩
  rw [grinding, ground_self]; rfl
end

@[reducible] protected def _root_.Sylvanite.SuiteId.oddsBare : SuiteId → ℕ
  | .P192T => num(oddsBare_P192T) | .V192 => num(oddsBare_V192) | .V192T => num(oddsBare_V192T) | .B192 => num(oddsBare_B192)
@[reducible] protected def _root_.Sylvanite.SuiteId.odds : SuiteId → ℕ
  | .P192T => num(odds_P192T) | .V192 => num(odds_V192) | .V192T => num(odds_V192T) | .B192 => num(odds_B192)

protected theorem _root_.Sylvanite.SuiteId.keyNoGrind (s : SuiteId) : NoGrind s.setting (s.oddsBare - 30) :=
  noGrind s.keyReady s.lazyFits s.keyOk rfl s.noWitness
    (by cases s <;> exact ⟨by decide +kernel, by decide, by rw [KeyLayout.nc_eq]; decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel⟩) (by cases s <;> decide)

protected theorem _root_.Sylvanite.SuiteId.keyTight (s : SuiteId) : Tight s.setting (s.odds - 30) :=
  tight s.keyReady s.lazyFits s.keyOk rfl s.noWitness
    (by cases s <;> exact ⟨by decide +kernel, by decide, by rw [KeyLayout.nc_eq]; decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel⟩)

end Sylvanite.Witness.Cheat
