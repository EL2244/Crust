import Sylvanite.Proof.Math.SuiteFacts
import Sylvanite.Proof.Math.Numbers.Table
import Sylvanite.Proof.Math.Numbers.Sizes
/-! Two formulas behind tables of numbers are tied to the proof systems: the length of a proof and the chance of one nonce. -/
open ENNReal
set_option maxRecDepth 8000
namespace Sylvanite.Witness.ProofNumbers
open Nizk Numbers Consts Suites
variable (s : SuiteId)

open Classical in
/-- A proof that a prover writes or a verifier accepts has the fixed words and one digest for each sibling of some set of opened
positions. The maxima and means of `HasSizes` are taken of this length. -/
theorem lengths : let C := s.C; let c := s.cl; let k := s.key
    (∀ O st key ws, (C.clCodec c).verify ((c.tail C.hashes).iop.comap (·, key)) O st ws = true ∨
      (∃ W r, (C.clCodec c).prove ((c.tail C.hashes).iop.comap (·, key)) O st W r = some ws) →
      ProofSize (clFixed c) c.logN c.l ws) ∧
    ∀ O pk A ws, (C.pkCodec k).verify ((k.tail C.hashes).iop.comap (·, A)) O pk ws = true ∨
      (∃ W r, (C.pkCodec k).prove ((k.tail C.hashes).iop.comap (·, A)) O pk W r = some ws) →
      ProofSize (pkFixed k) k.logD k.l ws :=
  ⟨fun _ _ _ _ e => e.elim (cl_verify_size s.fits s.proofFits) fun ⟨_, _, e⟩ => cl_prove_size e,
    fun _ _ _ _ e => e.elim (pk_verify_size s.fits s.proofFits) fun ⟨_, _, e⟩ => pk_prove_size e⟩

/-- On a uniform answer of the oracle, grinding with `g` bits passes and all `l` positions lie in `A`. -/
noncomputable def hits (B g logN l : ℕ) (A : Finset ℕ) : ℝ≥0∞ :=
  Pr (PMF.uniformOfFintype (Raw B)) fun x => Raw.grind g x = true ∧ ∃ S, Raw.pos g logN l x = some S ∧ ∀ i ∈ S, i ∈ A

theorem hits_le {B g logN l d lo hi A} (hg : g ≤ 64) (hN : logN ≤ 64) (hB : l * 256 + 1 ≤ 17 * B)
    (r : Repair (2 ^ logN) l d g lo hi) (hA : A.card ≤ d) : 2 ^ lo * hits B g logN l A ^ 10 ≤ 1 := by
  refine (mul_le_mul_right (pow_le_pow_left' ((Raw.posOk hg hN hB).query_le hA) 10) _).trans ?_
  rw [epsQuery, ENNReal.div_eq_inv_mul, mul_pow, mul_left_comm, ← ENNReal.inv_pow, ← ENNReal.div_eq_inv_mul]
  refine ENNReal.div_le_of_le_mul ?_
  rw [one_mul]
  exact_mod_cast r.1

theorem repair : Repair (2 ^ s.cl.logN) s.cl.l (s.cl.k + s.cl.l) s.cl.g repairText.1 repairText.2 ∧
    Repair (2 ^ s.key.logD) s.key.l s.key.dq s.key.g repairText.1 repairText.2 := by
  cases s
  exacts [repair_P192T, repair_V192, repair_V192T, repair_B192]

/-- For a false claim that agrees with a codeword on as many positions as the degree allows, one nonce opens only such positions
with probability at most `2 ^ (-lo / 10)` for `lo = repairText.1`, in both proof systems. -/
theorem nonce : (∀ A, A.card ≤ s.cl.k + s.cl.l → 2 ^ repairText.1 * hits s.cl.B s.cl.g s.cl.logN s.cl.l A ^ 10 ≤ 1) ∧
    ∀ A, A.card ≤ s.key.dq → 2 ^ repairText.1 * hits s.key.B s.key.g s.key.logD s.key.l A ^ 10 ≤ 1 :=
  ⟨fun _ => hits_le s.clOk.g_le s.clOk.logN_le s.clOk.blkp (repair s).1,
    fun _ => hits_le s.keyOk.num.g_le s.keyOk.num.logN_le (by have := s.keyOk.blocks; omega) (repair s).2⟩

end Sylvanite.Witness.ProofNumbers
