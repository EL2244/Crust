import Sylvanite.Spec.Math.Numbers.SizeRow
import Sylvanite.Proof.Math.Numbers.SizeWire
import Sylvanite.Spec.Instance
/-! What a column of SPEC 2.2's table of sizes claims, and the check that proves it. -/
open Finset
namespace Sylvanite.Consts
open Nizk Merkle Params

/-- The rows with SPEC's names, in SPEC's order. -/
def SizeRow.text (z : SizeRow) : List (String × ℕ) :=
  [("body", z.body), ("pi_pk_mean", z.piMean), ("pi_pk_max", z.piMax), ("ct", z.ct),
    ("proof_mean", z.proofMean), ("proof_max", z.proofMax), ("request_mean", z.requestMean),
    ("request_max", z.requestMax), ("response", z.response), ("pk_max", z.pkMax)]

/-- The mean bytes of a proof with `fixed` words besides siblings, when the `l` positions are a
uniform subset (as `Sampler.positions_some` shows for Query). -/
noncomputable def meanBytes (fixed logN l : ℕ) : ℚ :=
  (∑ S ∈ powersetCard l (range (2 ^ logN)), (8 * (fixed + num(digestWords) * nsib logN (S.sort (· ≤ ·))) : ℕ) : ℕ)
    / #(powersetCard l (range (2 ^ logN)))

theorem meanBytes_eq (fixed logN : ℕ) {l : ℕ} (hl : 0 < l) : meanBytes fixed logN l =
    (8 * (fixed * (2 ^ logN).fast_choose l + num(digestWords) * sibTotal logN l) : ℕ)
      / ((2 ^ logN).fast_choose l : ℕ) := by
  rw [meanBytes, ← mul_sum, sum_add_distrib, ← mul_sum, sum_nsib _ hl, sum_const,
    card_powersetCard, card_range, ← Nat.choose_eq_fast_choose, smul_eq_mul, mul_comm _ fixed]

variable {P : Params} (C : Consts P) {K : Type} [Field K] [Algebra (ZMod P.q) K]
  (c : ClientCfg P K) (k : KeyCfg P) (z : SizeRow)

open Classical in
/-- Exact lengths of keys, ciphertexts and responses. For proofs, whose length is given by their positions (`ProofSize`): the
maximum over sets of positions, which bounds what provers write and verifiers accept, and the mean to the nearest byte. -/
structure HasSizes : Prop where
  body : ∀ pk, (Hash.bytes (C.bodyWords pk)).length = z.body
  ct : ∀ ct : P.Ct, ct.enc.length = z.ct
  response : ∀ N (r : (C.suite N).Response), (r.hc.isSome ↔ P.nChk ≠ 0) →
    (C.encResponse N r).length = z.response
  proofMax : ∃ n, IsSibMax c.logN c.l n ∧ z.proofMax = 8 * (clFixed c + num(digestWords) * n)
  piMax : ∃ n, IsSibMax k.logD k.l n ∧ z.piMax = 8 * (pkFixed k + num(digestWords) * n)
  sums : z.requestMax = z.ct + z.proofMax ∧ z.pkMax = 2 + z.body + z.piMax ∧
    z.requestMean = z.ct + z.proofMean
  request : ∀ O st key ws ct,
    (C.clCodec c).verify ((c.tail C.hashes).iop.comap (·, key)) O st ws = true ∨
      (∃ W r, (C.clCodec c).prove ((c.tail C.hashes).iop.comap (·, key)) O st W r = some ws) →
    (encRequest (P := P) ct ws).length ≤ z.requestMax
  pk : ∀ O pk A ws,
    (C.pkCodec k).verify ((k.tail C.hashes).iop.comap (·, A)) O pk ws = true ∨
      (∃ W r, (C.pkCodec k).prove ((k.tail C.hashes).iop.comap (·, A)) O pk W r = some ws) →
    (C.encPk pk ws).length ≤ z.pkMax
  proofMean : |meanBytes (clFixed c) c.logN c.l - z.proofMean| ≤ 1 / 2
  piMean : |meanBytes (pkFixed k) k.logD k.l - z.piMean| ≤ 1 / 2

/-- `pos` attains the bound `sibMax`. -/
def attains (logN l : ℕ) (pos : List ℕ) : Prop :=
  pos.length = l ∧ pos.Pairwise (· < ·) ∧ (∀ x ∈ pos, x < 2 ^ logN) ∧ nsib logN pos = sibMax logN l

instance (logN l pos) : Decidable (attains logN l pos) := inferInstanceAs (Decidable (_ ∧ _))

/-- `m` is within 1/2 of the mean. -/
def meanOk (fixed logN l m : ℕ) : Prop :=
  0 < l ∧ |((8 * (fixed * (2 ^ logN).fast_choose l + num(digestWords) * sibTotal logN l) : ℕ) : ℚ)
      / ((2 ^ logN).fast_choose l : ℕ) - m| ≤ 1 / 2

instance (fixed logN l m) : Decidable (meanOk fixed logN l m) := inferInstanceAs (Decidable (_ ∧ _))

variable {C c k z}
theorem hasSizes (h : C.Fits) (f : ProofFits c k) (pc pk : List ℕ)
    (h1 : bodyBytes C = z.body ∧ ctBytes P = z.ct ∧
      num(fpBytes) * P.nMain + (if P.nChk = 0 then 0 else num(digestBytes)) = z.response)
    (h2 : attains c.logN c.l pc ∧ attains k.logD k.l pk)
    (h3 : z.proofMax = 8 * (clFixed c + num(digestWords) * sibMax c.logN c.l) ∧
      z.piMax = 8 * (pkFixed k + num(digestWords) * sibMax k.logD k.l))
    (h4 : z.requestMax = z.ct + z.proofMax ∧ z.pkMax = 2 + z.body + z.piMax ∧
      z.requestMean = z.ct + z.proofMean)
    (h5 : meanOk (clFixed c) c.logN c.l z.proofMean ∧ meanOk (pkFixed k) k.logD k.l z.piMean) :
    HasSizes C c k z where
  body pk := (length_body pk).trans h1.1
  ct ct := (length_ct ct).trans h1.2.1
  response N r e := by
    rw [length_response, ← h1.2.2]
    by_cases h0 : P.nChk = 0 <;> simp [h0] at e <;> simp [h0, e]
  proofMax := ⟨_, isSibMax_of pc h2.1, h3.1⟩
  piMax := ⟨_, isSibMax_of pk h2.2, h3.2⟩
  sums := h4
  request O st key ws ct e := by
    have := (e.elim (cl_verify_size h f) fun ⟨_, _, e⟩ => cl_prove_size e).le
    rw [length_request]; omega
  pk O pk A ws e := by
    have := (e.elim (pk_verify_size h f) fun ⟨_, _, e⟩ => pk_prove_size e).le
    rw [length_pk]; omega
  proofMean := meanBytes_eq _ _ h5.1.1 ▸ h5.1.2
  piMean := meanBytes_eq _ _ h5.2.1 ▸ h5.2.2

end Sylvanite.Consts
