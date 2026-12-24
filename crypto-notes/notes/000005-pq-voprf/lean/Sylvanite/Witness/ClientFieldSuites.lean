import Sylvanite.Spec.Suite
import Sylvanite.Witness.ClientFields
import Sylvanite.Witness.MoreSimSuites
import Sylvanite.Witness.MoreKeySuites
import Sylvanite.Proof.Headline
/-!
Each client field of the claims holds for the real clients and fails for clients with one
check removed, in the same game and for an attacker within the same kind of bound.
-/
open ENNReal
namespace Sylvanite.Witness
open Final Final.Scheme Bridge
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N)

/-- The scheme of `T` with validation `val`, Finalize `fin`, and `ρ rnd` for `rnd`. -/
noncomputable abbrev weak (val fin ρ) := scheme T.W (changed T.W val fin ρ) T.Good T.β

/-- The fields of `Secure` fail without the key id in the hashes, with a constant `rnd`, and without
the check of the key proof, of the reference or of a short key. Without the proof check the judge asks
for a witness of the key that these clients accept. -/
structure SecureFails : Prop where
  noId : ∀ κ, let S := weak T (checkUnbound (S := C.suite N) κ) (C.suite N).finalize id
    FailsPriv S ∧ FailsSim S ∧ ∀ good, FailsKey S good
  fixedRnd : ∀ r, let S := weak T (C.suite N).checkKey (C.suite N).finalize fun _ => r
    FailsPriv S ∧ FailsSim S
  noProof : let S := weak T (checkNothing (S := C.suite N)) (C.suite N).finalize id
    FailsPriv S ∧ FailsKey S fun pk r => (hasWitness (unproved T) T.Good pk r).subst T.β.lower
  short : ∀ good, FailsKey (trusting T) good
  pin : ∀ good, FailsKey (unpinned T) good

/-- Every field of `Verifiable` fails for clients that finish with `fin`. -/
def VerifiableFails
    (fin : (C.suite N).ClientState → (C.suite N).Response → (C.suite N).M (Option (C.suite N).Outputs)) :
    Prop :=
  let S := weak T (C.suite N).checkKey fin id
  FailsVerif S ∧ FailsLinks S ∧ FailsExact S

theorem mapLeak_id' {Q R L} (S : Scheme Q R L) : S.mapLeak id = S := by
  cases S; simp [Scheme.mapLeak, Prod.map_id]

theorem unmap {Q R L} (p : ∀ S : Scheme Q R L, S.ClientSim → Prop) {S : Scheme Q R L} {X}
    (h : p (S.mapLeak id) X) : ∃ X, p S X :=
  (by rintro _ rfl X h; exact ⟨X, h⟩ : ∀ S', S' = S → ∀ X, p S' X → ∃ X, p S X) _ (mapLeak_id' S) X h

theorem weak_id : weak T (C.suite N).checkKey (C.suite N).finalize id = real T :=
  congrArg (scheme T.W · T.Good T.β) (changed_id T.W)

theorem frac_le {a b j : ℕ} {c : ℝ≥0∞} (hc : c = (b : ℝ≥0∞)⁻¹) (h : a * b * 2 ^ j + 5 ≤ 5 * 2 ^ j)
    (hb : 0 < b) : (a : ℝ≥0∞) / 5 ≤ c * (1 - 1 / 2 ^ j) := by
  subst hc
  have h' : (a : ℝ) * b * 2 ^ j + 5 ≤ 5 * 2 ^ j := by exact_mod_cast h
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  refine toReal_le (by finiteness) (ENNReal.mul_ne_top (by simp; omega) (by finiteness)) ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_sub_of_le (by simp [one_le_pow₀]) one_ne_top]
  simp only [ENNReal.toReal_div, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_ofNat,
    ENNReal.toReal_one, ENNReal.toReal_pow]
  have : (0 : ℝ) < 2 ^ j := by positivity
  field_simp
  linarith

theorem fifth₁ {j} (h : 1 ≤ j) : (1 : ℝ≥0∞) / 5 ≤ 1 * (1 - 1 / 2 ^ j) := by
  simpa only [Nat.cast_one] using frac_le (a := 1) (b := 1) (c := 1) (j := j) (by simp)
    (by have := Nat.pow_le_pow_right two_pos h; omega) one_pos
theorem fifth {j} (h : 1 ≤ j) : (1 : ℝ≥0∞) / 5 ≤ 1 - 1 / 2 ^ j := one_mul (1 - 1 / 2 ^ j : ℝ≥0∞) ▸ fifth₁ h
theorem fifth₂ {j} (h : 1 ≤ j) : (1 : ℝ≥0∞) / 5 ≤ (1 - 1 / 2 ^ j) / 2 := by
  rw [div_eq_mul_inv (1 - _), mul_comm]
  simpa only [Nat.cast_one] using frac_le (a := 1) (b := 2) (c := 2⁻¹) (j := j) (by simp)
    (by have := Nat.pow_le_pow_right two_pos h; omega) two_pos
theorem fifth₄ : (1 : ℝ≥0∞) / 5 ≤ (2 ^ 2)⁻¹ * (1 - 1 / 2 ^ 70) := by
  simpa only [Nat.cast_one] using frac_le (a := 1) (b := 4) (c := (2 ^ 2)⁻¹) (j := 70) (by norm_num)
    (by norm_num) (by norm_num)
theorem four_fifths : (4 : ℝ≥0∞) / 5 ≤ 1 - 1 / 2 ^ 70 :=
  (frac_le (a := 4) (b := 1) (c := 1) (j := 70) (by simp) (by norm_num) one_pos).trans_eq (one_mul _)
theorem fifth_plain : (1 : ℝ≥0∞) / 5 ≤ 7 / 10 := by
  refine toReal_le (by finiteness) (by finiteness) ?_
  simp only [ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_one]; norm_num

end Sylvanite.Witness

namespace Sylvanite.Suites
open Witness Final
set_option maxRecDepth 8000

/-- A plain suite has none of the properties of `Verifiable`. -/
protected theorem _root_.Sylvanite.SuiteId.plainFails (s : SuiteId) (hv : s.verifiable = false) : VerifiableFails s.setting s.suite.finalize :=
  have e : (s.guesses : ℝ≥0∞)⁻¹ = 1 := by cases s <;> simp at hv ⊢
  ⟨s.shiftLost.fails (by rw [e]; exact fifth₁ (by decide)), s.links.fails (by rw [e, one_mul]; exact four_fifths) byteIn_len,
    ExactBroken.fails ((congrArg (ExactBroken · _) (weak_id s.setting)).mpr s.exactBroken) (by rw [e]; exact fifth₁ (by decide))⟩

protected theorem _root_.Sylvanite.SuiteId.simFails (s : SuiteId) (hv : s.verifiable) :
    FailsSim (weak s.setting (checkNothing (S := s.suite)) s.suite.finalize id) :=
  (s.simUnchecked hv).fails (fifth₂ (by decide))

/-- Clients that skip the test `y ^ l = 1`, where two values are hashed (V192, V192T). -/
protected theorem _root_.Sylvanite.SuiteId.noRootFails (s : SuiteId) (h : s.P.nGrp = 2) :
    FailsVerif (weak s.setting s.suite.checkKey Suite.finalizeNoRoot id) :=
  (s.noRootLost (by cases s <;> first | rfl | cases h)).fails (h ▸ fifth₄)

protected theorem _root_.Sylvanite.SuiteId.secureFails (s : SuiteId) : SecureFails s.setting :=
  ⟨fun κ => ⟨(s.unboundLost κ).fails (fifth le_rfl), (s.simUnbound κ).fails (fifth₂ le_rfl),
      fun g => (s.keyClauses.id κ g).fails (fifth (by decide))⟩,
    fun r => ⟨(s.replayLost r).fails (fifth (by decide)), (s.simReplay r).fails (fifth₂ (by decide))⟩,
    ⟨by cases s <;> first | exact (SuiteId.uncheckedLost _ rfl).fails (fifth (by decide)) | exact P192T_uncheckedLost.fails fifth_plain,
      s.keyClauses.proof.fails (fifth (by decide))⟩,
    fun g => (s.keyClauses.short g).fails (fifth (by decide)),
    fun g => (s.keyClauses.pin g).fails (fifth (by decide))⟩

/-- The fields of `SecureFails` hold for the real clients, with numbers in its range. -/
protected theorem _root_.Sylvanite.SuiteId.secureHolds (s : SuiteId) : ∃ k X, 20 ≤ k.b ∧ let Γ := (real s.setting).play s.D.good Rom
    Field.Priv Γ k ∧ Field.Sim Γ (real s.setting) X k ∧ Field.Key Γ k :=
  ⟨_, (unmap (fun S X => Field.Priv (S.play s.D.good Rom) _ ∧ Field.Sim (S.play s.D.good Rom) S X _ ∧
    Field.Key (S.play s.D.good Rom) _) (Field.of_secure (s.secure id))).imp fun _ h => ⟨by cases s <;> decide, h⟩⟩

/-- Clients that ignore the check value. -/
protected theorem _root_.Sylvanite.SuiteId.verifiableFails (s : SuiteId) : VerifiableFails s.setting finalizeNoCheck :=
  ⟨s.noCheckLost.fails (fifth₁ (by decide)), s.links_noCheck.fails four_fifths byteIn_len,
    s.exactNoCheck.fails (fifth₁ (by decide))⟩

protected theorem _root_.Sylvanite.SuiteId.verifiableHolds (s : SuiteId) (hv : s.verifiable) : ∃ k X, 93 ≤ k.b ∧ k.e = s.e ∧
    Verifiable ((real s.setting).play s.D.good Rom) (real s.setting) X k :=
  ⟨_, (unmap (fun S X => Verifiable (S.play s.D.good Rom) S X _) (s.verifiable' hv id)).imp
    fun _ h => ⟨by cases s <;> decide, rfl, h⟩⟩

protected theorem _root_.Sylvanite.SuiteId.triesWin (s : SuiteId) : TriesWin (real s.setting) (s.guesses : ℝ≥0∞)⁻¹ :=
  have ⟨_, _, _, _, h, e⟩ := s.covers
  triesWin s.facts s.small_clientsuites s.alive _ s.l_gt_one h (by rw [e])

/-- In verifiable suites the term `R / 2 ^ e` is attained up to a factor 4 (8 for batches), and the limit stops further
tries. -/
protected theorem _root_.Sylvanite.SuiteId.limit (s : SuiteId) (hv : s.verifiable) :
    LimitBinds (real s.setting) s.e (if s.P.nMain = 1 then 2 else 3) := by
  obtain ⟨k, _, hb, he, h⟩ := s.verifiableHolds hv
  refine he ▸ s.triesWin.binds ?_ (he ▸ ?_) hb h.verif <;>
    cases s <;> first | exact absurd hv (by decide) | decide +kernel

/-- Without the limit the field `Verif` fails in verifiable suites. -/
protected theorem _root_.Sylvanite.SuiteId.limitNeeded (s : SuiteId) (hv : s.verifiable) {k : Numbers} (hb : 93 ≤ k.b) (he : k.e = s.e) :
    ¬ Field.Verif { (real s.setting).play s.D.good Rom with
      verif := fun _ => (real s.setting).verifAdv ⊤ } k := by
  refine LimitBinds.needed (he ▸ s.limit hv) (he ▸ ?_) (he ▸ ?_) hb <;>
    cases s <;> first | exact absurd hv (by decide) | decide

end Sylvanite.Suites
