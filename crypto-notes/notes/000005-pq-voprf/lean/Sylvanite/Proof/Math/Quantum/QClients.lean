import Sylvanite.Proof.Math.Final.ClientSuites
import Sylvanite.Proof.Math.Final.Popriv1
import Sylvanite.Proof.Math.Quantum.ClaimKey
import Sylvanite.Proof.Math.Quantum.QNum
import Sylvanite.Spec.Final.QClaims
/-! The quantum client cores in closed form, with one count. -/
open ENNReal
namespace Sylvanite.Final
open Bridge Scheme Model Suites Quantum
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes}

noncomputable def qsimRest (T : ℕ) : ℝ≥0∞ := 35 * T ^ 2 / 2 ^ num(level) + (T : ℝ≥0∞) ^ 3 / 2 ^ num(digestBits - 14)
noncomputable def qcollRest (T : ℕ) : ℝ≥0∞ := (T : ℝ≥0∞) ^ 3 / 2 ^ num(digestBits - 14)

/-- The quantum cores of a suite, with `b` bits per session. -/
structure Setting.QClientCores (T : Setting C N) (b : ℕ) : Prop where
  lens : T.Lens
  costs : ∃ cF ≤ 32, T.sch.Costs T.sim (2 ^ 41) (2 ^ 9) (2 ^ 38) (2 ^ 9) cF 3
  main : 0 < P.nMain ∧ P.nMain ≤ 31
  cv : T.cvk ≤ 500
  sim : ∃ ε : ℕ → ℕ → ℕ → ℕ → ℝ≥0∞, (∀ M, T.sch.SimCore T.sim (T.qmodel M) ε) ∧
    ∀ qH qL qS qF U, qH + 2 ^ 10 * qL + 2 ^ 40 * qS + 2 ^ 8 * qF + 2 ^ 10 ≤ U →
      ε qH qL qS qF ≤ qS * (2 ^ b)⁻¹ + qsimRest U
  bind : ∀ M, T.sch.KeyCore (T.qmodel M) (fun _ _ => pure true) Claim.bindBound
  key : ∀ M, T.sch.KeyCore (T.qmodel M) (goodKey T.W T.Good) (Claim.keyBound T.cvk)

/-- The deviation core over independent oracles, with `e` bits per error. -/
def Setting.QDevBits (T : Setting C N) (e : ℕ) : Prop :=
  ∀ M, T.sch.DevCore T.sim (qrom (TR C N) M)
    fun lim qH _ _ qF => 513 / 512 * lim * (2 ^ e)⁻¹ + (qH + qF : ℕ) ^ 3 / 2 ^ num(digestBits - 14)

theorem bind_le {qH qL U : ℕ} (h : qH + 2 ^ 10 * qL + 9 ≤ U) :
    Claim.bindBound qH qL ≤ U ^ 3 / 2 ^ num(digestBits - 13) := by
  simp only [Claim.bindBound, div_eq_mul_inv, inv_two_pow num(digestBits - 13) 13 rfl]
  calc _ ≤ 9 * (U : ℝ≥0∞) ^ 3 * kap := by unfold kap; gcongr
    _ = U ^ 3 * (9 * kap) := by ring
    _ ≤ _ := by gcongr; norm_num

theorem half_le (U : ℕ) : (U : ℝ≥0∞) ^ 3 / 2 ^ num(digestBits - 13) ≤ U ^ 3 / 2 ^ num(digestBits - 14) := by gcongr <;> norm_num

variable {M : Reg Bytes}

theorem callsAt {I RG α} {A : (Qrom M).Adv (Cli I) RG α} {n} (h : AtClients A n) :
    Calls A Cli.wLoad n.load ∧ Calls A Cli.wStart n.start ∧ Calls A Cli.wFinish n.finish :=
  ⟨h.load.mono_weight fun q => by cases q <;> simp [Cli.shape, Cli.wLoad],
    h.start.mono_weight fun q => by cases q <;> simp [Cli.shape, Cli.wStart],
    h.finish.mono_weight fun q => by cases q <;> simp [Cli.shape, Cli.wFinish]⟩

theorem envAt {Leak α} {A : Env (Qrom M) Leak α} {n} (h : AtClients A n) :
    EnvBound A n.hash n.load n.start n.finish := ⟨h.hash, (callsAt h).1, (callsAt h).2.1, (callsAt h).2.2⟩

namespace Setting.QClientCores
variable {T : Setting C N} {k : Numbers} (h : T.QClientCores k.b)
include h

variable (M) in
theorem closed_of {good εk fk} (c : T.sch.KeyCore (T.qmodel M) good εk)
    (bk : ∀ qH qL U, qH + 2 ^ 10 * qL ≤ U → εk qH qL ≤ fk U) :
    Closed (Qrom M) T.β.lower T.sch T.sim good (2 ^ 10) (2 ^ 40) (2 ^ 8) (2 ^ 14) (2 ^ k.b)⁻¹
      (fun U => qsimRest (U + 2 ^ 10)) fk := by
  obtain ⟨cF, hF, hC⟩ := h.costs
  obtain ⟨ε, hs, hε⟩ := h.sim
  have := h.main.2
  exact ⟨⟨askStr, askStr_lower T.β, askStr_qbound⟩, T.Ok, _, _, _, _, ε, εk,
    .of (T.qpointwise M) (fun _ o => keyLaws T.plain_attempts o) (fun _ _ => honestLaws h.lens)
      (fun H _ => clientSim_width _ _ H) (clientSim_few _ _) hC (hs M) c,
    by norm_num, by norm_num, show cF + P.nMain * 3 ≤ _ by omega,
    show P.nMain * (2 ^ 9 + 3) ≤ _ by omega, fun _ _ _ _ _ hU => hε _ _ _ _ _ (by omega), bk⟩

variable (M) in
theorem closed : Closed (Qrom M) T.β.lower T.sch T.sim (fun _ _ => pure true) (2 ^ 10) (2 ^ 40) (2 ^ 8)
    (2 ^ 14) (2 ^ k.b)⁻¹ (fun U => qsimRest (U + 2 ^ 10)) fun U => qcollRest (U + 2 ^ 10) :=
  h.closed_of M (h.bind M) fun _ _ _ hU => (bind_le (by omega)).trans (half_le _)

end Setting.QClientCores
end Sylvanite.Final
