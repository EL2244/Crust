import Sylvanite.Proof.Math.SuiteFacts
import Sylvanite.Witness.Par
import Meta.Num
import Sylvanite.Witness.NizkServerGame
import Sylvanite.Witness.ServerSuites
import Sylvanite.Witness.ClientSuites
import Sylvanite.Witness.NizkClientControl
/-!
In every suite a forger passes a client verifier that lacks one check, under every key and for every ciphertext, while
the real verifier refuses ciphertexts without a witness. In P192T, against servers that run one of the three weakened
verifiers, the key-recovery attack of Witness/OmuNoProof.lean, completed with forged proofs, makes one key, a bounded
number of requests and hash calls, and wins the one-more game with probability at least 1 - 2^-49. That its running
time is small, and that it fails against the real server, is read, not proved.
-/
open ENNReal
namespace Sylvanite.Witness.Cheat
open Final Final.Model Suites Bridge Nizk Consts _root_.Sylvanite.Witness.Live
set_option maxRecDepth 8000
variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P}

variable (C c k) in
/-- The three weakened verifiers accept forged proofs. The real one accepts a statement without a witness with
probability at most `2^-120` (`ClientSound`). -/
structure ClientForged : Prop where
  final : ForgesAll (S := C.full c k) (clNoFinal C c) (Sendable (C.clCodec c) c.l c.logN)
    (forgeFinal C c) (2 ^ 189)⁻¹
  root : ForgesAll (S := C.full c k) (clNoRoot C c) (Sendable (C.clCodec c) c.l c.logN)
    (forgeRoot C c) (2 ^ 189)⁻¹
  z : ForgesAll (S := C.full c k) (clNoZ C c) (SendableWide C) (forgeZ C c) (2 ^ 189)⁻¹
  real : ClientSound (C.full c k)

theorem forgers_cost (h : 2 * 2 ^ c.logN + 2 * (c.μ + 3) + 2 ^ 32 + 1 ≤ 2 ^ 33 - 2) :
    (∀ key st, (forgeFinal C c key st).QBound (2 ^ 33 - 2)) ∧
    (∀ key st, (forgeRoot C c key st).QBound (2 ^ 33 - 2)) ∧
    ∀ key st, (forgeZ C c key st).QBound (2 ^ 33 - 2) := by
  classical
  exact ⟨fun _ _ => (qbound_forger _).mono h, fun _ _ => (qbound_forger _).mono h,
    fun _ _ => (qbound_forger _).mono h⟩

theorem clientForged (ok : c.Ok) (s : Small c) (hN : P.NoWrap) {ext}
    (hx : (c.sys C.hashes).Extracts (fun st K w => w.Short K st.h st.ct) ext epsExt) {a : ℤ}
    (ha : Neg.coeff P.t 0 = a) (y) (h : 2 * 2 ^ c.logN + 2 * (c.μ + 3) + 2 ^ 32 + 1 ≤ 2 ^ 33 - 2 ∧
      c.cv ≤ 2 ^ 64 ∧ 0 < P.G ∧ 0 < P.m ∧ (P.CL * P.B + P.L * P.W : ℤ) <
        P.L * |((a : ZMod P.q) * P.decompress P.dv y).valMinAbs|) : ClientForged C c k :=
  have q := forgers_cost (C := C) h.1
  ⟨forgesAll (forges_final ok s) q.1, forgesAll (forges_root ok s) q.2.1,
    forgesAll (forges_z ok s) q.2.2, refuses (S := C.full c k) ok.costs h.2.1 hx,
    _, fun _ hK => spike_false hN h.2.2.1 h.2.2.2.1 ha h.2.2.2.2 hK⟩

/-- The forger that sends the probes `A` with proofs from `G` makes one key, `e` requests and at most
`2^65 e + 67 (e + 1)` hash calls, and wins against servers that run `V` with probability at least
`1 - 2^-49`. -/
def ProbesPass (T : Setting C (proofs C.hashes c k)) {ok} (φ : Format C (proofs C.hashes c k) ok)
    (V : ClVerifier C c) (G : ClForger C c) (A : Probe P) (e : ℕ) (t : Final.Bytes)
    (xs : List Final.Bytes) : Prop :=
  let S := withParties T (serverWith T φ.dec V)
  let B := dressed S Rom t (attachB T φ.enc G t) (probeReqs A) (forge T.W A T.β t) xs
  AtServers B (oneKey (e * 2 ^ 65 + (e + 1) * 67) e) ∧ 1 - 1 / 2 ^ 49 ≤ S.omuAdv B

theorem probesPass {T : Setting C (proofs C.hashes c k)} {ok} (φ : Format C (proofs C.hashes c k) ok)
    {V G} (hG : ForgesAll (S := C.full c k) V ok G (2 ^ 189)⁻¹)
    (hw : ∀ q, Fintype.card (T.β.I q) ≤ 2 ^ 32)
    (hc : ∀ s, (T.sch.keyGen s).QBound (2 ^ 41)) {A : Probe P} {e t xs}
    (he : P.n * P.N * (2 * A.M) = e) (hs : e ≤ 2 ^ 22) (hl : xs.length = e + 1)
    (h₀ : 1 - 1 / 2 ^ 50 ≤ (withParties T (noProof T.W)).omuAdv
      (Prober.prober (withParties T (noProof T.W)) Rom t (probeReqs A) (forge T.W A T.β t) xs)) :
    ProbesPass T φ V G A e t xs := by
  have l : (probeReqs A).length = e := by simp [probeReqs, flat3, mul_assoc, ← he]
  have at' := dressed_at (t := t) (S := withParties T (serverWith T φ.dec V)) (rs := probeReqs A)
    (xs := xs) (attachB_cost (enc := φ.enc) hw hG.cost t) (forge_cost T.W A T.fits T.E t)
  rw [l, hl] at at'
  refine ⟨at', le_trans (tsub_le_tsub_left ?_ _) (forged_ge φ hG hc A h₀)⟩
  rw [l]
  refine (add_le_add le_rfl (mul_le_mul' (Nat.cast_le.2 hs) le_rfl)).trans ?_
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp; norm_num

variable {t : Final.Bytes} {xs : List Final.Bytes}

protected theorem _root_.Sylvanite.SuiteId.clientForged (s : SuiteId) : ClientForged s.C s.cl s.key :=
  clientForged s.clOk ⟨by cases s <;> decide +kernel, by cases s <;> decide +kernel, by cases s <;> decide +kernel,
    _, _, _, by cases s <;> norm_num, s.numA⟩ s.noWrap (s.clExtracts _) rfl
    ⟨match s with | .P192T => num(far_P192T) | .V192 => num(far_V192) | .V192T => num(far_V192T) | .B192 => num(far_B192), by cases s <;> decide +kernel⟩
    (by cases s <;> (erw [coeff_ofList]; decide +kernel))

/-- The server omits the last sumcheck equation. -/
theorem P192T_noFinal_won (h : Allowed 0 true t []) (hn : xs.Nodup) (hl : xs.length = num(probes_P192T + 1))
    (hx : ∀ x ∈ xs, x.length < 65535) :
    ProbesPass SuiteId.P192T.setting (usual SuiteId.P192T.setting rfl P192T_fits P192T_proofFits SuiteId.P192T.small)
      (clNoFinal consts_P192T cl_P192T) (forgeFinal consts_P192T cl_P192T) probe_P192T num(probes_P192T) t xs := by
  refine probesPass _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact SuiteId.P192T.clientForged.final
  · exact SuiteId.P192T.small_clientsuites.card
  · exact SuiteId.P192T.costs.keyGen
  · decide +kernel
  · norm_num
  · exact hl
  · exact P192T_noProof_won h hn hl hx

/-- The server omits the comparison of the root. -/
theorem P192T_noRoot_won (h : Allowed 0 true t []) (hn : xs.Nodup) (hl : xs.length = num(probes_P192T + 1))
    (hx : ∀ x ∈ xs, x.length < 65535) :
    ProbesPass SuiteId.P192T.setting (usual SuiteId.P192T.setting rfl P192T_fits P192T_proofFits SuiteId.P192T.small)
      (clNoRoot consts_P192T cl_P192T) (forgeRoot consts_P192T cl_P192T) probe_P192T num(probes_P192T) t xs := by
  refine probesPass _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact SuiteId.P192T.clientForged.root
  · exact SuiteId.P192T.small_clientsuites.card
  · exact SuiteId.P192T.costs.keyGen
  · decide +kernel
  · norm_num
  · exact hl
  · exact P192T_noProof_won h hn hl hx

/-- The server takes `z` at full width and does not test it. -/
theorem P192T_noZ_won (h : Allowed 0 true t []) (hn : xs.Nodup) (hl : xs.length = num(probes_P192T + 1))
    (hx : ∀ x ∈ xs, x.length < 65535) :
    ProbesPass SuiteId.P192T.setting (wide P192T_fits P192T_proofFits SuiteId.P192T.small (by decide +kernel))
      (clNoZ consts_P192T cl_P192T) (forgeZ consts_P192T cl_P192T) probe_P192T num(probes_P192T) t xs := by
  refine probesPass _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact SuiteId.P192T.clientForged.z
  · exact SuiteId.P192T.small_clientsuites.card
  · exact SuiteId.P192T.costs.keyGen
  · decide +kernel
  · norm_num
  · exact hl
  · exact P192T_noProof_won h hn hl hx

end Sylvanite.Witness.Cheat
