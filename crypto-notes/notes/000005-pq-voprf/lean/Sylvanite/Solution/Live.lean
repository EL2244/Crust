import Sylvanite.Spec.Suite
import Sylvanite.Spec.Claims.Rom
import Sylvanite.Spec.Claims.Quantum
import Sylvanite.Spec.Final.QCorrect
import Sylvanite.Spec.Final.QDefined
import Sylvanite.Spec.Code.Final.Defined
import Sylvanite.Spec.Traced.Final.DefinedDefs
import Sylvanite.Spec.Traced.Final.QRedClaims
import Sylvanite.Proof.Headline
import Sylvanite.Proof.HeadlineDefinedTrace
import Sylvanite.Proof.HeadlineQLive
import Sylvanite.Proof.HeadlineQLists
import Sylvanite.Proof.HeadlineQTraced
import Sylvanite.Proof.Impl.Final.Live
import Sylvanite.Proof.Math.Protocol.ByteTheorems
/-!
Honest parties succeed. `q` counts the hash calls of the party that chooses tags, inputs or keys, and `T` bounds these
together with the calls of the honest parties.

Conditions and limits.
- Tags and inputs are admissible (`Allowed`). The part for any hash function and the ideal worlds are about the
  specification, the rest about api.rs.
- In the server games the failures of Key, Value, Session and Start are bounded. Refusals of Eval, Check, Finish and Upkeep
  are not.
- The outputs of sessions under a short key are covered for generated keys only (`correct`).
- In the QROM the probability of a refused tag is multiplied by the square of the number of queries. This term limits the
  bounds for P192T (SOUNDNESS.md, "Where the bounds end").
-/
namespace Sylvanite.Claim
open Final Model Scheme Quantum Seeding Bridge QPrf Impl Impl.Code ENNReal
set_option maxRecDepth 8000

open Headline

/-- For every hash function, if KeyGen and Blind return and direct evaluation is defined on the inputs, then the key
validates and an honest session gives the outputs of direct evaluation. In the ROM and the QROM, on admissible tags and
inputs that an adversary chooses, three events have small probability: an honest run fails or gives other outputs; Blind
fails under a key that the code accepts; a call for a key, a value or a session fails in the server games, with or without
traces. Twice the last bound is added to that of POPRIV1 when each output is returned on its own, and in the ideal world of
POPRF the last bound grows by the bound on the distance between the two worlds.
About: model, source. Model: any hash, ROM, QROM. -/
theorem live (s : SuiteId) : let S := s.row
    -- any hash function, the specification with typed hash calls
    (∀ H seed i sk, (S.seeded.keyGen seed).val H = some (some (i, sk)) → ∀ tag inputs rnd req st,
      (S.seeded.blind ⟨sk.kid, sk.full⟩ tag inputs rnd).val H = some (some (req, st)) →
      (∀ j, (S.seeded.lift (S.typed.direct sk tag (inputs j))).val H ≠ some none) →
      (S.seeded.lift (S.typed.checkKey sk.pk sk.π)).val H = some (some ⟨sk.kid, sk.full⟩) ∧
      ∃ resp out, (S.seeded.lift (S.typed.evaluate sk tag req)).val H = some (some resp) ∧
        (S.seeded.lift (S.typed.finalize st resp)).val H = some (some out) ∧
        ∀ j, (S.seeded.lift (S.typed.direct sk tag (inputs j))).val H = some (some (out j))) ∧
    -- random oracle: an honest run
    (∀ twice (h : ∀ O, Hashing O) A q T, (∀ seed pk, (A seed pk).QBound q) → q + 2 ^ 42 ≤ T →
      (mean fun O => ((S.api twice (h O)).honest S.Allowed A).eval O false) ≤ s.runFails q T) ∧
    -- Blind under any key that loads
    (∀ twice (h : ∀ O, Hashing O) A q T, A.QBound q → q + 2 ^ 40 ≤ T →
      (mean fun O => ((S.api twice (h O)).blinds S.Allowed A).eval O false) ≤ s.blindFails q T) ∧
    -- calls in the server games; with traces
    Code.Defined S.D S.rust.id S.plain S.blindBits S.tagBits ∧
    (∀ [Leak.Dict] cx, S.Loads cx → Code.DefinedT S.D cx S.lo S.hi (2 ^ 20) S.traced S.blindBits S.tagBits) ∧
    -- quantum random oracle
    ∀ M : Reg Bytes, let ok := S.Allowed
    (∀ twice (h : ∀ O, Hashing O), let api O := Code.api S.D S.rust.id twice (h O)
      -- correctness
      (∀ (A : _ → _ → (Qrom M).Prog _) (q T : ℕ), (∀ seed key, Asks (A seed key) q) → q + 2 ^ 42 ≤ T →
        mean (fun O => (qfixed O M).run ((api O).honestIn (M := qfixed O M) ok A) false) ≤ 1 / 2 ^ s.q.wrongBits +
          1 / 2 ^ S.blindBits + 9 * (q + 2 ^ 11 : ℕ) ^ 2 / 2 ^ S.tagBits + T / 2 ^ num(digestBits / 2 - 9) + T ^ 3 / 2 ^ num(digestBits - 4)) ∧
      -- liveness
      (∀ (A : (Qrom M).Prog _) (q T : ℕ), Asks A q → q + 2 ^ 41 ≤ T →
        mean (fun O => (qfixed O M).run ((api O).blindsIn (M := qfixed O M) ok A) false) ≤
          1 / 2 ^ S.blindBits + 9 * (q + 2 ^ 11 : ℕ) ^ 2 / 2 ^ S.tagBits + T / 2 ^ num(digestBits / 2 - 9)) ∧
      -- failures in the server games
      S.D.QDefined (S.qgame twice h M) noAttempt S.plain 12 S.blindBits S.tagBits) ∧
    -- failures in the server games, with traces
    (∀ [Leak.Dict] cx, S.Loads cx → QDefinedT S.D cx S.lo S.hi (2 ^ 20) S.qtraced S.blindBits S.tagBits 12 M) ∧
    -- failures in the ideal worlds of the simulators of `qprf` and, with traces, of `traced`
    ∃ tags : TS.Tags s.q.T, ∀ pk p π κ₁ κ₂ κ₃, let U := s.q.thin pk; let G := s.q.T
      U.Refuses G π κ₁ κ₂ (.plain G) S.qspec S.plain id Count.heard id
        (fun A => G.restS (upA G.β.lower askStr (seeing (Srv.relabel noAttempt) A)))
        (U.simulator (M := M) (K := ℕ) G π noAttempt tags p κ₃)
        (fun n => qfailBound S.blindBits S.tagBits n (n.tags S.P.nMain)) ∧
      ∀ [Leak.Dict] cx, S.Loads cx → ∀ m, let c := 2 ^ 20; let E := completeIn cx S.P S.lo S.hi c m
        U.Refuses G π κ₁ κ₂ s.q.makerL (S.D.specL.addLeak E) S.qtraced (·.told c) (Count.heardAt c) (toldFirst E)
          (QPrfL.prfOn S.shows G) (fun u a => (QPrfL.simulatorT (K := ℕ) S.shows G U π tags p κ₃ u a).addLeak E)
          (qfailShown S.blindBits S.tagBits S.P.nMain) := by
  have run {P C N} {D : @Data P C N} {id} (p : Code.Plays D id) (twice) (h : ∀ O, Hashing O) (ok A) :
      (mean fun O => ((Code.api D id twice (h O)).honest ok A).eval O false) =
        Rom.run (Model.hon (D.spec.honest ok A)) false := by
    simp only [fun O => (p twice O (h O)).2.2.1]; exact Code.lintegral_rom _
  have blind {P C N} {D : @Data P C N} {id} (p : Code.Plays D id) (twice) (h : ∀ O, Hashing O) (ok A) :
      (mean fun O => ((Code.api D id twice (h O)).blinds ok A).eval O false) =
        Rom.run (Model.hon (D.spec.blinds ok A)) false := by
    simp only [fun O => (p twice O (h O)).2.2.2]; exact Code.lintegral_rom _
  have q : s.qblindBits = s.row.blindBits := by cases s <;> rfl
  exact ⟨fun _ _ _ _ k _ _ _ _ _ b d => s.correct k b d,
    fun t h _ _ _ a b => (run s.apiSecure.1 t h ..).trans_le (s.apiLive a b),
    fun t h _ _ _ a b => (blind s.apiSecure.1 t h ..).trans_le (s.returns a b),
    s.apiDefined.2, fun [_] _ e => s.defined_traced e,
    fun M => ⟨fun twice h => ⟨fun _ _ _ a b => q ▸ s.q_correctness_code twice h a b, fun _ _ _ a b => q ▸ s.q_liveness_code twice h a b,
      q ▸ s.q_defined M twice h⟩, fun [_] _ e => s.q_defined_traced e M, s.tags, fun pk p π κ₁ κ₂ κ₃ =>
      ⟨fun A n r u e a V hA hr hu he ha hV =>
        have g := ((s.q_code_prf_red pk p π M κ₁ κ₂ κ₃ false Hashing.oracle).1.2 _ n r u e a V (within_failing hA)
          (aims_failing s.row.qspec _ hr) hu he ha hV).2
        ⟨ideal_le (q ▸ (s.q_defined M false Hashing.oracle).real A n V hA (Nat.le_of_add_right_le hV)) g.1, g.2⟩,
      fun [_] _ x m A n r u e a V hA hr hu he ha hV =>
        have g := ((s.q_final_stop x pk p π M κ₁ κ₂ κ₃ m).1.2 _ n r u e a V (within_failing hA)
          (aims_failing (s.row.D.specL.addLeak _) _ hr) hu he ha hV).2
        ⟨ideal_le ((s.q_defined_traced x M m).real A n 0 V hA (Nat.le_of_add_right_le hV)) g.1, g.2⟩⟩⟩⟩

end Sylvanite.Claim
