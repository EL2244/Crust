import Sylvanite.Witness.ClientModels
import Sylvanite.Solution.Rom
import Sylvanite.Solution.Qrom
import Sylvanite.Solution.Traces
import Sylvanite.Solution.Keccak
import Sylvanite.Solution.Code
/-!
The client parts of the claims are the fields that Witness/ClientModels.lean and Witness/ClientPerm.lean refute for weakened
clients. Their premises on contexts, traces and hash layers are met, and their bounds are small at large counts.
-/
open ENNReal
namespace Sylvanite.Witness.Models
open Final Final.Scheme Final.Model Bridge Quantum Claim Impl Impl.Code
set_option maxRecDepth 8000

theorem div_le {x : ℝ≥0∞} (m : ℕ) : (1 + x) / m ≤ (m : ℝ≥0∞)⁻¹ + x := by
  rcases m with _ | m
  · simp
  · rw [ENNReal.add_div, one_div]
    exact add_le_add le_rfl (ENNReal.div_le_of_le_mul (le_mul_of_one_le_right' (by simp)))

/-- The finer bounds on linking give the field `Unlink`. -/
theorem of_tight {M L} {Γ : Play M L} {o c k} (h : UnlinkTight Γ (fun A n _ => Within A (fun _ => []) Unlink.calls n) o c k 0) :
    Unlink Γ o c (fun q _ T => k.client q T) fun R => o * (R * (257 / 256 / 2 ^ k.e)) := fun R m D l A n T a b w =>
  (h R m D l A n 0 T a b (le_trans (by omega) w)).trans (by
    rw [Pi.zero_apply, add_zero, ← add_assoc]; exact add_le_add (div_le m) le_rfl)
theorem of_qtight {M L} {Γ : Play M L} {o c w k} (h : QUnlinkTight Γ (Within · (fun _ => []) Unlink.calls) (·.told c) o w k 0) :
    Unlink Γ o c (qcost k c w) fun R => o * k.qtries R := fun R m D l A n T a b v =>
  (h R m D l A n T a b (le_trans (Nat.le_add_right ..) v)).trans (by rw [add_zero, ← add_assoc]; exact add_le_add (div_le m) le_rfl)

variable (s : SuiteId)

theorem loads : ∃ cx, s.row.Loads cx := (@(correct s).1 (fun _ => 0) (Hashing.oracle _)).1

/-- The claim `priv` gives these fields, over the hash layer that asks the oracle. -/
theorem priv_fields (twice) : let S := s.row; let Γ := S.game twice Hashing.oracle; let ε := fun q _ T => S.client q T
    Priv Γ 0 ε ∧ Sim Γ (fun l A => (S.spec.simulated S.sim false).withClients l A true) 0 ε ∧ Key Γ 0 ε := by
  have ⟨_, a, b, _, c, _⟩ := priv s twice Hashing.oracle
  simp only [Priv, Sim, Key, Count.told, zero_mul, add_zero]
  exact ⟨b, a, c⟩

/-- The claim `ver` gives these fields for verifiable suites, over the same hash layer. -/
theorem ver_fields (v : s.row.verifiable) (twice) : let S := s.row; let Γ := S.game twice Hashing.oracle
    let ε := fun q _ T => S.client q T; let δ := fun R : ℕ => (R : ℝ≥0∞) / 2 ^ S.e
    Verif Γ 0 ε δ ∧ Uniq Γ 0 ε δ ∧ Exact Γ (fun l A => (S.spec.simulated S.sim true).withClients l A true) 0 ε δ ∧
    Popriv2 Γ 0 ε δ ∧ Batch Γ 0 ε δ ∧ Unlink Γ S.P.nMain 0 ε δ ∧ UnlinkRom Γ S.P.nMain 0 S.plain := by
  have h := ver s v twice Hashing.oracle
  simp only [Verif, Uniq, Exact, Popriv2, Batch, Unlink, UnlinkRom, UnlinkTight, Count.told, zero_mul, add_zero, Pi.zero_apply]
  exact ⟨fun R => (h R).1, fun R => (h R).2.1, fun R => (h R).2.2.1, fun R => (h R).2.2.2.1, fun R => (h R).2.2.2.2.1,
    fun R m D l A n T a b => ((h R).2.2.2.2.2.1 m D l A n T a b).1,
    fun R m D l A n _ T a b => ((h R).2.2.2.2.2.1 m D l A n T a b).2⟩

/-- The claim `qpriv` gives the forms without traces; those of verifiability for verifiable suites. -/
theorem qpriv_fields (twice W) : let S := s.row; let Γ := S.qgame twice Hashing.oracle W
    QPrivateAt 0 Γ S.qspec S.qclients S.plain 12 ∧
    (S.verifiable → QVerifiableAt 0 Γ S.qspec S.qclients S.plain 12 ∧ UnlinkQrom Γ S.P.nMain 0 12 S.plain) :=
  have ⟨l, p, a, b, c, v, _⟩ := qpriv s twice Hashing.oracle W
  ⟨qprivate_at ⟨fun H => have l := l H; ⟨l.1, l.2.1, l.2.2.1, l.2.2.2.1⟩, p, a, b, c⟩, fun h => ⟨qverifiable_at (v h).1, (v h).2⟩⟩

/-- The forms for target clients hold at a context that loads, with the traces of sponge.rs. -/
theorem crowd_met (W) : let S := s.row; letI := Leak.Dict.sponge; ∃ cx, S.Loads cx ∧
    CrowdT S.D cx S.lo S.hi (2 ^ 20) S.traced False ∧ QCrowdT S.D cx S.lo S.hi (2 ^ 20) S.qtraced (S.verifiable = true) 12 W ∧
    (S.verifiable → CrowdT S.D cx S.lo S.hi (2 ^ 20) S.traced S.verifiable ∧ CrowdUnlinkT S.D cx S.lo S.hi (2 ^ 20) S.traced ∧
      CrowdUnlinkQ S.D cx S.lo S.hi (2 ^ 20) S.qtraced 12 W) :=
  letI := Leak.Dict.sponge
  have ⟨cx, e⟩ := loads s
  have q := (qpriv s false Hashing.oracle W).2.2.2.2.2.2 cx e
  ⟨cx, e, (priv s false Hashing.oracle).2.2.2.2.2 cx e, q.1, fun v =>
    have h := (ver s v false Hashing.oracle 0).2.2.2.2.2.2 cx e
    ⟨h.1, h.2, q.2 v⟩⟩

/-- The mean over functions in the games for target clients is the game of the specification among other clients, with a lazy or
quantum oracle. -/
theorem crowd_mean {L} {F : _ → Scheme Final.Bytes (RB Final.Bytes Block) L} {S T : Scheme _ _ L} (ρ : ∀ O, Nonempty ((F O).Refines S O))
    (τ : ∀ O, Nonempty (T.Refines S O)) (good W) :
    (Play.avg mean fun O => ((F O).play good ((fixed O).among (F O))).on (M := Rom.among S) (·)) = S.play good (Rom.among S) ∧
    (Play.avg mean fun O => ((F O).play good ((qfixed O W).among (F O))).on (M := (Qrom W).among S) (·)) =
      S.play good ((Qrom W).among S) :=
  ⟨(among_family (M := Rom) mean (PMF.pure ()) (fun O => (fixed O).step) (fun _ => Fixed.fixed) ρ τ good).trans
      ((congrArg (Play.on · _) (playMean_eq ρ good)).trans (play_of_exact (fun _ => among_avg Pointwise.rom τ) S good).symm),
    (among_family (M := Qrom W) mean (qfixed default W).init (fun O => (qfixed O W).step)
      (fun O => (Fixed.fixed (H := O)).extend _ _ _) ρ τ good).trans
      ((congrArg (Play.on · _) (qplayMean_eq ρ good W)).trans (play_of_exact (fun _ => among_avg (qpointwise W) τ) S good).symm)⟩

/-- The premises of `crowd_mean` hold for the API with its traces. -/
theorem crowd_refines [Leak.Dict] {cx} (e : s.row.Loads cx) (m) :
    let S := s.D.specL.addLeak (completeIn cx s.P s.row.lo s.row.hi (2 ^ 20) m)
    (∀ O, Nonempty ((tracedIn cx.s.id m s.D.specL O).Refines S O)) ∧ ∃ T, ∀ O, Nonempty (Scheme.Refines T S O) :=
  ⟨s.tracedRefines e m, _, s.others.ref (completesIn ..)⟩

set_option exponentiation.threshold 600 in
/-- With `2 ^ 60` sessions and traces the bound is at most `2 ^ -31` at `2 ^ 160` classical calls, and at most `2 ^ -26` at
`2 ^ 85` queries and `2 ^ 101` calls in the QROM. In verifiable suites `2 ^ 20` rejections add at most `(513 / 512) 2 ^ -19`
in the QROM. -/
theorem values : s.traced.client (2 ^ 60) (2 ^ 160) ≤ 1 / 2 ^ 31 ∧
    s.qtraced.qsessions (2 ^ 60) (2 ^ 85) (2 ^ 101) ≤ 1 / 2 ^ 26 ∧
    (s.verifiable → s.qtraced.qtries (2 ^ 20) ≤ 513 / 512 / 2 ^ 19) := by
  unfold Final.Numbers.client Final.Numbers.qsessions Final.Numbers.qtries
  refine ⟨?_, ?_, fun v => ?_⟩ <;> refine toReal_le (by finiteness) (by finiteness) ?_ <;>
    simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow,
      ENNReal.toReal_natCast, ENNReal.toReal_ofNat, ENNReal.toReal_one] <;>
    cases s <;> first | (cases v; done) | norm_num [SuiteId.e]

end Sylvanite.Witness.Models
