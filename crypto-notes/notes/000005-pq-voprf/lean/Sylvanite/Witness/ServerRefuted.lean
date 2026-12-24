import Sylvanite.Spec.Suite
import Sylvanite.Witness.Par
import Meta.Num
import Sylvanite.Witness.ServerRefute
import Sylvanite.Witness.Misses
import Sylvanite.Witness.PaidAttackers
import Sylvanite.Witness.PaidZero
import Sylvanite.Witness.ClientSuites
import Sylvanite.Witness.NoField
import Sylvanite.Witness.CountOnceSuites
import Sylvanite.Witness.Pop1Suites
import Sylvanite.Witness.StuckLiveSuites
import Sylvanite.Witness.GuessLiveSuites
import Sylvanite.Proof.Math.Final.FinalSuites
/-!
The bounds on forgery and POPRF, with their reductions and numbers, are false when the game counts
wrongly, and the bound on POPRIV1, which has no assumption term, is false for a changed client (`not_*`).
For a bound with assumption terms, a negation at a changed party would say little, since an attacker
without a time bound can detect any change and then solve the hard problem; so a named attacker is
shown to beat the changed scheme and not the real one (`sep_*`). For the real suites, the assumption
terms are zero for honest clients; for attackers without a time bound they are near 1 once multiplied
by the loss `K`.
-/
open ENNReal
namespace Sylvanite.Witness.Counts
open Final Final.Model Final.Scheme Bridge Suites Live
set_option maxRecDepth 8000
variable {good : Bytes → Bytes → Comp Bytes (RB Bytes Block) Bool} {Y : Simulator Rom Rom ℕ}

theorem allowed_many {n tg} (t : Bytes) (ht : t.length < 65535 ∧ (tg = false → t = [])) :
    Allowed n tg t (manyInputs n) := ⟨ht.1, ht.2, by simp [manyInputs], by simp [manyInputs]⟩

theorem allowed_rep {n tg} (x : Bytes) (hx : x.length < 65535) : Allowed n tg [] (List.replicate n x) :=
  ⟨by simp, fun _ => rfl, by simp, fun y m => List.eq_of_mem_replicate m ▸ hx⟩

theorem stuck_num : (1 / (8 : ℕ) + 1 / 2 : ℝ≥0∞) ≤ 1 - ((8 : ℕ) : ℝ≥0∞) ^ 2 * (1 / 2 ^ 10) := by
  refine ENNReal.le_sub_of_add_le_right (by finiteness) ?_
  rw [← toReal_le_toReal (by finiteness) (by finiteness)]
  repeat rw [toReal_add (by finiteness) (by finiteness)]
  simp; norm_num

theorem length_probeReqs {P : Params} (A : Probe P) : (probeReqs A).length = P.n * P.N * (2 * A.M) := by
  simp [probeReqs, flat3, mul_assoc]

theorem client_noTag {Q R Leak} (S : Scheme Q R Leak) (M t t' xs k) :
    Omu.client (Omu.noTag S t) M t t' [xs] k = Omu.client S M t t' [xs] k := by
  have : ∀ ck, Omu.requests (Omu.noTag S t) M ck t [xs] = Omu.requests S M ck t [xs] := fun ck => by
    simp only [Omu.requests]
    congr 1; funext ⟨_, o⟩; rcases o with _ | ⟨_, _⟩; · rfl
    dsimp only; congr 1
  simp only [Omu.client]
  congr 1; funext ⟨_, o⟩; rcases o with _ | ⟨_, _⟩; · rfl
  dsimp only; congr 1; funext ⟨_, o⟩; cases o; · rfl
  dsimp only; exact congrArg (· >>= _) (this _)

theorem mapLeak_self {Q R Leak} (S : Scheme Q R Leak) : S.mapLeak id = S := by
  cases S; simp [Scheme.mapLeak]

/-! ### The suites -/

protected theorem _root_.Sylvanite.SuiteId.ready (s : SuiteId) : Ready s.setting s.numbers where
  card := s.small_clientsuites.card
  costs := s.clientCores.costs
  main := s.clientCores.main
  loss := Nat.cast_le (α := ℝ≥0∞) (n := 35).2 (by cases s <;> decide +kernel)
  bits := by cases s <;> decide +kernel

protected theorem _root_.Sylvanite.SuiteId.omuZero (s : SuiteId) {A} (h : Misses (Parses s.D) s.P.nMain A) :
    assumed (against (setup₀ s.D) ((red₀ s.D).omu 1 A)) = 0 :=
  misses_zero s.D s.codec_ok.tag s.serverCores.eta h

/-- A forger that does nothing, and an honest client, make all assumption terms zero. -/
protected theorem _root_.Sylvanite.SuiteId.zero_pure (s : SuiteId) (t) :
    assumed (against (setup₀ s.D) ((red₀ s.D).omu 1 (pure (0, t, [])))) = 0 :=
  s.omuZero (misses_pure _ _)
protected theorem _root_.Sylvanite.SuiteId.zero_client (s : SuiteId) (t xs) : assumed (against (setup₀ s.D) ((red₀ s.D).omu 1
    (Omu.client (spec s.setting) Rom t t [xs] s.P.nMain))) = 0 :=
  s.omuZero (misses_client le_rfl _)

/-- A request is credited with one output less than it gives. -/
protected theorem _root_.Sylvanite.SuiteId.not_omu_lessOne (s : SuiteId) : let S := Omu.lessOne (spec s.setting)
    ¬ OmuBound (S.play good Rom) S (setup₀ s.D) (red₀ s.D) s.numbers := fun b =>
  have c := s.ready.client
  absurd_of ((half_le (by omega)).trans (s.lessOne_won (allowed_many [] (by simp))
      (manyInputs_nodup (by cases s <;> decide)))) (s.omuZero (misses_client le_rfl _))
    (s.ready.omu_le b (does_client _ _ _ _ _) (Omu.client_hashes (S := Omu.lessOne (spec s.setting)) c.validate c.blind c.finalize ..)
      (by simp) (by simp))

protected theorem _root_.Sylvanite.SuiteId.prfZero (s : SuiteId) {α} {A : Rom.Adv Srv (Srv.Ans ℕ) α} (h : Paid s.D.spec s.D.last.parse A) :
    assumed (against (setup₀ s.D) ((red₀ s.D).prf 1 A)) = 0 :=
  paid_prf_zero s.D s.codec_ok.tag s.serverCores.eta h

protected theorem _root_.Sylvanite.SuiteId.zero_client_all (s : SuiteId) (t t' xs k) : assumed (against (setup₀ s.D) ((red₀ s.D).prf 1
    ((spec s.setting).omu (Omu.client (spec s.setting) Rom t t' [xs] k)))) = 0 :=
  s.prfZero (paid_honest s.setting (s.setup ·) ..)

protected theorem _root_.Sylvanite.SuiteId.not_omuAll_lessOne (s : SuiteId) : let S := Omu.lessOne (spec s.setting)
    ¬ OmuAllBound (S.play good Rom) S (setup₀ s.D) (red₀ s.D) s.numbers := fun b =>
  have c := s.ready.client
  absurd_of ((half_le (by omega)).trans (s.lessOne_won (allowed_many [] (by simp))
      (manyInputs_nodup (by cases s <;> decide)))) (s.prfZero (paid_lessOne s.setting (s.setup ·) ..))
    (s.ready.omuAll_le b (does_client _ _ _ _ _)
      (Omu.client_hashes (S := Omu.lessOne (spec s.setting)) c.validate c.blind c.finalize ..) (by simp) (by simp))

/-- All requests under a tag count once. -/
protected theorem _root_.Sylvanite.SuiteId.not_omuAll_countOnce (s : SuiteId) : let S := Omu.countOnce (spec s.setting)
    ¬ OmuAllBound (S.play good Rom) S (setup₀ s.D) (red₀ s.D) s.numbers := fun b =>
  absurd_of ((half_le (by omega)).trans (s.countOnce_careful (t := []) (xs := manyInputs s.P.nMain)
      (xs' := (manyInputs (2 * s.P.nMain)).drop s.P.nMain) (by unfold Final.Allowed; (cases s <;> decide +kernel))
      (by unfold Final.Allowed; (cases s <;> decide +kernel)) (by cases s <;> decide +kernel)))
    (s.prfZero ((Twice.paid_careful (S := s.D.spec) (tidy s.setting (s.setup ·) []) ..).omu _))
    (s.ready.omuAll_le b (does_careful _ _ _ _ _) (s.ready.client.careful ..) (by norm_num) (by omega))

/-- Answers give the simulator no tickets. -/
protected theorem _root_.Sylvanite.SuiteId.not_poprf_noTicket (s : SuiteId) : let S := { spec s.setting with nOut := 0 }
    ¬ PoprfBound (S.play good Rom) S Y (setup₀ s.D) (red₀ s.D) s.numbers := fun b =>
  have c := s.ready.client
  absurd_of ((half_le (by omega)).trans (s.noTicket_won Y (xs := List.replicate (s.P.nMain - 1) [])
      (by cases s <;> exact allowed_rep [] (by simp)))) (s.prfZero (paid_predict s.setting (s.setup ·) ..))
    (s.ready.poprf_le b ((does_viaTag _ _ _).thenValue _) (hashes_predict (hashes_viaTag _
      (c.start _ _) fun _ _ => (c.finalize ..).map _) _) (by norm_num) (by omega))

/-- Requests carry their inputs. -/
protected theorem _root_.Sylvanite.SuiteId.not_popriv1_carry (s : SuiteId) :
    ¬ Popriv1Bound ((Pop1.carry (spec s.setting)).play good Rom) s.numbers :=
  s.ready.not_popriv1 (n := 0) (within_looker fun _ _ _ => .pure _ _) (by omega)
    ((half_le (by omega)).trans (s.carry (x₁ := List.replicate s.P.nMain [1]) (allowed_rep [0] (by simp))
      (by cases s <;> decide) (by cases s <;> decide)))

/-- The client's generator returns a constant. -/
protected theorem _root_.Sylvanite.SuiteId.not_popriv1_stuck (s : SuiteId) :
    ¬ Popriv1Bound ((stuckRnd (spec s.setting)).play good Rom) s.numbers :=
  s.ready.not_popriv1 (within_looker fun _ _ _ => (s.ready.client.stuckClient.reqOfCost ..).map _)
    (by norm_num) ((half_le (by omega)).trans (s.stuckPop1 (allowed_rep [0] (by simp))
      (allowed_rep [1] (by simp)) (by cases s <;> decide) (by cases s <;> decide)))

protected theorem _root_.Sylvanite.SuiteId.bounds (s : SuiteId) : let S := spec s.setting; let Γ := S.play s.D.good Rom
    OmuBound Γ S (setup₀ s.D) (red₀ s.D) s.numbers ∧
    (∃ Y, PoprfBound Γ S Y (setup₀ s.D) (red₀ s.D) s.numbers) := by
  have h := bounds_of_secure (s.secure id)
  have a := h.1
  have b : ∃ Y, PoprfBound _ (s.D.spec.mapLeak id) Y _ _ _ := ⟨_, h.2.2.1⟩
  rw [mapLeak_self] at a b
  exact ⟨a, b⟩

local instance : Nonempty (Fin SuiteId.P192T.suite.P.m) := ⟨⟨0, by decide⟩⟩

/-- The server does not check the client's proof: fixed probes give the key. `exists_inputs` gives such `xs`. -/
theorem P192T_sep_noProof {xs : List Bytes} (hn : xs.Nodup) (hl : xs.length = num(probes_P192T + 1))
    (hx : ∀ x ∈ xs, x.length < 65535) : let S := withParties SuiteId.P192T.setting (noProof SuiteId.P192T.setting.W)
    let A := Prober.prober S Rom [] (probeReqs probe_P192T)
      (forge SuiteId.P192T.setting.W probe_P192T SuiteId.P192T.setting.β []) xs
    Separates A ([·]) (fun _ => []) (few (num(probes_P192T + 1) * 67) (num(probes_P192T + 1) - 1) 0 0) 0 (S.omuAdv A)
      (assumed (against (setup₀ SuiteId.P192T.D) ((red₀ SuiteId.P192T.D).omu 1 A))) ((spec SuiteId.P192T.setting).omuAdv A) := by
  intro S A
  have he : (probeReqs probe_P192T).length = num(probes_P192T + 1) - 1 := by rw [length_probeReqs]; decide +kernel
  have d : Does A (num(probes_P192T + 1) - 1) 0 := he ▸ does_prober _ _ _ _ _
  have hh : Model.Hashes A (num(probes_P192T + 1) * 67) := (prober_hashes _ _ _ _ _ _
    (forge_cost _ _ SuiteId.P192T.setting.fits SuiteId.P192T.setting.E _)).mono (by rw [hl])
  have z := SuiteId.P192T.omuZero (A := A) (P192T_misses_probes (by omega))
  exact ⟨d.atServers hh le_rfl, (zero_add _).trans_le ((half_le (by omega)).trans (P192T_noProof_won
      (allowed_rep (n := 0) [] (by simp)) hn hl hx)),
    z.trans_le zero_le,
    loses_of z ((SuiteId.P192T.ready.omu_le SuiteId.P192T.bounds.1 d hh (by omega) (by omega)).trans_eq (zero_add _).symm)⟩

protected theorem _root_.Sylvanite.SuiteId.real (s : SuiteId) : let S := spec s.setting; let Γ := S.play s.D.good Rom
    OmuAllBound Γ S (setup₀ s.D) (red₀ s.D) s.numbers ∧
    PoprfBound Γ S (sim₀ s.D) (setup₀ s.D) (red₀ s.D) s.numbers ∧
    PasswordBound Γ (setup₀ s.D) (red₀ s.D) s.numbers := by
  have h := bounds_of_secure (s.secure id)
  have a := h.2.1
  have b : PoprfBound _ (s.D.spec.mapLeak id) (sim₀ s.D) _ _ _ := h.2.2.1
  have c := h.2.2.2.1
  generalize sim₀ s.D = Y at b ⊢
  rw [mapLeak_self] at a b c
  exact ⟨a, b, c⟩

/-- H2 leaves out the symbol: one hash call predicts an output, against every simulator `Y`. -/
protected theorem _root_.Sylvanite.SuiteId.sep_noField (s : SuiteId) : let A := predict (offline (askThree s.C [] [])) (0, [], [])
    Separates A ([·]) (fun _ => []) (few 1 0 1 0) 0 ((noField s.setting).poprfAdv Y A)
      (assumed (against (setup₀ s.D) ((red₀ s.D).prf 1 A)))
      ((spec s.setting).poprfAdv (sim₀ s.D) A) :=
  have d := (does_offline (M := Rom) (Leak := ℕ) (askThree s.C [] [])).thenValue (0, [], [])
  have hh := hashes_predict (hashes_offline (M := Rom) (Leak := ℕ) (g := askThree s.C [] []) (n := 1)
    fun _ _ => ((Comp.Cost.ask _).map _).map _) (0, [], [])
  have z := s.prfZero (noField_paid (t := []) (x := []) _ (by simp) (by simp))
  ⟨d.atServers hh le_rfl, (zero_add _).trans_le ((half_le (by omega)).trans
      (s.noField_won Y (allowed_rep (n := 1) [] (by simp)))), z.trans_le zero_le,
    loses_of z ((s.ready.poprf_le s.real.2.1 d hh (by norm_num) (by omega)).trans_eq (zero_add _).symm)⟩

/-- The client's generator returns a constant: one watched session, eight passwords, no guess. -/
protected theorem _root_.Sylvanite.SuiteId.sep_stuck (s : SuiteId) : let S := stuckRnd (spec s.setting)
    let A := watcher S (Pop1.dict (manyInputs 8) (by decide)) [] (manyInputs 8)
    Separates A Pw.srvCalls Pw.cliCalls (few (8 * (2 ^ 41 + 2 ^ 70)) 0 0 1) (1 / (8 : ℕ))
      (S.pwAdv 0 (1 / (8 : ℕ)) A)
      (assumed (against (setup₀ s.D) ((red₀ s.D).pw 1 0 (1 / (8 : ℕ)) A)))
      ((spec s.setting).pwAdv 0 (1 / (8 : ℕ)) A) :=
  have w := s.stuckPw (t := []) (l := manyInputs 8) (len := 3) (manyInputs_nodup (by omega))
    (by cases s <;> decide) (by cases s <;> decide) fun x m => allowed_rep x (by revert x; (cases s <;> decide))
  have d := s.ready.client.stuckClient.within_watcher
    (Pop1.dict (manyInputs 8) (by decide)) [] (manyInputs 8)
  have z := quiet_pw_zero s.D s.codec_ok.tag s.serverCores.eta (g := 0) (p := 1 / (8 : ℕ))
    (watcher_stuck_quiet s.setting (s.setup ·) (t := []) (fun _ => le_rfl) rfl (fun _ => rfl) rfl
      (Pop1.dict (manyInputs 8) (by decide)) (manyInputs 8))
  ⟨d, stuck_num.trans w, z.trans_le zero_le, loses_of z (s.ready.password_le s.real.2.2 d
    (by cases s <;> decide) (by omega) (by omega) (by omega))⟩

/-- The assumption terms are needed: an attacker without a time bound brings `K` times their sum near 1. -/
protected theorem _root_.Sylvanite.SuiteId.needed_omu (s : SuiteId) {t x} (h : Allowed 1 s.tagged t [x]) : 1 - 1 / 2 ^ 69 ≤ s.numbers.K *
    assumed (against (setup₀ s.D) ((red₀ s.D).omu 1 (Omu.solver (spec s.setting) Rom t x))) :=
  needed_of (s.solver_won h) (s.ready.omu_le s.bounds.1 (does_solver _ _ _)
    (hashes_solver _ s.ready.fn ..) (by norm_num) (by omega))
protected theorem _root_.Sylvanite.SuiteId.needed_poprf (s : SuiteId) {t x} (h : Allowed 1 s.tagged t [x]) : 1 - 1 / 2 ^ 69 ≤ s.numbers.K *
    assumed (against (setup₀ s.D) ((red₀ s.D).prf 1
      (predict (offline fun pk ref => (spec s.setting).fn pk ref t x) (0, t, x)))) :=
  let ⟨Y, b⟩ := s.bounds.2
  needed_of (s.fn_won Y h) (s.ready.poprf_le b ((does_offline _).thenValue _)
    (hashes_predict (hashes_offline fun _ _ => s.ready.fn ..) _) (by norm_num) (by omega))
/-- The parties ignore the tag: an honest client claims its output under another tag. -/
protected theorem _root_.Sylvanite.SuiteId.sep_noTag (s : SuiteId) (ht : s.tagged) : let A := Omu.client (spec s.setting) Rom [] [0] [manyInputs 1] 1
    Separates A ([·]) (fun _ => []) (few (2 ^ 41 + 1 * (2 ^ 70 + 2 ^ 37)) 1 0 0) 0
      ((Omu.noTag (spec s.setting) []).omuAdv A)
      (assumed (against (setup₀ s.D) ((red₀ s.D).prf 1 ((spec s.setting).omu A))))
      ((spec s.setting).omuAdv A) :=
  have c := s.ready.client
  have d := does_client (M := Rom) (spec s.setting) [] [0] [manyInputs 1] 1
  have hh := Omu.client_hashes (M := Rom) c.validate c.blind c.finalize [] [0] [manyInputs 1] 1
  have z := s.zero_client_all [] [0] (manyInputs 1) 1
  ⟨d.atServers hh le_rfl, (zero_add _).trans_le ((half_le (by omega)).trans ((s.noTag_won ht (t' := [0])
      (allowed_many [] (by simp)) (manyInputs_nodup (by omega)) (by simp)).trans_eq
      (congrArg _ (client_noTag ..)))), z.trans_le zero_le,
    loses_of z ((s.ready.omuAll_le s.real.1 d hh (by simp) (by simp)).trans_eq (zero_add _).symm)⟩

/-- The server ignores the tag: an honest client predicts a value under another tag, against every
simulator `Y`. -/
protected theorem _root_.Sylvanite.SuiteId.sep_oneTag (s : SuiteId) (ht : s.tagged) : let S := spec s.setting
    let A := predict (viaTag [] (clientStart S [] [[]]) (clientFin S)) (0, [0], [])
    Separates A ([·]) (fun _ => []) (few (2 ^ 41 + 2 ^ 70 + 2 ^ 37) 1 1 0) 0 ((oneTag S []).poprfAdv Y A)
      (assumed (against (setup₀ s.D) ((red₀ s.D).prf 1 A))) (S.poprfAdv (sim₀ s.D) A) :=
  have c := s.ready.client
  have d := (does_viaTag (M := Rom) (Leak := ℕ) [] (clientStart (spec s.setting) [] [[]])
    (clientFin (spec s.setting))).thenValue (0, [0], [])
  have hh := hashes_predict (hashes_viaTag (M := Rom) (Leak := ℕ) (fin := clientFin (spec s.setting)) []
    (c.start [] [[]]) fun _ _ => (c.finalize ..).map _) (0, [0], [])
  have z := s.prfZero (paid_predict s.setting (s.setup ·) (t := []) [[]] (0, [0], []))
  ⟨d.atServers hh le_rfl, (zero_add _).trans_le ((half_le (by omega)).trans (s.oneTag_won Y ht (t' := [0])
      (xs := []) (allowed_rep (n := 1) [] (by simp)) (by simp))), z.trans_le zero_le,
    loses_of z ((s.ready.poprf_le s.real.2.1 d hh (by norm_num) (by omega)).trans_eq (zero_add _).symm)⟩

end Sylvanite.Witness.Counts
