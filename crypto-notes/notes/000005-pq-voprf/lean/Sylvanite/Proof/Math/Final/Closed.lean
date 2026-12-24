import Sylvanite.Spec.Final.RedAll
import Sylvanite.Proof.Math.Final.PoprfMain
import Sylvanite.Proof.Math.Final.ForgeCost
import Sylvanite.Proof.Math.Final.OmuByte
import Sylvanite.Proof.Math.Final.PwBound
import Sylvanite.Proof.Math.Final.Popriv1
import Sylvanite.Proof.Math.Final.IdealOmu
import Sylvanite.Proof.Math.Final.ZeroSuites
import Sylvanite.Proof.Math.Final.TransferVia
/-! The server-side claims for a scheme over strings, from closed forms of the cores. -/
open ENNReal
namespace Sylvanite.Final
open Model Scheme Bridge
variable {Z : Suite} [Nonempty (Fin Z.P.m)] {Leak Q : Type} {R : Q → Type}
  [DecidableEq (Bytes ⊕ Q)] [∀ q, Fintype (SumR (RB Bytes Block) R q)]
  [∀ q, Nonempty (SumR (RB Bytes Block) R q)]
  (ι : ∀ q : Bytes ⊕ Q, Comp Bytes (RB Bytes Block) (SumR (RB Bytes Block) R q))
  (S : Scheme (Bytes ⊕ Q) (SumR (RB Bytes Block) R) Leak) (L : S.Last) (X : S.ClientSim)
  (E : S.Echo X) (nrm : ∀ q : Bytes ⊕ Q, Comp (Bytes ⊕ Q) (SumR (RB Bytes Block) R) (SumR _ R q))
  (C : Z.Setup) (base : OneAdv (Rom.via ι) Leak → Z.OmuAdv) (k : Numbers)

/-- The cores and laws for `S` in the model that reads the queries `Q` from strings. -/
structure ServerHyp (ok : (∀ q, SumR (RB Bytes Block) R q) → Prop) (twin : Bytes ⊕ Q → Bool)
    (εS : ℕ → ℕ → ℕ → ℕ → ℝ≥0∞) : Prop where
  str : ∀ b, ι (.inl b) = Comp.ask b
  step : S.LastStep L X (Rom.via ι) ok twin false (1 / 2 ^ num(digestBits))
  cores : S.Cores L X (Rom.via ι) ok E (2 ^ 41) (2 ^ 9) (2 ^ 38) (2 ^ 10) 32 4 0
    (fun qH u => ((qH + u) * u : ℕ) / 2 ^ num(digestBits)) εS zeroBound (1 / 2 ^ num(digestBits - 23))
  lastCosts : S.LastCosts L X E 0 (2 ^ 10) 4
  nOut : S.nOut ≤ 32
  out : ∀ y, S.out y ≤ 1 / 2 ^ num(digestBits)
  honest : ∀ H, ok H → S.Derives H ∧ S.HonestLaws X E.reply E.again H
  twin_str : ∀ b, twin (.inl b) = false
  nrm_gives : ∀ H, ok H → ∀ q, Gives H (nrm q) (H q)
  nrm_cost : ∀ q, (nrm q).QBound 1
  nrm_avoids : ∀ q, (nrm q).Cost (fun q => if twin q then 1 else 0) 0
  nrm_parse : ∀ q, (nrm q).Cost (fun q => if (L.parse q).isSome then 1 else 0) (S.touch L twin q)
  stored : ∀ sh r, (S.stored sh r).Cost (S.touch L twin) 0
  ideal : ∀ {α} (A : Rom.Adv Srv (Srv.Ans Leak) α),
    (S.lower ι).ideal ((S.lower ι).simulator (L.left ι) (X.lower ι) (M := Rom)) A =
      S.ideal (S.simulator L X (M := Rom.via ι)) (typedAdv ι A)
  sim : ∀ qH qL qS qF T, qH + 2 ^ 12 * qL + 2 ^ 39 * qS + 2 ^ 8 * qF + 2 ^ 10 ≤ T →
    εS qH qL qS qF ≤ k.client qS T
  simAll : ∀ (A : Env (Rom.via ι) Leak Bool) qH qL qS qF T, EnvBound A qH qL qS qF →
    qH + 2 ^ 12 * qL + 2 ^ 39 * qS + 2 ^ 8 * qF + 2 ^ 10 ≤ T →
    S.simAdv X false ⊤ A ≤ k.client qS T
  one : ∀ (A : OneAdv (Rom.via ι) Leak) qH qE qV T, A.Bounded qH qE qV →
    qH + 2 ^ 10 * qE + 2 * qV + 2 ^ 41 ≤ T →
    S.fresh.omuAdv (one A) ≤ k.K * assumed (against C (base A)) + k.K * T / 2 ^ num(level)
      + T ^ 2 / 2 ^ num(digestBits - 5) + 1 / 2 ^ 200 ∧ Uses C (base A) T qE qV

/-! ### Arithmetic -/

/-- `T² / 2 ^ digestBits`. -/
noncomputable def tau (T : ℕ) : ℝ≥0∞ := T ^ 2 / 2 ^ num(digestBits)

theorem le_tau {a c T : ℕ} (h : a ≤ c * T ^ 2) : (a : ℝ≥0∞) / 2 ^ num(digestBits) ≤ c * tau T := by
  rw [tau, ← mul_div_assoc]
  exact ENNReal.div_le_div_right (by exact_mod_cast h) _

theorem le_tau' {a T : ℕ} (h : a ≤ T ^ 2) : (a : ℝ≥0∞) / 2 ^ num(digestBits) ≤ tau T := by
  simpa using le_tau (c := 1) (T := T) (a := a) (by omega)

theorem tau_shift (T a : ℕ) (h : a ≤ num(digestBits)) :
    (T : ℝ≥0∞) ^ 2 / 2 ^ (num(digestBits) - a) = (2 ^ a : ℕ) * tau T := by
  have e : (2 : ℝ≥0∞) ^ num(digestBits) = 2 ^ a * 2 ^ (num(digestBits) - a) := by rw [← pow_add]; congr 1; omega
  rw [tau, e, ← mul_div_assoc, Nat.cast_pow, Nat.cast_ofNat,
    ENNReal.mul_div_mul_left _ _ (by simp) (by simp)]

theorem server_slack {u T : ℕ} (hu : 0 < u) {x : ℝ≥0∞} (hx : x ≤ 32 * tau T) :
    u * (k.K * assumed C + k.K * T / 2 ^ num(level) + T ^ 2 / 2 ^ num(digestBits - 5) + 1 / 2 ^ 200) + x ≤
      k.server C u T := by
  have a := tau_shift T 5 (by omega)
  have b := tau_shift T 6 (by omega)
  norm_num only at a b
  have c : x ≤ u * (32 * tau T) := hx.trans (le_mul_of_one_le_left' (by exact_mod_cast hu))
  rw [Numbers.server, a, b, mul_div_assoc]
  refine (add_le_add le_rfl c).trans ?_
  rw [← mul_add]
  refine mul_le_mul_right ?_ _
  calc _ = k.K * (assumed C + T / 2 ^ num(level)) + (32 + 32) * tau T + 1 / 2 ^ 200 := by
        ring
    _ ≤ _ := by gcongr; norm_num

theorem zero_tau {a u n T : ℕ} (h : a + 6 * n + 3 ≤ T) : zeroBound a u n ≤ 6 * tau T := by
  have := le_tau (a := 6 * (a + 6 * n + 3) ^ 2) (c := 6) (T := T) (by gcongr)
  simpa [zeroBound] using this

theorem clash_tau {u T : ℕ} (h : 2 ^ 42 * u ≤ T) :
    (u.choose 2 : ℝ≥0∞) * (1 / 2 ^ num(digestBits - 23)) ≤ tau T := by
  have e : (1 : ℝ≥0∞) / 2 ^ num(digestBits - 23) = (2 ^ 23 : ℕ) / 2 ^ num(digestBits) := by
    rw [show (2 : ℝ≥0∞) ^ num(digestBits) = 2 ^ 23 * 2 ^ num(digestBits - 23) by rw [← pow_add], Nat.cast_pow, Nat.cast_ofNat,
      ← mul_one ((2 : ℝ≥0∞) ^ 23), mul_assoc, one_mul,
      ENNReal.mul_div_mul_left _ _ (by simp) (by simp)]
  rw [e, ← mul_div_assoc, ← Nat.cast_mul]
  refine le_tau' ?_
  have := Nat.choose_le_pow u 2
  nlinarith [Nat.pow_le_pow_left h 2]

theorem lin_tau {a T : ℕ} (h : a ≤ T) : (a : ℝ≥0∞) * (1 / 2 ^ num(digestBits)) ≤ tau T := by
  rw [mul_one_div]
  exact le_tau' (by nlinarith)

theorem kdf_tau {a u T : ℕ} (h : a + u ≤ T) : (((a + u) * u : ℕ) : ℝ≥0∞) / 2 ^ num(digestBits) ≤ tau T :=
  le_tau' (by nlinarith)

/-! ### Counts -/

section
variable {G α : Type} {RG : G → Type} {n : Count}

theorem AtServers.bound {A : Rom.Adv Srv (Srv.Ans Leak) α} (h : AtServers A n) :
    SrvBound A n.hash n.key n.upkeep n.eval n.value n.check n.session n.close := by
  refine ⟨h.hash, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  exacts [h.key.mono_weight (by simp), h.upkeep.mono_weight (by simp), h.eval.mono_weight (by simp),
    h.value.mono_weight (by simp), h.check.mono_weight (by simp), h.session.mono_weight (by simp),
    h.close.mono_weight (by simp)]

theorem hashes_typed {A : Rom.Adv G RG α} {m} (h : Model.Hashes A m) :
    Model.Hashes (typedAdv ι A) m := h.upA fun b => askStr_qbound b

theorem bound_typed {A : Rom.Adv Srv (Srv.Ans Leak) α} {a b c d e f g i}
    (h : SrvBound A a b c d e f g i) : SrvBound (typedAdv ι A) a b c d e f g i :=
  ⟨hashes_typed ι h.hash, h.key.upA, h.upkeep.upA, h.eval.upA, h.value.upA, h.check.upA,
    h.session.upA, h.finish.upA⟩
end

section parsed
variable {Q : Type} {R : Q → Type} {S : Scheme Q R Leak} {L : S.Last} {X : S.ClientSim}
  {E : S.Echo X} {M : Model Q R} {α : Type}

/-- The forger tests only the queries that parse. -/
theorem forger_checks {a b c d e f g : ℕ} (hC : S.Costs X a b c d e f) (hL : S.LastCosts L X E g d f)
    {A : M.Adv Srv (Srv.Ans Leak) α} {m}
    (h : A.Cost (onHash M Srv fun q => if (L.parse q).isSome then 1 else 0) m) (u) :
    Calls (S.forger L X E u A) Srv.wCheck m := by
  refine Comp.Cost.mono_weight (w := wMix M 0 Srv.wCheck) (by rintro ((e | q) | q) <;> simp [wMix]) ?_
  refine ((mix_makeKeys hL u).bind fun made => Comp.Cost.map (Comp.Cost.sim ?_ h _) _).mono
    (by simp [Srv.wCheck])
  rintro ((e | q) | q) s
  · exact (Comp.Cost.map (Comp.Cost.ask ..) _).mono (by simp [wMix])
  · rw [forgeStep]
    split_ifs
    · exact ((mix_hon (Comp.Cost.ask q)).map _).mono (by simp)
    · cases p : L.parse q with
      | none =>
        unfold forgeHash
        exact (mix_hon (Comp.Cost.ask q)).bind' (m := 0) (fun r => by rw [p]; exact .pure ..) (by simp)
      | some v => exact (mix_forgeHash (vc := 1) (fun _ _ _ _ => le_rfl) ..).mono (by simp [p])
  · rw [forgeStep]
    split_ifs
    · exact .pure ..
    · exact ((mix_forgeCall hC hL ..).map _).mono (by cases q <;> simp [passed, Srv.wCheck])

theorem cost_of_hashes {G} {RG : G → Type} {A : M.Adv G RG α} {w : Q → ℕ} (hw : ∀ q, w q ≤ 1) {m}
    (h : Model.Hashes A m) : A.Cost (onHash M G w) m :=
  Comp.Cost.mono_weight (by rintro ((e | q) | q) <;> simp [hw]) h

/-- The simulated client asks no query of weight `w`. -/
theorem pwPrf_quiet {w : Q → ℕ} (hw : ∀ q, w q ≤ 1) (h1 : ∀ pk r, (S.validate pk r).Cost w 0)
    (h2 : ∀ sh r, (S.stored sh r).Cost w 0) (h3 : ∀ k t l, (X.start k t l).Cost w 0)
    (h4 : ∀ st r, (X.finish st r).Cost w 0) {A : M.Adv Pw (Pw.Ans Leak) Bytes} {m}
    (h : Model.Hashes A m) (g p) : (pwPrf X g p A).Cost (onHash M Srv w) m := by
  refine Comp.Cost.map ?_ _
  rw [wrap_eq]
  refine Comp.Cost.sim ?_ (cost_of_hashes hw h) _
  rintro (q | q) v
  · exact Comp.Cost.map ((Comp.Cost.ask ..).mono (by cases q <;> exact le_rfl)) _
  · show (blankVictim X q v).Cost _ 0
    cases hq : q.isCli with
    | false =>
      rw [show blankVictim X q v = X.mute.victim q v by cases q <;> first | rfl | cases hq]
      exact Comp.Cost.mono (cost_victim (w := fun _ => 0) _ ⟨by simp, by simp, by simp⟩
        (fun _ => rfl) q hq v) (by cases q <;> simp [Pw.srvW])
    | true =>
      obtain ⟨q, rfl⟩ : ∃ q', q = .cli q' := by cases q <;> first | exact ⟨_, rfl⟩ | cases hq
      refine (cost_alone_hon (m := 0) ?_).map _
      rcases q with (⟨pk, r⟩ | ⟨sh, r⟩) | ⟨k, t, _⟩ | ⟨j, r⟩ <;> simp only [pwClient, clients]
      · exact (h1 ..).bind (m := 0) fun _ => .pure ..
      · split
        exacts [.pure .., (h2 ..).bind (m := 0) fun _ => .pure ..]
      · split
        exacts [(h3 ..).bind (m := 0) fun _ => .pure .., .pure ..]
      · refine Comp.Cost.map ?_ _
        split
        · split
          exacts [.pure .., ((h4 ..).map _).bind (m := 0) fun _ => .pure ..]
        · exact .pure ..

theorem rewrite_cost {G} {RG : G → Type} {n : ∀ q, Comp Q R (R q)} {w v : Q → ℕ}
    (hn : ∀ q, (n q).Cost w (v q)) {A : M.Adv G RG α} {m} (h : A.Cost (onHash M G v) m) :
    (rewrite n A).Cost (onHash M G w) m := by
  refine Comp.Cost.subst ?_ h
  rintro ((e | q) | q)
  exacts [Comp.Cost.ask .., cost_alone_hon (hn q), Comp.Cost.ask ..]
end parsed

namespace ServerHyp
variable {ι S L X E nrm C base k ok twin εS} (h : ServerHyp ι S L X E nrm C base k ok twin εS)
include h

theorem up (b : Bytes) : (Comp.ask (R := SumR (RB Bytes Block) R) (.inl b)).subst ι = Comp.ask b :=
  (Comp.subst_ask ..).trans (h.str b)

theorem avoids {α} (A : Rom.Adv Srv (Srv.Ans Leak) α) : Avoids (typedAdv ι A) twin := by
  refine Comp.Cost.subst (w := fun _ => 0) ?_ (Comp.Cost.zero A)
  rintro ((e | q) | q)
  · exact e.elim
  · exact cost_alone_hon ((Comp.Cost.ask ..).mono (by simp [h.twin_str]))
  · exact Comp.Cost.ask ..

/-- A forger that makes no direct evaluations and starts no sessions. -/
theorem forge {F : (Rom.via ι).Adv Srv (Srv.Ans Leak) Forgery} {qH u qU qE qV T}
    (b : SrvBound F qH u qU qE 0 qV 0 0) (hu : 0 < u)
    (hT : qH + (2 ^ 42 + 1) * u + 2 ^ 41 * qU + 2 ^ 11 * qE + 6 * qV ≤ T) :
    S.fresh.omuAdv F ≤ u * (k.K * assumed (against C (manyKeys ι S base u F)) + k.K * T / 2 ^ num(level)
      + T ^ 2 / 2 ^ num(digestBits - 5) + 1 / 2 ^ 200) ∧
    Uses C (manyKeys ι S base u F) T qE qV := by
  obtain ⟨u, rfl⟩ : ∃ v, u = v + 1 := ⟨u - 1, by omega⟩
  have o : Calls F wOther 0 := (b.value.add b.session).add b.finish
  obtain ⟨c, d⟩ := h.one (S.fresh.guess (u + 1) F) _ qE qV T (fun k => ⟨guess_hashes
    h.cores.costs.fresh b.hash b.key b.upkeep b.eval b.check o k, guess_eval b.eval k,
    guess_check b.check k⟩) (by omega)
  exact ⟨(omu_guess h.step.avg S.fresh_fresh b.key o).trans (mul_le_mul_right c _), d⟩

/-- Pseudorandomness, with the slack left over. -/
theorem prf {A : (Rom.via ι).Adv Srv (Srv.Ans Leak) Bool} {qH u qU qE qF qV qS qN T}
    (a : Avoids A twin) (b : SrvBound A qH u qU qE qF qV qS qN) (hu : 0 < u)
    {m} (hm : A.Cost (onHash _ Srv fun q => if (L.parse q).isSome then 1 else 0) m)
    (hT : qH + 6 * m + 3 * 2 ^ 41 * (u + qU) + 3 * 2 ^ 10 * qE + 10 * (qF + qV) + 2 ^ 40 * qS + 2 ^ 9 * qN
      + 2 ^ 11 ≤ T) {x} (hx : x ≤ tau T) :
    S.poprfAdv (S.simulator L X) A + x ≤
      k.server (against C (manyKeys ι S base u (S.forger L X E u A))) u T + k.client qS T ∧
    Uses C (manyKeys ι S base u (S.forger L X E u A)) T qE m := by
  obtain ⟨c, d⟩ := h.forge (T := T) { forger_bound h.cores.costs h.lastCosts b u with
    check := forger_checks h.cores.costs h.lastCosts hm u } hu (by omega)
  refine ⟨?_, d⟩
  have n1 := Nat.mul_le_mul_right qS h.nOut
  have n2 := Nat.mul_le_mul_right qN h.nOut
  have s := h.sim (qH + ((1 + 2 ^ 41) * u + 2 ^ 41 * qU + 2 ^ 10 * (qE + qS) + 4 * (qF + qV))) qS qS
    (qS + qN) T (by omega)
  have z := zero_tau (a := qH + (2 ^ 41 * (u + qU) + 2 ^ 10 * qE + 4 * (qF + qV) +
      (2 ^ 9 + 2 ^ 38 + 2 ^ 10 + 32 + S.nOut * 4) * qS + (32 + S.nOut * 4) * qN)) (u := u)
    (n := qF + qV + S.nOut * qS) (T := T) (by simp only [add_mul, mul_right_comm S.nOut 4]; omega)
  have e1 := kdf_tau (a := qH) (u := u) (T := T) (by omega)
  have e2 := clash_tau (u := u) (T := T) (by omega)
  have e3 := lin_tau (a := qH) (T := T) (by omega)
  refine le_trans ?_ (add_le_add (server_slack _ k hu (x := 11 * tau T) (by gcongr; norm_num)) le_rfl)
  refine (add_le_add (poprf_le h.step h.cores a b) hx).trans ?_
  rw [statErr]
  refine (add_le_add (add_le_add c (add_le_add (add_le_add (add_le_add (add_le_add e1 s) z)
    (mul_le_mul_right e2 2)) e3)) le_rfl).trans_eq ?_
  generalize (u : ℝ≥0∞) * _ = y
  ring

/-! ### The claims -/

variable {n : Count} {T : ℕ}

theorem poprf_eq (A : Rom.Adv Srv (Srv.Ans Leak) Bool) :
    (S.lower ι).poprfAdv ((S.lower ι).simulator (L.left ι) (X.lower ι) (M := Rom)) A =
      S.poprfAdv (S.simulator L X (M := Rom.via ι)) (typedAdv ι A) := by
  rw [poprfAdv, poprfAdv, h.ideal, real_up S h.up]; rfl

theorem omu {A} (a : AtServers A n) (hu : 0 < n.key) (h1 : n.value = 0) (h2 : n.session = 0)
    (h3 : n.close = 0) (hT : n.work ≤ T) :
    (S.lower ι).omuAdv A ≤ k.server (against C ((reductions ι S L X E nrm base).omu n.key A)) n.key T ∧
      Uses C ((reductions ι S L X E nrm base).omu n.key A) T n.eval n.check := by
  have b := bound_typed ι a.bound
  rw [h1, h2, h3] at b
  rw [Count.work] at hT
  obtain ⟨c, d⟩ := h.forge (T := T) b hu (by omega)
  refine ⟨?_, d⟩
  have := (h.cores.kdf (S.omu (typedAdv ι A)) _ _ (S.omu_hashes b.hash)
    (S.omu_calls (fun _ _ _ _ => rfl) b.key) (· = true)).1
  rw [pr_true_eq, pr_true_eq] at this
  rw [omuAdv_up S h.up]
  exact this.trans ((add_le_add c le_rfl).trans (server_slack _ k hu
    ((kdf_tau (by omega)).trans (le_mul_of_one_le_left' (by norm_num)))))

theorem poprf {A} (a : AtServers A n) (hu : 0 < n.key) (hT : n.work + 6 * n.hash ≤ T) :
    (S.lower ι).poprfAdv ((S.lower ι).simulator (L.left ι) (X.lower ι) (M := Rom)) A ≤
      k.server (against C ((reductions ι S L X E nrm base).prf n.key A)) n.key T + k.client n.session T ∧
      Uses C ((reductions ι S L X E nrm base).prf n.key A) T n.eval n.hash := by
  rw [Count.work] at hT
  have := h.prf (T := T) (h.avoids A) (bound_typed ι a.bound) hu
    (cost_of_hashes (fun _ => by split <;> simp) (hashes_typed ι a.hash)) (by omega) (x := 0) zero_le
  rwa [add_zero, ← h.poprf_eq] at this

theorem omuAll {A} (a : AtServers A n) (hu : 0 < n.key) (hT : n.work + 6 * n.hash ≤ T) :
    (S.lower ι).omuAdv A ≤ k.server (against C ((reductions ι S L X E nrm base).prf n.key ((S.lower ι).omu A)))
      n.key T + k.client n.session T ∧
      Uses C ((reductions ι S L X E nrm base).prf n.key ((S.lower ι).omu A)) T n.eval n.hash := by
  rw [Count.work] at hT
  have b := a.bound
  have c : ∀ {w m}, (∀ i t x y, w (.check i t x y) = 0) → Calls A w m →
    Calls ((S.lower ι).omu A) w m := fun x y => (S.lower ι).omu_calls x y
  have b' : SrvBound ((S.lower ι).omu A) n.hash n.key n.upkeep n.eval n.value
      (n.check + (n.eval * S.nOut + 1)) n.session n.close :=
    ⟨(S.lower ι).omu_hashes b.hash, c (fun _ _ _ _ => rfl) b.key, c (fun _ _ _ _ => rfl) b.upkeep,
      c (fun _ _ _ _ => rfl) b.eval, c (fun _ _ _ _ => rfl) b.value,
      (S.lower ι).omu_checks b.check b.eval, c (fun _ _ _ _ => rfl) b.session,
      c (fun _ _ _ _ => rfl) b.finish⟩
  have n1 := Nat.mul_le_mul_left n.eval h.nOut
  obtain ⟨d, e⟩ := h.prf (T := T) (h.avoids _) (bound_typed ι b') hu
    (cost_of_hashes (fun _ => by split <;> simp) (hashes_typed ι b'.hash)) (by omega)
    (lin_tau (a := n.check + 1) (by omega))
  rw [← h.poprf_eq, Nat.cast_add, Nat.cast_one] at d
  exact ⟨((S.lower ι).omu_le_poprf _ h.out b.check).trans d, e⟩

set_option maxRecDepth 4000 in
theorem password (g p) {A} (a : Within A Pw.srvCalls Pw.cliCalls n) (hu : 0 < n.key)
    (hT : n.work + 6 * n.hash ≤ T) : (S.lower ι).pwAdv g p A ≤
      p + k.server (against C ((reductions ι S L X E nrm base).pw n.key g p A)) n.key T + k.client n.session T +
        k.client n.start T ∧
      Uses C ((reductions ι S L X E nrm base).pw n.key g p A) T n.eval n.hash := by
  have b : PwBound (typedAdv ι A) n.hash n.key n.upkeep n.eval n.value n.check n.session n.close
      n.load n.start n.finish := by
    refine ⟨hashes_typed ι a.hash, .upA (a.key.mono_weight ?_), .upA (a.upkeep.mono_weight ?_),
      .upA (a.eval.mono_weight ?_), .upA (a.value.mono_weight ?_), .upA (a.check.mono_weight ?_),
      .upA (a.session.mono_weight ?_), .upA (a.close.mono_weight ?_), .upA (a.load.mono_weight ?_),
      .upA (a.start.mono_weight ?_), .upA (a.finish.mono_weight ?_)⟩ <;>
    intro q <;> cases q <;> exact le_rfl
  rw [Count.work] at hT
  obtain ⟨c, d⟩ := h.prf (T := T) (rewrite_avoids nrm h.nrm_avoids _)
    ((pwPrf_bound h.cores.costs b g p).rewrite h.nrm_cost) hu (rewrite_cost h.nrm_parse
      (pwPrf_quiet (fun _ => by unfold touch; split <;> simp) h.step.apart.validate h.stored
        h.step.apart.start h.step.apart.finish b.hash g p)) (by omega) (x := 0) zero_le
  refine ⟨?_, d⟩
  rw [add_zero, ← poprfAdv_after h.step.avg _ h.nrm_gives] at c
  rw [pwAdv_up S h.up, add_assoc p]
  exact (pw_le X _ h.step.avg g p _).trans (add_le_add (add_le_add le_rfl c)
    (h.simAll _ _ _ _ _ T (pwEnv_bound h.cores.costs b g p) (by omega)))

theorem popriv1 {A : Rom.Adv Pop1 (Pop1.Ans Leak) Bool} (a : Within A Pop1.calls (fun _ => []) n) (hT : n.work ≤ T) :
    (S.lower ι).popriv1Adv A ≤ 2 * k.client n.session T := by
  have b : Pop1Bound (typedAdv ι A) n.hash n.key n.upkeep n.eval n.value n.check n.session
      n.close := by
    refine ⟨hashes_typed ι a.hash, .upA (a.key.mono_weight ?_), .upA (a.upkeep.mono_weight ?_),
      .upA (a.eval.mono_weight ?_), .upA (a.value.mono_weight ?_), .upA (a.check.mono_weight ?_),
      .upA (a.session.mono_weight ?_), .upA (a.close.mono_weight ?_)⟩ <;>
    intro q <;> cases q <;> exact le_rfl
  rw [Count.work] at hT
  rw [popriv1Adv_up S h.up]
  exact (popriv1_le_honest h.step.avg (fun H o => (h.honest H o).1) (fun H o => (h.honest H o).2)
    h.cores.sim h.cores.costs b).trans (mul_le_mul_right (h.sim _ _ _ _ T (by omega)) 2)

end ServerHyp
end Sylvanite.Final
