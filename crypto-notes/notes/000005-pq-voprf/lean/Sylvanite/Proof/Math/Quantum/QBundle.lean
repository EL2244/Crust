import Sylvanite.Proof.Math.Quantum.QClients
import Sylvanite.Proof.Math.Quantum.ClientSuites
/-! The client claims of Spec/Final/QClaims.lean for any scheme, from its cores. -/
open ENNReal
namespace Sylvanite.Final
open Bridge Scheme Model Suites Quantum
variable {Q Leak : Type} {R : Q → Type} (ι : ∀ q, Comp Bytes (RB Bytes Block) (R q))
  (S : Scheme Q R Leak) (X : S.ClientSim) (good : Bytes → Bytes → Comp Q R Bool) (M : Reg Bytes)

noncomputable def qrest (q h T : ℕ) : ℝ≥0∞ :=
  35 * h ^ 2 / 2 ^ num(level) + q * (q + 2 ^ num(digestBits / 2 - 128)) / 2 ^ num(digestBits / 2 - 17) + (T : ℝ≥0∞) ^ 3 / 2 ^ num(digestBits - 14)

/-- The two counts of a client game: with `2 ^ w` and with `2 ^ 40` for a session. -/
structure Counts (w qH qL qS qF h T : ℕ) : Prop where
  light : qH + 2 ^ 10 * qL + 2 ^ w * qS + 2 ^ 8 * qF + 2 ^ 10 ≤ h
  all : qH + 2 ^ 10 * qL + 2 ^ 40 * qS + 2 ^ 8 * qF + 2 ^ 10 ≤ T

/-- The cores in the quantum model, with `b` bits per session. -/
structure QBundle (b w : ℕ) : Prop where
  up : ∃ j : ∀ q, Comp Q R (RB Bytes Block q), (∀ q, (j q).subst ι = Comp.ask q) ∧ ∀ q, (j q).QBound 1
  laws : ∀ H, (S.lower ι).Consistent H ∧ (S.lower ι).Verifies H ∧ (X.lower ι).Names H ∧
    (X.lower ι).NamesShort H
  nOut : 0 < S.nOut
  hyp : ∃ ok cL cB cF cV εs εk, ClientHyp S X ((Qrom M).via ι) ok (fun _ _ => pure true) cL cB cF cV εs εk ∧
    cL ≤ 2 ^ 10 ∧ cB ≤ 2 ^ 40 ∧ cF ≤ 2 ^ 8 ∧ S.nOut * cV ≤ 2 ^ 14 ∧
    (∀ qH qL qS qF h T, Counts w qH qL qS qF h T → εs qH qL qS qF ≤ qS * (2 ^ b)⁻¹ + qrest qS h T) ∧
    ∀ qH qL T, qH + 2 ^ 10 * qL + 2 ^ 10 ≤ T → εk qH qL ≤ qcollRest T
  pop : ∀ (A : ((Qrom M).via ι).Adv Pop1 (Pop1.Ans Leak) Bool) qH qK qU qE qF qV qS qN,
    Pop1Bound A qH qK qU qE qF qV qS qN → ∃ x ≤ 2 ^ 43 * (qK + qU) + 2 ^ 12 * qE + 2 ^ 9 * qS +
      2 ^ 5 * (qF + qV), S.popriv1Adv A ≤ 2 * qsimFit b (qH + x) qS (qsimU (qH + x) qS qS (qS + qN))
  key : ∀ (A : Env ((Qrom M).via ι) Leak Unit) qH qL qS qF h T, EnvBound A qH qL qS qF →
    Counts w (qH + 2 ^ 10 * qL) qL qS qF h T → S.keyAdv good A ≤ qrest 0 h T

/-- The deviation core, with `e` bits per error. -/
def QDev (e : ℕ) : Prop := S.DevCore X ((Qrom M).via ι)
  fun lim qH _ _ qF => 513 / 512 * lim * (2 ^ e)⁻¹ + (qH + qF : ℕ) ^ 3 / 2 ^ num(digestBits - 14)

theorem qrest_ge (k : Numbers) (q h T : ℕ) :
    q * (2 ^ k.b)⁻¹ + qrest q h T + 3 * qcollRest T = k.qsessions q h T := by
  simp only [Numbers.qsessions, qrest, qcollRest, div_eq_mul_inv, inv_two_pow num(digestBits - 14) 14 rfl,
    inv_two_pow num(digestBits - 16) 16 rfl]
  ring

theorem qmade_ge (k : Numbers) {qH q V h T : ℕ} (a : qH + 64 ≤ h) (b : V ≤ T) :
    qsimFit k.b qH q V ≤ k.qmade q h T := by
  grw [fit_le a b, Numbers.qmade, ← div_eq_mul_inv]
  gcongr <;> norm_num

theorem qrest_mono {b q T : ℕ} (n : Count) (w : ℕ) : q * ((2 : ℝ≥0∞) ^ b)⁻¹ + qrest q (n.light (w + 1)) T ≤
    q * (2 ^ b)⁻¹ + qrest q (n.light (w + 2)) T := by
  have : n.light (w + 1) ≤ n.light (w + 2) := by unfold Count.light; gcongr <;> omega
  unfold qrest; gcongr

namespace QBundle
variable {ι S X good M} {k : Numbers} {w : ℕ} (h : QBundle ι S X good M k.b (w + 1))
include h

/-- The errors of the generic theorems in terms of the counts; `x` is `0`, or `S.nOut * cV * n.finish` if outputs are
tested. -/
theorem unpack : ∃ j : ∀ q, Comp Q R (RB Bytes Block q), (∀ q, (j q).subst ι = Comp.ask q) ∧
    (∀ q, (j q).QBound 1) ∧ ∃ ok cL cB cF cV εs εk,
    ClientHyp S X ((Qrom M).via ι) ok (fun _ _ => pure true) cL cB cF cV εs εk ∧ S.nOut * cV ≤ 2 ^ 14 ∧
    ∀ (n : Count) (T x : ℕ), x = 0 ∨ x = S.nOut * cV * n.finish → n.work + x ≤ T →
      εs (n.hash + x + cL * n.load) n.load n.start n.finish ≤
        n.start * (2 ^ k.b)⁻¹ + qrest n.start (n.light (w + 1)) T ∧
      ClientHyp.key εk cL cB cF (n.hash + x) n.load n.start n.finish ≤ qcollRest T ∧
      n.hash + x + cL * n.load + n.finish ≤ T := by
  obtain ⟨j, e, c⟩ := h.up
  obtain ⟨ok, cL, cB, cF, cV, εs, εk, H, a1, a2, a3, a4, hs, hk⟩ := h.hyp
  refine ⟨j, e, c, ok, cL, cB, cF, cV, εs, εk, H, a4, fun n T x hx hT => ?_⟩
  have := Nat.mul_le_mul_right n.load a1
  have := Nat.mul_le_mul_right n.start a2
  have := Nat.mul_le_mul_right n.finish a3
  have := Nat.mul_le_mul_right n.finish a4
  have : 2 ^ (w + 1) * n.start ≤ 2 ^ (w + 1) * (n.session + n.start) := by gcongr; omega
  unfold Count.work at hT
  exact ⟨hs _ _ _ _ _ _ ⟨by unfold Count.light; omega, by omega⟩, hk _ _ _ (by omega), by omega⟩

theorem qprivate (hw : 10 ≤ w) : QPrivate ((S.lower ι).play (fun pk r => (good pk r).subst ι) (Qrom M))
    (S.lower ι) (X.lower ι) k (w + 2) where
  laws := h.laws
  popriv1 A n U a hU := by
    obtain ⟨j, e, c⟩ := h.up
    have b : Pop1Bound (upA ι j A) n.hash n.key n.upkeep n.eval n.value n.check n.session n.close := by
      refine ⟨a.hash.upA c, .upA (a.key.mono_weight ?_), .upA (a.upkeep.mono_weight ?_),
        .upA (a.eval.mono_weight ?_), .upA (a.value.mono_weight ?_), .upA (a.check.mono_weight ?_),
        .upA (a.session.mono_weight ?_), .upA (a.close.mono_weight ?_)⟩ <;>
      intro q <;> cases q <;> exact le_rfl
    obtain ⟨x, hx, p⟩ := h.pop _ _ _ _ _ _ _ _ _ b
    have : 2 ^ 11 * n.session ≤ 2 ^ (w + 1) * n.session := by gcongr <;> omega
    have : 2 ^ (w + 2) * (n.session + n.start) = 2 * (2 ^ (w + 1) * n.session) +
      2 ^ (w + 2) * n.start := by ring
    unfold Count.work at hU
    refine (popriv1Adv_up S e A).trans_le (p.trans (mul_le_mul_right (qmade_ge k
      (by unfold Count.light; omega) (by unfold qsimU; omega)) 2))
  priv A n U a hU := by
    obtain ⟨j, e, c, ok, cL, cB, cF, cV, εs, εk, H, -, z⟩ := h.unpack
    obtain ⟨k1, k2, -⟩ := z n U 0 (.inl rfl) hU
    refine (privAdv_up S e A).trans_le ((H.privAdv_le (a.hash.upA c) (callsAt a).1.upA
      (callsAt a).2.1.upA (callsAt a).2.2.upA).trans ?_)
    rw [← mul_add, ← qrest_ge]
    gcongr
    exacts [k1.trans (qrest_mono n w), k2.trans (le_mul_of_one_le_left' (by norm_num))]
  sim lim A n U a hU := by
    obtain ⟨j, e, c, ok, cL, cB, cF, cV, εs, εk, H, -, z⟩ := h.unpack
    obtain ⟨k1, k2, -⟩ := z n U 0 (.inl rfl) hU
    refine (simAdv_up S e X false lim A).trans_le
      ((H.simAdv_le (Closed.envUp c (envAt a)) lim).trans ?_)
    rw [← qrest_ge]
    gcongr
    exacts [k1.trans (qrest_mono n w), by norm_num, k2]
  key A n U a hU := by
    obtain ⟨j, e, c⟩ := h.up
    have : 2 ^ (w + 1) * n.start ≤ 2 ^ (w + 2) * (n.session + n.start) := by gcongr <;> omega
    unfold Count.work at hU
    refine (keyAdv_up S e good A).trans_le ((h.key _ _ _ _ _ (n.light (w + 2)) U
      (Closed.envUp c (envAt a)) ⟨by unfold Count.light; omega, by omega⟩).trans ?_)
    rw [← qrest_ge]
    exact le_add_right le_add_self

omit h in
theorem sum_le {R q g U : ℕ} {d s c : ℝ≥0∞} {a : ℕ} (x : ℕ) (hd : d ≤ 513 / 512 * R * (2 ^ k.e)⁻¹ + (x : ℕ) ^ 3 / 2 ^ num(digestBits - 14))
    (hx : x ≤ U) (hs : s ≤ q * (2 ^ k.b)⁻¹ + qrest q g U) (hc : c ≤ qcollRest U) (ha : a = 1 ∨ a = 2) :
    d + a * s + 2 * c ≤ k.qtries R + a * k.qsessions q g U := by
  have e : k.qtries R = 513 / 512 * R * (2 ^ k.e)⁻¹ := by
    rw [Numbers.qtries, div_eq_mul_inv _ (2 ^ k.e), mul_comm (R : ℝ≥0∞)]
  have : ((x : ℕ) : ℝ≥0∞) ^ 3 / 2 ^ num(digestBits - 14) ≤ qcollRest U := by unfold qcollRest; gcongr
  grw [hd, this, hs, hc, e, ← qrest_ge]
  calc _ = 513 / 512 * R * (2 ^ k.e)⁻¹ + (a * (q * (2 ^ k.b)⁻¹ + qrest q g U) + 1 * (3 * qcollRest U)) := by ring
    _ ≤ 513 / 512 * R * (2 ^ k.e)⁻¹ + (a * (q * (2 ^ k.b)⁻¹ + qrest q g U) + a * (3 * qcollRest U)) := by
      gcongr; rcases ha with rfl | rfl <;> norm_num
    _ = _ := by ring

theorem qverifiable (d : QDev ι S X M k.e) (good') :
    QVerifiable ((S.lower ι).play good' (Qrom M)) (S.lower ι) (X.lower ι) k (w + 2) := by
  obtain ⟨j, e, c, ok, cL, cB, cF, cV, εs, εk, H, a4, z⟩ := h.unpack
  have one : ∀ (R : ℕ) (n : Count) {U} x, x = 0 ∨ x = S.nOut * cV * n.finish → n.work + x ≤ U →
      ∀ a : ℕ, a = 1 ∨ a = 2 →
      513 / 512 * R * (2 ^ k.e)⁻¹ + (n.hash + x + cL * n.load + n.finish : ℕ) ^ 3 / 2 ^ num(digestBits - 14)
        + a * εs (n.hash + x + cL * n.load) n.load n.start n.finish
        + 2 * ClientHyp.key εk cL cB cF (n.hash + x) n.load n.start n.finish ≤
        k.qtries R + a * k.qsessions n.start (n.light (w + 2)) U := fun R n U x hx hU a ha =>
    have ⟨k1, k2, k3⟩ := z n U x hx hU
    sum_le _ le_rfl k3 (k1.trans (qrest_mono n w)) k2 ha
  have two : ∀ y : ℝ≥0∞, y ≤ 2 * y := fun _ => le_mul_of_one_le_left' (by norm_num)
  have v : ∀ {R U} {n : Count}, n.work + 2 ^ 14 * n.finish + R ≤ U →
      n.work + S.nOut * cV * n.finish ≤ U := fun {R U n} hU => by
    have := Nat.mul_le_mul_right n.finish a4; omega
  refine ⟨fun R A n U a hU => ?_, fun R A n U a hU => ?_, fun R A n U a hU => ?_,
    fun R A n U a hU => ?_, fun R m b b' A n U hb hb' a hU => ?_, fun R m D len A n U hD a hU => ?_⟩
  · have := one R n _ (.inr rfl) (v hU) 1 (.inl rfl)
    simp only [Nat.cast_one, one_mul] at this
    exact (verifAdv_up S e R A).trans_le ((H.verifAdv_le (Closed.envUp c (envAt a)) d R).trans
      ((add_le_add le_rfl (two _)).trans this))
  · have := one R n _ (.inr rfl) (v hU) 1 (.inl rfl)
    simp only [Nat.cast_one, one_mul] at this
    exact (uniqAdv_up S e R A).trans_le ((H.uniqAdv_le (Closed.envUp c (envAt a)) d R).trans
      ((add_le_add le_rfl (two _)).trans this))
  · have := one R n (U := U) 0 (.inl rfl) (by omega) 1 (.inl rfl)
    simp only [Nat.cast_one, one_mul] at this
    exact (simAdv_up S e X true R A).trans_le
      ((H.simAdv_exact_le (Closed.envUp c (envAt a)) d R).trans this)
  · have b : ∀ x, EnvBound (Prod.fst <$> wrap (pairs x) (upA ι j A) ([], fun _ => none))
        n.hash n.load n.start n.finish := fun x =>
      have p := envBound_pairs (a.hash.upA c)
        (a.load.mono_weight fun q => by cases q <;> simp [Pop2.calls, Pop2.wLoad, Cli.wLoad]).upA
        ((a.start.mono_weight (v := Pop2.wReq) fun q => by
          cases q <;> simp [Pop2.calls, Pop2.wReq, Cli.wStart]).upA)
        (a.finish.mono_weight fun q => by cases q <;> simp [Pop2.calls, Pop2.wFin, Cli.wFinish]).upA
        x ([], fun _ => none)
      EnvBound.map ⟨p.hash, p.load, Calls.wrap (calls_pairs x (fun _ => le_rfl)
        (fun _ _ _ _ _ _ _ _ _ => le_rfl) fun _ _ _ _ => le_rfl) a.start.upA _, p.finish⟩ _
    exact (popriv2Adv_up S e R A).trans_le ((adv_le_of_close (H.close_of_exact (b false) (b true)
      d R (pop2_canonSt H.avg (fun O o => (H.sim O o).1.marked) _))).trans
      (one R n (U := U) 0 (.inl rfl) (by omega) 2 (.inr rfl)))
  · have := H.batch_close (a.hash.upA c)
      (a.load.mono_weight fun q => by cases q <;> simp [Batch.calls, Batch.wLoad, Cli.wLoad]).upA
      (a.start.mono_weight fun q => by cases q <;> simp [Batch.calls, Batch.wStart, Cli.wStart]).upA
      (a.finish.mono_weight fun q => by cases q <;> simp [Batch.calls, Batch.wFinish, Cli.wFinish]).upA
      d R hb hb'
    rw [← withBatch_up e, ← withBatch_up e] at this
    exact (adv_le_of_close this).trans (one R n (U := U) 0 (.inl rfl) (by omega) 2 (.inr rfl))
  · have := one R n (U := U) 0 (.inl rfl) (by omega) 1 (.inl rfl)
    simp only [Nat.cast_one, one_mul] at this
    have u : (S.lower ι).unlinkProb R D m A = S.unlinkProb R D m (upA ι j A) := by
      simp only [unlinkProb, ← withClients_down ι S, downA_map, downA_wrap, unlink_down, downA_upA e]
    refine u.trans_le ((H.unlink_le hD h.nOut (a.hash.upA c)
      (a.load.mono_weight fun q => by cases q <;> simp [Unlink.calls, Unlink.wLoad, Cli.wLoad]).upA
      (a.start.mono_weight fun q => by cases q <;> simp [Unlink.calls, Unlink.wStart, Cli.wStart]).upA
      (a.finish.mono_weight fun q => by cases q <;> simp [Unlink.calls, Unlink.wFinish, Cli.wFinish]).upA
      d R).trans (add_le_add le_rfl (le_trans ?_ this)))
    rw [add_comm, add_comm (ClientHyp.key ..), ← add_assoc]
    exact add_le_add le_rfl (two _)

end QBundle

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N)
  {S : Scheme (TQ C N) (TR C N) Leak} {X : S.ClientSim}
  {good : Bytes → Bytes → Comp (TQ C N) (TR C N) Bool} {M : Reg Bytes}

theorem Setting.qbundle {reply again cF cV b w ε} (hk : ∀ H, T.Ok H → S.KeyLaws H)
    (hh : ∀ H, T.Ok H → S.HonestLaws X reply again H) (hw : ∀ H, T.Ok H → X.Width H) (few : X.Few)
    (hd : ∀ H, S.Derives H) (hC : S.Costs X (2 ^ 41) (2 ^ 9) (2 ^ 38) (2 ^ 9) cF cV)
    (hn : cF ≤ 32 ∧ cV ≤ 4 ∧ 0 < S.nOut ∧ S.nOut ≤ 31)
    (laws : ∀ H, (S.lower T.β.lower).Consistent H ∧ (S.lower T.β.lower).Verifies H ∧
      (X.lower T.β.lower).Names H ∧ (X.lower T.β.lower).NamesShort H)
    (hs : S.SimCore X (T.qmodel M) ε) (hε : ∀ qH qL qS qF h U, Counts w qH qL qS qF h U →
      ε qH qL qS qF ≤ qS * (2 ^ b)⁻¹ + qrest qS h U)
    (hb : ∀ H k, S.Generated H k → Gives H (badKey T.W T.Good k.2) false)
    (fit : S.FitCore X (T.qmodel M) (badKey T.W T.Good)
      fun qH qL qS qF => qsimFit b qH qS (qsimU qH qL qS qF))
    (bind : S.KeyCore (T.qmodel M) (fun _ _ => pure true) Claim.bindBound)
    (key : ∀ (A : Env (T.qmodel M) Leak Unit) qH qL qS qF h U, EnvBound A qH qL qS qF →
      Counts w (qH + 2 ^ 10 * qL) qL qS qF h U → S.keyAdv good A ≤ qrest 0 h U) :
    QBundle T.β.lower S X good M b w where
  up := ⟨askStr, askStr_lower T.β, askStr_qbound⟩
  laws := laws
  nOut := hn.2.2.1
  hyp := ⟨T.Ok, _, _, _, _, ε, _, .of (T.qpointwise M) hk hh hw few hC hs bind, by norm_num,
    by norm_num, by nlinarith [hn.1, hn.2.1, hn.2.2.2], by nlinarith [hn.2.1, hn.2.2.2], hε,
    fun _ _ _ h => (bind_le (by omega)).trans (half_le _)⟩
  pop A qH qK qU qE qF qV qS qN a := ⟨_, by have := Nat.mul_le_mul_right (qF + qV) hn.2.1; omega,
    popriv1_fit (T.qpointwise M) (fun H _ => hd H) hh (fun H _ => hb H) fit hC a⟩
  key := key

end Sylvanite.Final
