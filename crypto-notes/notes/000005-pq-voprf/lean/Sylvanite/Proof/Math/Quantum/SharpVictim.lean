import Sylvanite.Spec.Suite
import Sylvanite.Proof.Math.Quantum.PrfLight
import Sylvanite.Proof.Math.Quantum.PrfPwClaims
import Sylvanite.Proof.Math.Quantum.QTight
import Sylvanite.Spec.Final.QClaimsSharp
/-! The victim's client when honest provers do not count. -/
open ENNReal
set_option maxRecDepth 8000
namespace Sylvanite
namespace Final
open Quantum hiding hon
open Model Scheme Bridge Seeding Suite
open Sylvanite.Comp hiding pure

section generic
variable {Q Leak G α σ : Type} {R : Q → Type} {RG : G → Type} {M : Model Q R} {ν : Q → ℕ}

theorem Model.Lite.call (q : G) : Lite ν (call q : M.Adv G RG (RG q)) 0 := Cost.ask _

theorem Model.Lite.alone {c : M.Prog α} {n} (h : c.Cost (Sum.elim M.cost ν) n) :
    Lite ν (alone c : M.Adv G RG α) n := Cost.subst (fun _ => Cost.ask ..) h

theorem cost_serve_lite {h : ∀ q, σ → Comp Q R (RG q × σ)} {w} (hk : ∀ q s, (h q s).Cost ν (w q))
    {A : M.Adv G RG α} {n m} (h₁ : Lite ν A n) (h₂ : Calls A w m) (s : σ) :
    (serve h A s).Cost (Sum.elim M.cost ν) (n + m) := by
  refine Cost.sim ?_ (Cost.add h₁ h₂) s
  rintro ((e | q) | q) s
  · exact Cost.map (Cost.ask ..) _
  · exact Cost.map (Cost.ask (w := Sum.elim M.cost ν) (.inr q)) _
  · exact (Cost.subst (w' := Sum.elim M.cost ν) (fun _ => Cost.ask _) (hk q s)).mono (Nat.le_add_left _ _)

variable {S : Scheme Q R Leak} {X : S.ClientSim} {cKey cLoad cBlind cEval cFin cVal c : ℕ}
  {A : M.Adv Pw (Pw.Ans Leak) Bytes} {qH qK qU qE qF qV qS qN mL mS mF : ℕ} (hν : ∀ q, ν q ≤ 1)
  (hC : S.Costs X cKey cLoad cBlind cEval cFin cVal)
include hν hC

theorem Scheme.mute_lite (hs : ∀ k t l, (X.start k t l).Cost ν c) (x q s) :
    (X.mute.pwClient x q s).Cost ν (cLoad * q.wLoad + c * q.wStart + cFin * q.wFinish) := by
  have up : ∀ {β n} {p : Comp Q R β}, p.QBound n → p.Cost ν n := fun h => h.mono_weight hν
  rcases q with l | ⟨k, t, _⟩ | ⟨j, r⟩
  · exact (up (cost_mute hC x (.load l) s)).mono (by simp [Cli.wLoad, Cli.wStart, Cli.wFinish])
  · simp only [pwClient, clients, Cli.wLoad, Cli.wStart, Cli.wFinish, mul_zero, mul_one, add_zero,
      zero_add]
    split
    exacts [(hs ..).bind (m := 0) fun _ => .pure .., .pure ..]
  · exact (up (cost_mute hC x (.finish j r) s)).mono (by simp [Cli.wLoad, Cli.wStart, Cli.wFinish])

theorem Scheme.blank_lite (hs : ∀ k t l, (X.start k t l).Cost ν c)
    (h : PwBound A qH qK qU qE qF qV qS qN mL mS mF) (v) :
    Lite ν (wrap (blankVictim X) A v) (qH + (cLoad * mL + c * mS + cFin * mF)) := by
  refine Lite.wrap (fun q v => ?_) (h.hash.lite hν) (((h.load.smul cLoad).add (h.start.smul c)).add
    (h.close.smul cFin)) _
  cases hq : q.isCli with
  | false =>
    rw [show blankVictim X q v = X.mute.victim q v by cases q <;> first | rfl | cases hq]
    exact Cost.mono (cost_victim (w := fun _ => 0) _ ⟨by simp, by simp, by simp⟩ (fun _ => rfl) q hq v)
      (by cases q <;> simp [Pw.srvW])
  | true =>
    obtain ⟨q, rfl⟩ : ∃ q', q = .cli q' := by cases q <;> first | exact ⟨_, rfl⟩ | cases hq
    exact (Lite.hon (mute_lite hν hC hs ..)).map _

theorem Scheme.servers_lite (hb : ∀ k t xs, (S.blind k t xs).Cost ν c) (q : Srv) (s) :
    (S.servers q s).Cost ν (wEvery cKey cLoad c cEval cFin cVal q) := by
  have up : ∀ {β n} {p : Comp Q R β}, p.QBound n → p.Cost ν n := fun h => h.mono_weight hν
  have rq : ∀ sk pk t xs, (S.request sk pk t xs).Cost ν (cLoad + c) := fun _ _ _ _ =>
    (up (hC.validate ..)).bind fun ⟨_, o⟩ => by cases o; exacts [.pure .., (hb ..).map _]
  have on : ∀ {β n} i (d : β) {k}, (∀ sk pk, (k sk pk).Cost ν n) → (S.onKey s i d k).Cost ν n :=
    fun i d k h => by unfold onKey; split; exacts [(h ..).map _, .pure ..]
  cases q with
  | session i t xs b =>
    refine Cost.mono (n := cLoad + c + (cEval + cFin)) ?_
      (by simp [wEvery, wServe, Srv.wSession, Srv.wEval]; omega)
    refine on _ _ fun sk pk => Cost.map (c := S.session sk pk t xs) ?_ _
    refine (rq sk pk t xs).bind ?_
    rintro ⟨_, _ | ⟨req, st⟩⟩
    · exact .pure ..
    refine (up (hC.blindEval ..)).bind ?_
    rintro ⟨_, _ | resp⟩
    exacts [.pure .., (up (hC.finalize ..)).bind (m := 0) fun _ => .pure ..]
  | start i t xs =>
    exact ((on _ _ fun _ _ => rq ..).bind (m := 0) fun _ => .pure ..).mono
      (by simp [wEvery, Srv.wSession]; omega)
  | _ => exact (up (cost_servers_all hC _ s)).mono (by simp [wEvery, Srv.wSession])

theorem Scheme.outer_lite (hb : ∀ k t xs, (S.blind k t xs).Cost ν c)
    (h : PwBound A qH qK qU qE qF qV qS qN mL mS mF) (v) : Lite ν (wrap S.outerVictim A v)
      (qH + ((1 + cKey) * qK + cKey * qU + cEval * (qE + qS) + cVal * (qF + qV)
        + (cLoad + c + cFin) * qS + cFin * qN)) := by
  have e : ∀ q s, q.isCli = false → S.outerVictim (M := M) q s = (fun o => (o.1.1, o.1.2, o.2)) <$>
      alone (serve S.servers (S.victim q s.1) s.2) := fun q s hq => by
    cases q <;> first | rfl | cases hq
  refine Lite.wrap (w := Pw.srvW (wEvery cKey cLoad c cEval cFin cVal)) (fun q s => ?_)
    (h.hash.lite hν) ?_ _
  · cases hq : q.isCli with
    | false =>
      rw [e q s hq]
      refine (Lite.alone ((cost_serve_lite (servers_lite hν hC hb) (n := 0) ?_ (cost_victim _
        ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩ (fun _ => rfl) q hq _) _).mono
        (by simp))).map _
      exact Cost.mono (cost_victim (w := fun _ => 0) _ ⟨by simp, by simp, by simp⟩ (fun _ => rfl) q hq _)
        (by cases q <;> simp [Pw.srvW])
    | true =>
      obtain ⟨q, rfl⟩ : ∃ q', q = .cli q' := by cases q <;> first | exact ⟨_, rfl⟩ | cases hq
      cases q
      exacts [(Lite.call _).map _, (Lite.call _).map _, ((Lite.call _).map _).map _]
  · refine ((((((h.key.smul (1 + cKey)).add (h.upkeep.smul cKey)).add
      ((h.eval.add h.session).smul cEval)).add ((h.value.add h.check).smul cVal)).add
      (h.session.smul (cLoad + c + cFin))).add (h.finish.smul cFin)).mono_weight fun q => ?_
    cases q <;> exact le_rfl

omit hC in
/-- `ClientHyp.sim_close` from a simulation bound that also takes the weighted count. -/
theorem Scheme.ClientHyp.sim_lite {ok good cL cB cF cV εs εk} (H : ClientHyp S X M ok good cL cB cF cV εs εk)
    {B : Env M Leak α} {qH g qL qS qF} (b : EnvBound B qH qL qS qF) (l : Lite ν B g) {δ}
    (core : ∀ (B' : Env M Leak α), EnvBound B' (qH + cL * qL) qL qS qF → Lite ν B' (g + cL * qL) →
      Calls B' Cli.wShort 0 → Close δ (S.withClients ⊤ B') ((S.simulated X false).withClients ⊤ B')) :
    Close (δ + 2 * ClientHyp.key εk cL cB cF qH qL qS qF) (S.withClients ⊤ B)
      ((S.simulated X false).withClients ⊤ B) := by
  have m : Close δ (S.withCanon ⊤ B) ((S.simulated X false).withCanon ⊤ B) := by
    rw [withCanon_eq H.avg, withCanon_eq H.avg]
    refine core _ ((S.envBound_unshort b H.costs.stored _).map _) (Cost.map ?_ _)
      ((S.short_unshort B _).map _)
    refine Lite.wrap (w := fun q => cL * Cli.wLoad q) (fun q s => ?_) l (b.load.smul cL) _
    rcases q with (⟨pk, r⟩ | ⟨sh, r⟩) | ⟨k, t, x⟩ | ⟨j, r⟩ <;> simp only [unshort]
    · exact ((Lite.call _).map _).mono (Nat.zero_le _)
    · split_ifs
      · exact ((Lite.hon ((H.costs.stored sh r).mono_weight hν)).map _).mono (by simp [Cli.wLoad])
      · exact Cost.pure ..
    · exact ((Lite.call _).map _).mono (Nat.zero_le _)
    · exact ((Lite.call _).map _).mono (Nat.zero_le _)
  exact (((H.real_canon b ⊤).trans m).trans (H.sim_canon b false ⊤).symm).mono (le_of_eq (by ring))
end generic

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {T : Setting C N} {M : Reg Bytes}

/-- Simulation in which only the queries that can reach the key proof's oracle count for key
soundness. -/
def Setting.SimKey (T : Setting C N) (b : ℕ) : Prop :=
  ∀ (M : Reg Bytes) {α : Type} (A : Env (T.qmodel M) ℕ α) qH g qL qS qF, EnvBound A qH qL qS qF →
    Lite (C.seeding N).wKey A g → Calls A Cli.wShort 0 →
    Close (qsimFit b qH qS (qsimU qH qL qS qF) +
        (34 * (qsimH g qL : ℝ≥0∞) ^ 2 / 2 ^ num(level) + (qsimH g qL : ℝ≥0∞) ^ 3 / 2 ^ num(digestBits - 13)))
      (T.sch.withClients ⊤ A) ((T.sch.simulated T.sim false).withClients ⊤ A)

theorem key_hat {G RG α} {B : (T.qmodel M).Adv G RG α} {n} (h : Lite (C.seeding N).wKey B n) :
    Lite (C.seeding N).wKey (viaAdv (Final.apart T.β) T.β.lower B) n := by
  refine (Cost.sim ?_ h _).map _
  rintro ((o | q | q) | g) L
  · refine Cost.liftL (((Final.apart T.β).step_cost (.inl o) L).mono_weight ?_ |>.mono ?_)
    · rintro ((_ | _) | _); exacts [le_rfl, le_rfl, wKey_le _ _]
    · cases o <;> exact le_rfl
  · refine Cost.liftL (((Final.apart T.β).step_cost (M := M) (.inr q) L).mono_weight ?_)
    rintro ((_ | _) | _); exacts [le_rfl, le_rfl, wKey_le _ _]
  · exact (Cost.ask _).map _
  · exact (Cost.ask _).map _

theorem Setting.QSimHyp.simKey {b c cv ε} (h : T.QSimHyp b c cv ε) : T.SimKey b :=
  fun M _ A qH g qL qS qF hA hl h0 => by
  have hB := bound_apart T.β hA
  have := h.claim _ ((·.bind (toClaim T.W)) <$> midClaimant T.W T.Good
      (viaAdv (Final.apart T.β) T.β.lower A)) (g + 2 ^ 9 * qL) _
    (Cost.map (Cost.map (cost_serve_lite ?_ (key_hat hl) (hB.load.smul (2 ^ 9)) _) _) _)
    ((cost_midClaimant T.Good h.session h.validate hB (h.calls ..)).map _)
  · rw [bind_map_left] at this
    refine (close_apart T.W T.Good T.β T.faithful hA (q_simOf T.Good (fun _ => rfl) h.session
      T.det_checkKey h.validate hB (viaAdv_calls _ _ h0) (h.calls ..) this)).mono ?_
    have := h.nums
    have d : Claim.keyErr cv (g + 2 ^ 9 * qL) ≤ _ :=
      Nizk.dl192_sq_le (U := qsimH g qL) (by unfold qsimH; omega)
    grw [← h.sum_le, ← d]
    exact le_of_eq (by ring)
  have q := key_fullOnly (S := bodied T.W T.Good (midBody T.Good))
    (qb_validate (Good := T.Good) T.W h.validate) (key_blindW T.W _) (key_finalize T.W T.Good)
  rintro (l | ⟨k, t, xs⟩ | ⟨j, r⟩) s
  · exact (q _ _).map _
  · refine Cost.bind' (n := 0) ?_ (fun _ => (q _ _).map _) (by simp)
    cases s.1.keys[k]?.bind id
    exacts [.pure _ _, key_test ..]
  · exact (q _ _).map _

theorem Setting.key_blind (T : Setting C N) (k t xs) :
    (T.sch.blind k t xs).Cost (C.seeding N).wKey 0 :=
  .bind' (.coin _ 0) (fun rnd => Cost.map (Cost.liftR ((keyFree_attempts T.W).blind k t xs rnd)) _) le_rfl

namespace Setting
variable {b : ℕ} (ho : T.Outer b) {B : (T.qmodel M).Adv Pw (Pw.Ans ℕ) Bytes}
  {qH qK qU qE qF qV qS qN mL mS mF : ℕ} (h : PwBound B qH qK qU qE qF qV qS qN mL mS mF)
include ho h

theorem blank_lite (v) :
    Lite wLite (wrap (blankVictim T.sim) B v) (qH + 2 ^ 9 * mL + mS + 2 ^ 5 * mF) := by
  obtain ⟨cF, hF, hC⟩ := ho.cores.costs
  have := Nat.mul_le_mul_right mF hF
  exact Cost.mono (Scheme.blank_lite wLite_le hC T.lite_start h v) (by omega)

theorem pwPrf_lite (g p) : Lite wLite (pwPrf T.sim g p B) (qH + 2 ^ 9 * mL + mS + 2 ^ 5 * mF) :=
  (blank_lite ho h _).map _

end Setting

namespace Setting
variable {k : Numbers} (ho : T.Outer k.b) (ht : T.QTightCores k.b) (hk : T.SimKey k.b)
  {A : (Qrom M).Adv Pw (Pw.Ans ℕ) Bytes} {n : Count} {U : ℕ}
  (a : Within A Pw.srvCalls Pw.cliCalls n) (w : n.work ≤ U)
include ho ht hk a w

theorem victim_le (f : Bytes × T.sch.Victim × T.sch.Servers → Bool) :
    T.sch.simAdv T.sim false ⊤ (f <$> wrap T.sch.outerVictim
      (upA T.β.lower askStr A : (T.qmodel M).Adv ..) ({}, {})) ≤ k.qvictim n U := by
  obtain ⟨cF, hF, hC⟩ := ho.cores.costs
  have p := Outer.pwBound (T := T) a
  have b₀ := pwEnv_bound hC p 0 0
  have b : EnvBound (f <$> wrap T.sch.outerVictim
      (upA T.β.lower askStr A : (T.qmodel M).Adv ..) ({}, {})) _ _ _ _ :=
    ⟨(Cost.unmap b₀.hash).map _, (Cost.unmap b₀.load).map _, (Cost.unmap b₀.start).map _,
      (Cost.unmap b₀.finish).map _⟩
  have l := (outer_lite (C.seeding N).wKey_le hC T.key_blind p ({}, {})).map f
  obtain ⟨ok, cL, cB, cF', cV, εs, εk, H, a1, a2, a3, -, -, hk'⟩ := (ht.bundle M).hyp
  refine (adv_le_of_close (H.sim_lite (C.seeding N).wKey_le b l fun B' x y z =>
    hk M B' _ _ _ _ _ x y z)).trans ?_
  have n1 := Nat.mul_le_mul_right n.load a1
  have n2 := Nat.mul_le_mul_right n.start a2
  have n3 := Nat.mul_le_mul_right n.finish a3
  have n4 := Nat.mul_le_mul_right n.session hF
  have n5 := Nat.mul_le_mul_right n.close hF
  rw [Count.work] at w
  simp only [Nat.add_mul _ cF n.session] 
  generalize hg : qsimH _ n.load = g
  have g1 : g ≤ n.light 13 := by rw [← hg]; unfold qsimH Count.light; omega
  have g2 : g ≤ U := by rw [← hg]; unfold qsimH; omega
  grw [fit_le (U := U) (g := U) (by omega) (by unfold qsimU; omega), ClientHyp.key,
    hk' _ _ U (by omega)]
  have c1 : (g : ℝ≥0∞) ≤ n.light 13 := by exact_mod_cast g1
  have c2 : (g : ℝ≥0∞) ≤ U := by exact_mod_cast g2
  have c3 : (34 : ℝ≥0∞) * g ^ 2 / 2 ^ num(level) ≤ 35 * (n.light 13 : ℕ) ^ 2 / 2 ^ num(level) := by
    gcongr; norm_num
  have c4 : (g : ℝ≥0∞) ^ 3 / 2 ^ num(digestBits - 13) ≤ U ^ 3 / 2 ^ num(digestBits - 13) := by gcongr
  grw [c3, c4]
  simp only [Numbers.qvictim, Numbers.qsessions, qcollRest, div_eq_mul_inv, inv_two_pow num(digestBits - 14) 14 rfl,
    inv_two_pow num(digestBits - 16) 16 rfl, inv_two_pow num(digestBits - 13) 13 rfl]
  have : (2 * 2 ^ 13 + 2 * 2 ^ 14 : ℝ≥0∞) ≤ 2 ^ 16 := by norm_num
  calc _ = n.start * (2 ^ k.b)⁻¹ + n.start * (n.start + 2 ^ num(digestBits / 2 - 128)) * (2 ^ num(digestBits / 2 - 17))⁻¹ +
        35 * (n.light 13 : ℕ) ^ 2 * (2 ^ num(level))⁻¹ + U ^ 3 * ((2 * 2 ^ 13 + 2 * 2 ^ 14) * kap) +
        n.start * U * (2 ^ num(digestBits / 2 - 9))⁻¹ := by ring
    _ ≤ _ := by gcongr

theorem pwSim_sharp (g p) :
    T.sch.simAdv T.sim false ⊤ (T.sch.pwEnv g p (upA T.β.lower askStr A : (T.qmodel M).Adv ..)) ≤
      k.qvictim n U := victim_le ho ht hk a w _

theorem pwSim₁_sharp (g p) :
    T.sch.simAdv T.sim false ⊤ (T.sch.pwEnv₁ g p (upA T.β.lower askStr A : (T.qmodel M).Adv ..)) ≤
      k.qvictim n U := victim_le ho ht hk a w _
end Setting
end Final

namespace Suites
open Final
protected theorem _root_.Sylvanite.SuiteId.q_simKey (s : SuiteId) : s.setting.SimKey s.qsimBits := by
  obtain ⟨_, _, h⟩ := s.qsimHyp; exact h.simKey
end Suites
end Sylvanite
