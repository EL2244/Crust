import Sylvanite.Spec.Suite
import Sylvanite.Proof.Math.Leak.QPrfClaims
import Sylvanite.Proof.Math.Quantum.SharpSearch
/-! The outer steps with separate counts for the parties with leakage. -/
open ENNReal
set_option maxRecDepth 8000
set_option linter.unusedSectionVars false
namespace Sylvanite
open Sylvanite.Comp hiding pure bind

namespace Final
open Quantum hiding hon
open Model Scheme
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes}

/-- `Setting.SimKey` with leakage. -/
def Setting.SimKeyL (T : Setting C N) (L : N.Shows) (b : ℕ) : Prop :=
  ∀ (M : Reg Bytes) {α : Type} (A : Env (T.qmodel M) Leak.Shown α) qH g qL qS qF,
    EnvBound A qH qL qS qF → Lite (C.seeding N).wKey A g → Calls A Cli.wShort 0 →
    Close (qsimFit b qH qS (qsimU qH qL qS qF) +
        (34 * (qsimH g qL : ℝ≥0∞) ^ 2 / 2 ^ num(level) + (qsimH g qL : ℝ≥0∞) ^ 3 / 2 ^ num(digestBits - 13)))
      ((T.SL L).withClients ⊤ A) (((T.SL L).simulated (T.XL L) false).withClients ⊤ A)

theorem Setting.SimKeyL.anti {T : Setting C N} {L b b'} (h : T.SimKeyL L b') (e : b ≤ b') :
    T.SimKeyL L b := fun M _ A _ _ _ _ _ x y z =>
  (h M A _ _ _ _ _ x y z).mono (add_le_add (qsimFit_anti e ..) le_rfl)
end Final

namespace Leak
open Final Quantum Nizk Scheme Suite Seeding Bridge Function

theorem q_simKey {P : Params} {C : Consts P} {N : Proofs P C.hashes} {L : N.Shows} (T : Setting C N)
    (hW : ∀ x, T.W.input x = x.1) (hL : L.Ok) {cp : ℕ}
    (hp : ∀ st K wit y r, (N.proveCl st K wit y r).QBound cp) {δ : ℕ → ℝ≥0∞}
    (hS : SessionNear L T.Good (Near.qrom _ _) δ) {b : ℕ}
    (he : ∀ B, δ B ≤ (2 ^ b)⁻¹ + 65 * epsQzk (B + 32 * cp) + (2 ^ 113)⁻¹)
    (hn : P.blindTries = 32 ∧ P.nMain ≤ 64 ∧ T.cvk ≤ 500 ∧ cp ≤ 2 ^ 33)
    (hc : ClaimCore₂ C N T.Good
      fun h U => Claim.keyErr T.cvk h + 9 * (U + 6 + P.nMain : ℕ) ^ 3 / 2 ^ num(digestBits)) :
    T.SimKeyL L b := fun M _ A qH g qL qS qF hA hl h0 => by
  have f := (free_typed T.W T.Good (parties L T.W)).simulated (X := clientSim L T.W T.Good)
    (free_start L T.W T.Good) (free_finish L T.W T.Good) (fun _ _ _ _ => free_liftR _) false
  have hB := bound_apart T.β hA
  have := hc _ ((·.bind (claimOf T.W)) <$> claimer L T.W T.Good
      (viaAdv (Final.apart T.β) T.β.lower A)) _ _ (Cost.map (Cost.map
    (cost_serve_lite (track_key L T.W T.Good T.costPk _) (key_hat hl) (hB.load.smul _) _) _) _)
    ((claimer_cost T.W T.Good hL hp T.costPk hB).map (·.bind (claimOf T.W)))
  rw [bind_map_left] at this
  have h3 := sim_of_claim _ _ (Model.Pointwise.qrom _ _) (Focus.qrom _) T.W_ok hW hL hp T.costPk
    (blindHop_qrom _ _ _) hS hB (viaAdv_calls _ _ h0) this
  simp only [withClients, Model.run_map'] at h3 ⊢
  erw [serve_apart T.β ((free_typed T.W T.Good _).clients ⊤), serve_apart T.β (f.clients ⊤)]
  refine h3.mono ?_
  have a₁ : (T.cvk + 4) * qL ≤ 2 ^ 9 * qL := by gcongr; omega
  rw [add_comm (Claim.keyErr ..), ← add_assoc]
  exact add_le_add (fit_le T he hn) (dl192_sq_le (by unfold qsimH; omega))

end Leak

namespace Leak
open Final Quantum Nizk Suite Seeds Words Consts
variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P}

theorem q_simKey_of (T : Setting C (proofs C.hashes c k)) (hW : ∀ x, T.W.input x = x.1) {hc : c.Ok}
    {εpk εx εT code} {u₁ u₂ zk n b : ℕ}
    (h : (C.full c k).ClientHyp (hc.sim (H := C.hashes)) T.Good c.cp T.cvk (epsZkCl zk) εpk
      (u₁ / 2 ^ 116) (u₂ / 2 ^ 116) εx εT)
    (hZ : (hc.sim (H := C.hashes)).QZK code (fun _ _ _ => True) c.cp fun n => (2 ^ zk)⁻¹ + epsQzk n)
    (hst : (hc.sim (H := C.hashes)).Steady code)
    (hz : (C.simPlus k hc).QZK (C.codePlus k hc) (fun _ _ _ => True) c.cp
      fun T => ((2 : ℝ≥0∞) ^ zk)⁻¹ + epsQzk T)
    (hL : C.Long (c.nCoins * 256) n)
    (hcl : ClaimCore₂ C (proofs C.hashes c k) T.Good
      fun h U => Claim.keyErr T.cvk h + 9 * (U + 6 + P.nMain : ℕ) ^ 3 / 2 ^ num(digestBits))
    (hu : (C.full c k).Tries (u₁ + u₂ + 1 + u₂ + 1) b)
    (hn : (P.blindTries = 32 ∧ P.nMain ≤ 64 ∧ T.cvk ≤ 500 ∧ c.cp ≤ 2 ^ 33) ∧ 116 ≤ zk ∧ 17 ≤ b ∧
      b ≤ 116 ∧ c.nCoins ≤ 2 ^ 136 ∧ 2 ^ num(fpBits) ≤ P.p) :
    T.SimKeyL (shows _ c k) (b - 1) := by
  obtain ⟨hn, hzk, hb, hb', hnc, hq⟩ := hn
  have hp : ∀ st K w y r, ((proofs C.hashes c k).proveCl st K w y r).QBound c.cp :=
    fun st _ _ _ r => qbound_prove _ st _ r
  have hS := sessionNear_geo (𝒩 := Near.qrom _ _) (φ := fun T' => (C.full c k).failMax 0 +
      (epsZkCl zk 0 + u₂ / 2 ^ 116) + ((2 ^ zk)⁻¹ + epsQzk T' + u₂ / 2 ^ 116) + c.nCoins * (2 ^ 256)⁻¹)
    (Consts.attemptNearPlus_qrom h hz) (blindLaw hc hL) h.short (shows_ok ..) hp fun T' ck tag x hx =>
      Near.rare_qrom (.sample _ _ _ fun t => (cost_attempt (shows_ok ..) hp).map _) fun M L ψ hs => by
        have a := qle_of_RC (M := M) (TL := T') (TK := 0) (dummyTry_RC (blindLaw hc hL) (shows_ok ..)
          (fun _ _ _ _ => rfl) ck tag x) _ .pure (fun _ => .pure _ _) isFail isFail_le L ψ hs
        rw [bind_pure', bind_pure', add_mul] at *
        exact a.trans (add_le_add (dummy_fails hZ h.zk hst h.short hx L ψ hs) le_rfl)
  have he : ∀ B, geo ((C.full c k).failMax 0 + (epsZkCl zk 0 + u₂ / 2 ^ 116) +
      ((2 ^ zk)⁻¹ + epsQzk (B + P.blindTries * c.cp) + u₂ / 2 ^ 116) + c.nCoins * (2 ^ 256)⁻¹)
      P.blindTries * (2 * ((2 ^ zk)⁻¹ + epsQzk (B + P.blindTries * c.cp) + u₂ / 2 ^ 116) +
        u₁ / 2 ^ 116 + 2 * (c.nCoins * (2 ^ 256)⁻¹ + u₂ / 2 ^ 116)) ≤
      ((2 : ℝ≥0∞) ^ (b - 1))⁻¹ + 65 * epsQzk (B + 32 * c.cp) + (2 ^ 113)⁻¹ := fun B => by
    have t := tries_q (e := epsQzk (B + 32 * c.cp) + c.nCoins * (2 ^ 256)⁻¹) (u₂ := u₂)
      (hu.double (u' := u₁ + 4 * u₂ + 2) (by omega) hb hb') hzk (by omega) (by omega) hn.1
    have m : (65 : ℝ≥0∞) * (c.nCoins * (2 ^ 256)⁻¹) ≤ (2 ^ 113)⁻¹ := by
      rw [← mul_assoc]
      exact two_pow_inv_le (a := 256) _ 143 (by exact_mod_cast (by omega : 65 * c.nCoins ≤ 2 ^ 143)) rfl
    rw [mul_add 65, ← add_assoc (2 ^ (b - 1))⁻¹] at t
    refine le_trans ?_ (t.trans (add_le_add le_rfl m))
    have z : ((2 : ℝ≥0∞) ^ zk)⁻¹ ≤ (2 ^ 116)⁻¹ := ENNReal.inv_le_inv.2 (by gcongr; norm_num)
    rw [show B + P.blindTries * c.cp = B + 32 * c.cp by rw [hn.1]]
    refine mul_le_mul' (le_of_eq (by congr 1; ring)) ?_
    grw [z]
    simp only [div_eq_mul_inv]
    push_cast
    exact le_of_eq (by ring)
  exact q_simKey T hW (shows_ok ..) hp hS he hn hcl

end Leak

namespace Suites
open Final Leak Nizk Quantum
protected theorem _root_.Sylvanite.SuiteId.leak_simKey (s : SuiteId) : s.setting.SimKeyL (shows _ s.cl s.key) (s.simBits - 1) :=
  q_simKey_of s.setting (fun _ => rfl) s.client (s.cl_qzk _) (Hvzk.sysSim_steady _ _) s.qzkPlus
    s.long (Claim.claimCore₂_closed s.keyOk s.good (by cases s <;> decide +kernel))
    s.simTries (by cases s <;> decide +kernel)
end Suites

namespace Final.QPrfL
open Quantum hiding hon
open Model Scheme Bridge Suite Suite.QPrf QPrf Leak Setting
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {L : N.Shows} {T : Setting C N}
  {M : Reg Bytes} {α : Type}

theorem lite_startL (k t l) : ((T.XL L).start k t l).Cost wLite 1 := by
  dsimp only [XL, Leak.clientSim]; split
  swap; · exact .pure _ _
  split_ifs
  · exact .pure _ _
  refine Cost.map (Cost.liftR (lite_lift (Cost.bind (n := 1) (m := 0) (Cost.ask _) fun r => ?_))) _
  split
  swap; · exact .pure _ _
  exact (Cost.coin _ 0).bind (m := 0) fun _ => (lite_cl _).bind (m := 0) fun _ => .pure _ _

theorem key_blindL (k t xs) : ((T.SL L).blind k t xs).Cost (C.seeding N).wKey 0 :=
  .bind' (.coin _ 0) (fun rnd => Cost.map (Cost.liftR ((keyFree L T.W).blind k t xs rnd)) _) le_rfl

theorem lite_tell {Q R Leak Leak'} {M : Model Q R} (ρ : Retell Q R Leak Leak') {ν : Q → ℕ}
    (hν : ∀ q, ν q ≤ 1) {c qH qF qV} (hc : ∀ r t n, (ρ.look r t n).QBound c)
    {A : M.Adv Srv (Srv.Ans Leak') α} (h : Lite ν A qH) (hF : Calls A Srv.wValue qF)
    (hV : Calls A Srv.wCheck qV) (s) : Lite ν (ρ.tell s A) (qH + c * (qF + qV)) := by
  refine (Lite.wrap (fun q s => ?_) h ((hF.add hV).smul c) s).map _
  have l := fun i t n => Lite.hon (M := M) (RG := Srv.Ans Leak)
    ((ρ.cost_looked hc s i t n).mono_weight hν)
  cases q
  case value =>
    exact ((l ..).bind (m := 0) fun _ => (Lite.call _).map _).mono (by simp [Srv.wValue, Srv.wCheck])
  case check =>
    exact ((l ..).bind (m := 0) fun _ => (Lite.call _).map _).mono (by simp [Srv.wValue, Srv.wCheck])
  all_goals exact ((Lite.call _).map _).mono (Nat.zero_le _)

section
variable {k : Numbers} (h : OuterL L T k.b) {qH qL u qU qE qF qV qS qN g U : ℕ}
  {B : (T.qmodel M).Adv Srv (Srv.Ans Shown) α} (b : SrvBound B qH u qU qE qF qV qS qN)
include h b

theorem lightL (hL : Lite wLite B qL) :
    Light (restL L T B) (qL + 2 ^ 10 * qE + qF + 5 * qV + 3 * 2 ^ 10 * qS + 2 ^ 5 * qN) qE
      (qF + qV + P.nMain * qS) := by
  have s := OuterL.slimmed h b
  obtain ⟨cF, hF, hC⟩ := h.cores.costs
  have c : ∀ {w n}, Calls B w n → Calls (T.hat B) w n := fun h => viaAdv_calls _ _ h
  have n1 := Nat.mul_le_mul_right qS h.cores.main.2
  have n3 := Nat.mul_le_mul_right qS hF
  have n4 := Nat.mul_le_mul_right qN hF
  have v := slimRest_value' (L := T.LL L) (E := T.EL L) start_capL (c b.value) (c b.check) (c b.session)
  refine ⟨s.slim, fun m => Cost.mono (lite_tell _ wLite_le (c := 1)
    (fun _ _ _ => T.wL_afterTag under_one ..) (slimRest_lite wLite_le hC
      ⟨h.last.reply, h.last.again, h.last.verdict⟩ lite_startL
      ⟨viaAdv_hashes _ _ b.hash, c b.key, c b.upkeep, c b.eval, c b.value, c b.check, c b.session,
        c b.finish⟩ (lite_hat hL) _) (v _) (qV := 0) (Cost.mono_weight ?_ (slimRest_slim ..)) _) ?_,
    s.eval, s.value⟩
  · rintro (_ | q)
    · exact le_rfl
    · cases q <;> simp [Srv.wCheck, Srv.wFat]
  · change _ + 1 * (_ + P.nMain * qS + 0) ≤ _
    simp only [add_mul]; omega

theorem near_fitL
    (hg : qH + 2 ^ 42 * (u + qU) + 2 ^ 10 * (qE + qS) + 2 ^ 4 * (qF + qV) + 2 ^ 9 ≤ g)
    (hU : qH + 2 ^ 42 * (u + qU) + 2 ^ 11 * qE + 2 ^ 4 * (qF + qV) + (2 ^ 40 + 2 ^ 11) * qS
      + 2 ^ 8 * qN + 2 ^ 10 ≤ U) :
    Close (k.qmade qS g U + derived u U) ((T.SL L).real B)
      ((typK L T).fresh.real (newKeys u >>= restL L T B)) := by
  obtain ⟨cF, hF, hC⟩ := h.cores.costs
  obtain ⟨ε, hs, -⟩ := h.cores.sim
  have hn : (T.SL L).nOut ≤ 31 := h.cores.main.2
  have hL := h.cores.ok
  have h0 := h.cores.tries
  have hl := h.cores.lens
  have z := q_zeroCore (T.permits_leak (L := L)) h.p M
  rw [← real_hat]
  refine ((real_slim_fit ⟨T.qpointwise M, fun H o => ⟨lastLaws_leak o, sessionLaw_leak hL h0 hl _,
    echoLaw_leak hL h0 hl, startLaw_leak hL h0, fun _ _ ⟨s, hs, l, h⟩ =>
      (honestLaws_leak hL h0 hl).loads s hs l _ _ h, (honestLaws_leak hL h0 hl).consistent⟩,
    hC, h.kdf M, hs M, z⟩ (fun _ _ => generated_fit (T.plain_leak hL) hl) (h.cores.fit M) b).trans
      (real_tell (T.qpointwise M) hL h.det hl hC z (slim_thin ..)
      (slim_srvBound hC ⟨h.last.reply, h.last.again, h.last.verdict⟩ start_capL b))).mono ?_
  have n1 := Nat.mul_le_mul_right qS hn
  have n2 := Nat.mul_le_mul_right qN hn
  have n3 := Nat.mul_le_mul_right qS hF
  have n4 := Nat.mul_le_mul_right qN hF
  refine (add_le_add (add_le_add (add_le_add (kdf_derived (U := U) (by omega))
    (Final.fit_le (U := U) (g := g) (by omega) (by unfold qsimU; omega))) (zero_le (U := U) ?_))
    (zero_le (U := U) ?_)).trans ?_
  · simp only [Nat.add_mul _ _ qS, Nat.add_mul _ _ qN, Nat.mul_right_comm _ 4]
    omega
  · simp only [Nat.add_mul _ _ qS]
    omega
  simp only [Numbers.qmade, qcollRest, div_eq_mul_inv, inv_two_pow num(digestBits - 14) 14 rfl,
    inv_two_pow num(digestBits - 16) 16 rfl, inv_two_pow num(digestBits - 13) 13 rfl]
  have : (2 ^ 13 + 2 * 2 ^ 14 : ℝ≥0∞) ≤ 2 ^ 16 := by norm_num
  calc _ = qS * (2 ^ k.b)⁻¹ + qS * (qS + 2 ^ num(digestBits / 2 - 128)) * (2 ^ num(digestBits / 2 - 17))⁻¹ + qS * g * (2 ^ num(digestBits / 2 - 9))⁻¹ +
        U ^ 3 * ((2 ^ 13 + 2 * 2 ^ 14) * kap) + derived u U := by ring
    _ ≤ _ := by gcongr
end

section
variable {b : ℕ} (ho : OuterL L T b) {B : (T.qmodel M).Adv Pw (Pw.Ans Shown) Bytes}
  {qH qK qU qE qF qV qS qN mL mS mF : ℕ} (h : PwBound B qH qK qU qE qF qV qS qN mL mS mF)
include ho h

theorem pwPrf_liteL (g p) :
    Lite wLite (pwPrf (T.XL L) g p B) (qH + 2 ^ 9 * mL + mS + 2 ^ 5 * mF) := by
  obtain ⟨cF, hF, hC⟩ := ho.cores.costs
  have := Nat.mul_le_mul_right mF hF
  exact (Cost.mono (Scheme.blank_lite wLite_le hC lite_startL h _) (by omega)).map _
end

variable {k : Numbers} (ho : OuterL L T k.b) (hk : T.SimKeyL L k.b)
  {A : (Qrom M).Adv Pw (Pw.Ans Shown) Bytes} {n : Count} {U : ℕ}
  (a : Within A Pw.srvCalls Pw.cliCalls n) (w : n.work ≤ U)
include ho hk a w

theorem victim_leL (f : Bytes × (T.SL L).Victim × (T.SL L).Servers → Bool) :
    (T.SL L).simAdv (T.XL L) false ⊤ (f <$> wrap (T.SL L).outerVictim
      (upA T.β.lower askStr A : (T.qmodel M).Adv ..) ({}, {})) ≤ k.qvictim n U := by
  obtain ⟨cF, hF, hC⟩ := ho.cores.costs
  have p := pwBoundL (T := T) a
  have b₀ := pwEnv_bound hC p 0 0
  have b : EnvBound (f <$> wrap (T.SL L).outerVictim
      (upA T.β.lower askStr A : (T.qmodel M).Adv ..) ({}, {})) _ _ _ _ :=
    ⟨(Cost.unmap b₀.hash).map _, (Cost.unmap b₀.load).map _, (Cost.unmap b₀.start).map _,
      (Cost.unmap b₀.finish).map _⟩
  have l := (outer_lite (C.seeding N).wKey_le hC key_blindL p ({}, {})).map f
  obtain ⟨ok, cL, cB, cF', cV, εs, εk, H, a1, a2, a3, -, -, hk'⟩ := (ho.cores.bundle M).hyp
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

end Final.QPrfL
end Sylvanite
