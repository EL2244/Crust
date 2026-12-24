import Sylvanite.Spec.Suite
import Sylvanite.Proof.Math.Leak.ClientQSuites
import Sylvanite.Proof.Math.Leak.ClientGeo
import Sylvanite.Proof.Math.Quantum.FitClaim
import Sylvanite.Proof.Math.Quantum.FitNum
import Sylvanite.Proof.Math.Quantum.KeyTight
import Sylvanite.Proof.Math.Quantum.ClientSuites
/-! The clients with the leakage of the code, when sessions do not count against the key proof. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Leak
open Sylvanite.Comp hiding pure bind
open Final Quantum Nizk Scheme Suite Seeding Bridge Function
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (L : N.Shows) (W : (C.suite N).Codec)
  (Good : P.PkWit → Prop) {α : Type}

theorem keyFree : (parties L W).KeyFree where
  blind k t xs r := by
    have e : ∀ q : (C.seeding N).XQ, (extra q).Cost (C.seeding N).wPk 0 := fun _ => Cost.ask _
    simp only [parties, blind]
    split
    swap; · exact .pure _ _
    have tp (g) : (hedgeTapes (Z := C.seeding N) g).Cost (C.seeding N).wPk 0 :=
      ((cost_forFin fun a => e (.bseed a g)).mono (m := 0) (by simp)).bind (m := 0) fun σ =>
        (cost_forFin fun a => e (.btape (σ a))).mono (by simp)
    refine .bind (n := 0) (m := 0) ((e _).bind (m := 0) tp) fun ts =>
      Cost.map (key_lift ((key_hash _).bind (m := 0) fun r => ?_)) _
    split
    swap; · exact .pure _ _
    refine (key_points ..).bind (m := 0) fun _ => ?_
    split_ifs
    exacts [.pure _ _, (key_cl _).bind (m := 0) fun _ => .pure _ _]
  finalize _ _ := (key_wFinalize W ..).map _

section zero
variable {w : TQ C N → ℕ} (hw : ∀ {β : Type} {c : (C.suite N).M β}, c.Cost (wPkS _) 0 → (onT c).Cost w 0)
include hw

theorem zero_blindWith (k ck t xs) : (blindWith W k ck t xs).Cost w 0 := by
  unfold blindWith; split
  swap; · exact .pure _ _
  refine (hw (key_hash _)).bind (m := 0) fun raw => ?_
  cases C.hashes.toH raw
  · exact .pure _ _
  refine (hw (key_points ..)).bind (m := 0) fun x => ?_
  split_ifs
  exacts [.pure _ _, (hw (key_cl _)).map _]

theorem zero_test (ck t xs) : (test W Good ck t xs).Cost w 0 := by
  unfold test; split
  swap; · exact .pure _ _
  refine hw ?_
  unfold unfit; split_ifs
  swap; · exact .pure _ _
  refine (key_hash _).bind (m := 0) fun r => ?_
  split
  exacts [(key_points ..).bind (m := 0) fun _ => .pure _ _, .pure _ _]
end zero

theorem track_key {cpk cvk} (hK : N.pk.Costs cpk cvk) (k q s) :
    ((withTries L W Good k).track (test W Good) q s).Cost (C.seeding N).wKey ((cvk + 4) * q.wLoad) := by
  have hw : ∀ {β : Type} {c : (C.suite N).M β}, c.Cost (wPkS _) 0 →
      (onT c).Cost (C.seeding N).wKey 0 := fun h => Cost.liftR (key_lift h)
  have f := key_fullOnly (S := withTries L W Good k) (cL := cvk + 4)
    (fun pk r => Cost.map (Cost.liftR ((loads L W hK.verify).qv pk)) _) (zero_blindWith W hw k)
    (fun st r => by cases st; exacts [.pure _ _, (Cost.liftR ((keyFree L W).finalize ..)).map _])
  rcases q with l | ⟨j, t, xs⟩ | ⟨j, r⟩
  · exact (f _ _).map _
  · refine Cost.bind' (n := 0) ?_ (fun _ => (f _ _).map _) (by simp)
    cases s.1.keys[j]?.bind id
    exacts [.pure _ _, zero_test W Good hw ..]
  · exact (f _ _).map _

theorem track_free (k q s) : ((withTries L W Good k).track (test W Good) q s).Cost wStr 0 := by
  have hw : ∀ {β : Type} {c : (C.suite N).M β}, c.Cost (wPkS _) 0 → (onT c).Cost wStr 0 :=
    fun _ => free_liftR _
  have g := free_typed W Good (partiesTaped W L).freshBlind
  have f : ∀ q s, ((withTries L W Good k).fullOnly q s).Cost wStr 0 := fun q s => by
    have c := Scheme.Free.clients (S := withTries L W Good k)
      ⟨g.validate, g.stored, zero_blindWith W hw k, g.finalize⟩ ⊤
    rcases q with (⟨a, b⟩ | _) | ⟨a, b, d⟩ | ⟨a, b⟩
    exacts [c (.load (.full a b)) s, .pure _ _, c (.start a b d) s, c (.finish a b) s]
  rcases q with l | ⟨j, t, xs⟩ | ⟨j, r⟩
  · exact (f _ _).map _
  · refine Cost.bind' (n := 0) ?_ (fun _ => (f _ _).map _) (by simp)
    cases s.1.keys[j]?.bind id
    exacts [.pure _ _, zero_test W Good hw ..]
  · exact (f _ _).map _

theorem claimOf_key (r c) (h : claimOf W r = some c) : partialInv W.pk (Final.cut r.1) = some c.1 := by
  simp only [claimOf, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨k, hk, _, _, _, _, rfl⟩ := h
  exact hk

variable {L} (T : Setting C N) (hW : ∀ x, T.W.input x = x.1) (hL : L.Ok) {cp : ℕ}
  (hp : ∀ st K wit y r, (N.proveCl st K wit y r).QBound cp) {δ : ℕ → ℝ≥0∞}
  (hS : SessionNear L T.Good (Near.qrom _ _) δ) (M : Reg Bytes)
include hW hL hp hS

theorem q_simCore₂ {εc} (hc : ClaimCore₂ C N T.Good εc) :
    (typed T.W (parties L T.W) T.Good).SimCore (clientSim L T.W T.Good) (T.qmodel M)
      fun qH qL qS qF => blindHopErr C N qH qS + qS * δ (callsT P cp T.cvk qH qL qS qF + 1 + P.nMain)
        + εc (qH + (T.cvk + 4) * qL) (callsT P cp T.cvk qH qL qS qF) := by
  refine simCore_apart L _ _ _ fun A qH qL qS qF hA h0 => ?_
  have := hc _ ((·.bind (claimOf T.W)) <$> claimer L T.W T.Good A) _ _ (Cost.map (Cost.map
    (cost_serve_key (track_key L T.W T.Good T.costPk _) hA.hash (hA.load.smul _) _) _) _)
    ((claimer_cost T.W T.Good hL hp T.costPk hA).map (·.bind (claimOf T.W)))
  rw [bind_map_left] at this
  exact sim_of_claim _ _ (Model.Pointwise.qrom _ _) (Focus.qrom _) T.W_ok hW hL hp T.costPk
    (blindHop_qrom _ _ _) hS hA h0 this

theorem q_fitCore {εc} (hc : ClaimFit T.W T.Good εc) :
    (typed T.W (parties L T.W) T.Good).FitCore (clientSim L T.W T.Good) (T.qmodel M)
      (badKey T.W T.Good) fun qH qL qS qF => blindHopErr C N qH qS +
        qS * δ (callsT P cp T.cvk qH qL qS qF + 1 + P.nMain) + εc (callsT P cp T.cvk qH qL qS qF) := by
  intro α A qH qL qS qF hA h0 hf
  have f := (free_typed T.W T.Good (parties L T.W)).simulated (X := clientSim L T.W T.Good)
    (free_start L T.W T.Good) (free_finish L T.W T.Good) (fun _ _ _ _ => free_liftR _) false
  have b := bound_apart T.β hA
  have h3 := sim_of_claim _ _ (Model.Pointwise.qrom _ _) (Focus.qrom _) T.W_ok hW hL hp T.costPk
    (blindHop_qrom _ _ _) hS b (viaAdv_calls _ _ h0)
    (hc _ _ _ _ (claimOf_key T.W) (claimer_cost T.W T.Good hL hp T.costPk b)
      (fits_apart T.W T.Good T.β hf (track_free L T.W T.Good _)))
  simp only [withClients, Model.run_map'] at h3 ⊢
  rwa [serve_apart T.β ((free_typed T.W T.Good _).clients ⊤), serve_apart T.β (f.clients ⊤)]

omit hW hL hp hS in
theorem fit_le {b qH qL qS qF : ℕ} (he : ∀ B, δ B ≤ (2 ^ b)⁻¹ + 65 * epsQzk (B + 32 * cp) + (2 ^ 113)⁻¹)
    (hn : P.blindTries = 32 ∧ P.nMain ≤ 64 ∧ T.cvk ≤ 500 ∧ cp ≤ 2 ^ 33) :
    blindHopErr C N qH qS + qS * δ (callsT P cp T.cvk qH qL qS qF + 1 + P.nMain) +
      9 * (callsT P cp T.cvk qH qL qS qF + 6 + P.nMain : ℕ) ^ 3 / 2 ^ num(digestBits) ≤
      qsimFit b qH qS (qsimU qH qL qS qF) := by
  obtain ⟨h32, hm, hv, hcp⟩ := hn
  have hop := blindLoss_le (C := C) (N := N) h32 0 (qH := qH) (qS := qS) le_rfl
  rw [blindLoss, mul_zero, mul_zero, mul_zero, add_zero] at hop
  have a₁ : (T.cvk + 4) * qL ≤ 2 ^ 9 * qL := by gcongr; omega
  have a₂ : (2 + 2 * P.nMain + 32 * cp) * qS ≤ 2 ^ 39 * qS := by gcongr ?_ * _; omega
  have a₃ : (1 + P.nMain) * qF ≤ 2 ^ 8 * qF := by gcongr; omega
  rw [callsT, h32]
  generalize ht : qH + ((T.cvk + 4) * qL + (2 + 2 * P.nMain + 32 * cp) * qS + (1 + P.nMain) * qF) = t
  refine le_trans ?_ (qsimFit_ge (c := qS * (2 ^ 113)⁻¹) (n := t + 6 + P.nMain)
    (zk_split (a := 1) (T := t + 1 + P.nMain + 32 * cp) (.inl rfl)
      (fun _ => by unfold qsimU; omega) (by unfold qsimU; omega)) le_rfl (by unfold qsimU; omega))
  grw [blindHopErr, hop, he]
  exact le_of_eq (by ring)

variable {b : ℕ} (he : ∀ B, δ B ≤ (2 ^ b)⁻¹ + 65 * epsQzk (B + 32 * cp) + (2 ^ 113)⁻¹)
  (hn : P.blindTries = 32 ∧ P.nMain ≤ 64 ∧ T.cvk ≤ 500 ∧ cp ≤ 2 ^ 33)
include he hn

theorem q_simTight (hc : ClaimCore₂ C N T.Good
      fun h U => Claim.keyErr T.cvk h + 9 * (U + 6 + P.nMain : ℕ) ^ 3 / 2 ^ num(digestBits)) :
    (typed T.W (parties L T.W) T.Good).SimCore (clientSim L T.W T.Good) (T.qmodel M)
      fun qH qL qS qF => qsimFit b qH qS (qsimU qH qL qS qF) +
        (34 * (qsimH qH qL : ℝ≥0∞) ^ 2 / 2 ^ num(level) + (qsimH qH qL : ℝ≥0∞) ^ 3 / 2 ^ num(digestBits - 13)) :=
  Scheme.SimCore.weaken (@q_simCore₂ _ _ _ _ T hW hL _ hp _ hS M _ hc) fun qH qL qS qF => by
    have a₁ : (T.cvk + 4) * qL ≤ 2 ^ 9 * qL := by gcongr; omega
    rw [add_comm (Claim.keyErr ..), ← add_assoc]
    exact add_le_add (fit_le T he hn) (dl192_sq_le (by unfold qsimH; omega))

theorem q_simFit (hq : 2 ^ num(fpBits) ≤ P.p) :
    (typed T.W (parties L T.W) T.Good).FitCore (clientSim L T.W T.Good) (T.qmodel M)
      (badKey T.W T.Good) fun qH qL qS qF => qsimFit b qH qS (qsimU qH qL qS qF) :=
  Scheme.FitCore.weaken (@q_fitCore _ _ _ _ T hW hL _ hp _ hS M _ (claimFit_closed _ _ T.costPk.det hq))
    fun _ _ _ _ => fit_le T he hn

end Sylvanite.Leak

namespace Sylvanite.Leak
open Sylvanite.Comp hiding pure bind
open Final Quantum Nizk Suite Seeds Words Consts

theorem Near.rare_qrom {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)]
    [∀ q, Nonempty (R q)] {β : Type} {d : Comp Q R (Words × Option β)} {m T f} (hd : d.QBound m)
    (hf : ∀ (M : Reg Q) L ψ, Supp all T L ψ →
      cval (M := M) (Quantum.hon (Prod.snd <$> d)) isFail L ψ ≤ f * nsq ψ) :
    (Near.qrom Q R).Rare d m T f := by
  intro γ ε TL TK g g' hT e h M
  have one : ∀ {g g' : Words × Option β → Comp Q R γ}, (∀ o, o.2 ≠ none → g o = g' o) →
      (∀ o, o.2 = none → QLe (M := M) all ε (TL + m) TK (Quantum.hon (g o)) (Quantum.hon (g' o))) →
      QLe (M := M) all (min f 1 * ε) TL TK (Quantum.hon (d >>= g)) (Quantum.hon (d >>= g')) := by
    intro g g' e h γ K hK v hv L ψ hs
    have a := hf M L ψ (hs.mono hT)
    have b := cval_le (M := M) (Quantum.hon (Prod.snd <$> d)) isFail_le L ψ
    rw [hon_map, cval, sim_map, wp_map] at a b
    rw [qhon_bind, qhon_bind, bind_assoc', bind_assoc', cval_bind, cval_bind]
    refine (wp_mono_always (g := fun o φ => cval (Quantum.hon (g' o.1) >>= K) v o.2 φ +
      ε * Quantum.out isFail o.1.2 φ) ((supp_run all (qhon_cost hd) hs).mono fun o φ ho => ?_)).trans ?_
    · rcases o with ⟨⟨l, _ | x⟩, L'⟩
      · simpa [Quantum.out, isFail] using h (l, none) rfl γ K hK v hv L' φ ho
      · rw [e _ (by simp)]; exact le_self_add
    rw [wp_add, wp_const_mul, mul_comm (min f 1), mul_assoc, min_mul]
    gcongr
    exact le_min a (b.trans_eq (one_mul _).symm)
  exact ⟨one e fun o ho => (h o ho M).1, one (fun o ho => (e o ho).symm) fun o ho => (h o ho M).2⟩

theorem _root_.Sylvanite.Suite.Tries.double {S : Suite} {u u' b : ℕ} (h : S.Tries u b) (hu : u' ≤ 2 * u)
    (hb : 17 ≤ b) (hb' : b ≤ 116) : S.Tries u' (b - 1) := by
  have e : 2 ^ (116 - (b - 1)) = 2 * 2 ^ (116 - b) := by rw [← pow_succ']; congr 1; omega
  rcases h with h | ⟨f, k, h0, h1, h2, h3, h4⟩
  · exact .inl (by rw [e]; nlinarith)
  · exact .inr ⟨f, k, h0, h1, by rw [e]; nlinarith, by omega, h4⟩

variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P}

/-- Both cores, with the expected number of attempts in place of the cap. -/
theorem q_tight (T : Setting C (proofs C.hashes c k)) (hW : ∀ x, T.W.input x = x.1) {hc : c.Ok}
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
      b ≤ 116 ∧ c.nCoins ≤ 2 ^ 136 ∧ 2 ^ num(fpBits) ≤ P.p) (M) :
    ((typed T.W (parties (shows _ c k) T.W) T.Good).SimCore (clientSim _ T.W T.Good) (T.qmodel M)
      fun qH qL qS qF => qsimFit (b - 1) qH qS (qsimU qH qL qS qF) +
        (34 * (qsimH qH qL : ℝ≥0∞) ^ 2 / 2 ^ num(level) + (qsimH qH qL : ℝ≥0∞) ^ 3 / 2 ^ num(digestBits - 13))) ∧
    (typed T.W (parties (shows _ c k) T.W) T.Good).FitCore (clientSim _ T.W T.Good) (T.qmodel M)
      (badKey T.W T.Good) fun qH qL qS qF => qsimFit (b - 1) qH qS (qsimU qH qL qS qF) := by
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
  exact ⟨q_simTight T hW (shows_ok ..) hp hS M he hn hcl,
    q_simFit T hW (shows_ok ..) hp hS M he hn hq⟩

end Sylvanite.Leak

namespace Sylvanite.Suites
open Final Leak Nizk Quantum
set_option maxRecDepth 8000

protected theorem _root_.Sylvanite.SuiteId.leak_q_tight (s : SuiteId) (M) : type_of% (q_tight s.setting (fun _ => rfl) s.client (s.cl_qzk _)
    (Hvzk.sysSim_steady _ _) s.qzkPlus s.long (Claim.claimCore₂_closed s.keyOk
      s.good (by cases s <;> decide +kernel)) s.simTries (by cases s <;> decide +kernel) M) :=
  q_tight s.setting (fun _ => rfl) s.client (s.cl_qzk _) (Hvzk.sysSim_steady _ _) s.qzkPlus
    s.long (Claim.claimCore₂_closed s.keyOk s.good (by cases s <;> decide +kernel))
    s.simTries (by cases s <;> decide +kernel) M

end Sylvanite.Suites
