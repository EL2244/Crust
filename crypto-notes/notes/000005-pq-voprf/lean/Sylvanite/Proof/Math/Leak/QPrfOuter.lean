import Sylvanite.Spec.Math.Leak.QPrfOuter
import Sylvanite.Proof.Math.Leak.QPrfTellSpends
import Sylvanite.Proof.Math.Leak.QPrfTellReal
import Sylvanite.Proof.Math.Leak.QPrfGoals
import Sylvanite.Proof.Math.Leak.QClients
import Sylvanite.Proof.Math.Quantum.PrfPwClaims
import Sylvanite.Proof.Math.Leak.ClientSmallZero
/-! The outer steps of the quantum PRF proof for the parties with the leakage of the code. -/
open ENNReal
namespace Sylvanite.Final.QPrfL
open Model Scheme Bridge Suites QPrf Setting Leak
open Quantum hiding hon
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (L : N.Shows) (T : Setting C N)
  {M : Reg Bytes} {α : Type}

theorem free_afterTag (r t n l) : (afterTag T.W r t n l).Cost Quantum.wStr 0 := by
  unfold afterTag; split
  exacts [(free_liftR _).map _, .pure ..]

theorem freePublicL : FreePublic (T.LL L) (T.EL L) Quantum.wStr where
  validate := (free_typed T.W T.Good _).validate
  start := Leak.free_start L T.W T.Good
  finish := Leak.free_finish L T.W T.Good
  reply _ := free_liftR _
  again _ _ _ _ := (free_liftR _).map _
  verdict _ _ _ _ _ := by
    dsimp only [LL, Leak.lastT]; split_ifs
    exacts [(free_afterTag T ..).map _, .pure ..]

theorem free_serversK (q s) : ((typK L T).fresh.servers q s).Cost Quantum.wStr 0 := by
  have f := free_typed T.W T.Good (partiesK L T.W)
  have on : ∀ {β} i (d : β) c, (∀ a b, Cost Quantum.wStr (c a b) 0) → ((typK L T).fresh.onKey s i d c).Cost Quantum.wStr 0 :=
    fun i d c h => by unfold onKey; split; exacts [(h ..).map _, .pure ..]
  have rq : ∀ sk pk t xs, ((typK L T).fresh.request sk pk t xs).Cost Quantum.wStr 0 := fun _ _ _ _ =>
    (f.validate ..).bind0 fun ⟨_, o⟩ => by cases o; exacts [.pure .., (f.blind ..).map _]
  have ev : ∀ k t r, ((typK L T).fresh.blindEval k t r).Cost Quantum.wStr 0 := fun _ _ _ => free_liftR _
  cases q <;> simp only [servers]
  case key src =>
    refine Cost.bind0 ?_ ?_
    · rcases src with _ | ⟨j, l⟩
      · exact (Cost.coin ..).map _
      · simp only [newSeed]; split
        exacts [.pure .., (Cost.coin ..).bind0 fun _ => (Cost.coin ..).bind0 fun _ => .pure ..]
    · rintro ⟨_ | sd, s⟩
      · exact .pure ..
      refine Cost.bind0 ?_ fun _ => .pure ..
      show Cost _ ((typK L T).keyGen sd) 0
      simp only [typK, typed]; split
      exacts [.pure .., free_liftR _]
  case corrupt => exact on _ _ _ fun _ _ => .pure ..
  case upkeep => exact on _ _ _ fun _ _ => by first | exact (free_liftR _).map _ | exact Cost.map ((free_liftR _).map _) _
  case eval => exact on _ _ _ fun _ _ => (ev ..).map _
  case value => exact on _ _ _ fun _ _ => ((free_liftR _).map _).map _
  case check => exact on _ _ _ fun _ _ => (free_liftR _).map _
  case session =>
    refine on _ _ _ fun _ _ => Cost.map ((rq ..).bind0 ?_) _
    rintro ⟨_, _ | ⟨req, st⟩⟩
    · exact .pure ..
    refine (ev ..).bind0 ?_
    rintro ⟨_, _ | resp⟩
    exacts [.pure .., (f.finalize ..).bind0 fun _ => .pure ..]
  case start => exact (on _ _ _ fun _ _ => rq ..).bind0 fun _ => .pure ..
  case finish => split; exacts [(f.finalize ..).map _, .pure ..]

noncomputable abbrev slimL (u : ℕ) {M : Model (TQ C N) (TR C N)} (B : M.Adv Srv (Srv.Ans Shown) α) :=
  (T.SL L).slim (T.LL L) (T.XL L) (T.EL L) u B

theorem tell_slim (u) (B : (T.qmodel M).Adv Srv (Srv.Ans Shown) α) :
    (retell T.W).tell [] (slimL L T u (T.hat B)) = newKeys u >>= restL L T B :=
  Retell.tell_newKeys ..

theorem real_hat (u) (B : (T.qmodel M).Adv Srv (Srv.Ans Shown) α) :
    (typK L T).fresh.real ((retell T.W).tell [] (slimL L T u B)) =
      (typK L T).fresh.real (newKeys u >>= restL L T B) := by
  have e : ∀ Λ, liftT (M := T.qmodel M) (M₁ := qrom (TR C N) (T.regI M)) (G := Srv)
      (RG := Srv.Ans Λ) (viaProg (Final.apart T.β)) = viaStep (Final.apart T.β) := fun _ => by
    funext x L
    rcases x with (o | q | q) | g <;> rfl
  have a := liftT_slim (M := T.qmodel M) (M₁ := qrom (TR C N) (T.regI M)) (f := viaProg (Final.apart T.β))
    (freePublicL L T) (fun c hc t => viaProg_hon _ T.β.lower hc t) u B []
  have b := Retell.liftT_tell (retell T.W) (M := T.qmodel M) (M₁ := qrom (TR C N) (T.regI M))
    (f := viaProg (Final.apart T.β)) (fun _ _ _ => free_afterTag T ..)
    (fun c hc t => viaProg_hon _ T.β.lower hc t) [] (slimL L T u B) []
  rw [a, e, e] at b
  refine (run_map' ..).trans ((congrArg _ (serve_apart T.β (free_serversK L T) _ _)).trans
    ((run_map' ..).symm.trans ?_))
  exact congrArg (fun A => (typK L T).fresh.real (M := qrom (TR C N) (T.regI M)) A)
    (b.trans (tell_slim L T u B))

variable {Q' : Type} {R' : Q' → Type} [DecidableEq Q'] [∀ q, Fintype (R' q)] [∀ q, Nonempty (R' q)]

abbrev SlimCoreL (X₀ : QSim (TR C N) R' (T.regI M) ℕ) (d ε : ℝ≥0∞) (u : ℕ)
    (B : (T.qmodel M).Adv Srv (Srv.Ans Shown) α) : Prop :=
  Amp d ε ((typK L T).fresh.real (newKeys u >>= restL L T B))
    ((typK L T).ideal X₀.simulator (newKeys u >>= restL L T B))

/-- What the outer steps need of a suite. -/
structure OuterL (b : ℕ) : Prop where
  cores : T.QLeakCores L b
  det : ∀ s, (Leak.keyGen L s).Det
  last : (T.SL L).LastCosts (T.LL L) (T.XL L) (T.EL L) 0 (2 ^ 10) 4
  kdf : ∀ M, (T.SL L).KdfCore (T.qmodel M) fun T u => (8 * u * (T + u) : ℕ) / 2 ^ num(digestBits / 2)
  p : 2 ^ num(fpBits) ≤ P.p

variable {L T} {X₀ : QSim (TR C N) R' (T.regI M) ℕ} {d ε ε' : ℝ≥0∞} {u : ℕ}

theorem amp_via (hX : X₀.Steady) {B : (T.qmodel M).Adv Srv (Srv.Ans Shown) α} (hu : Calls B Srv.wKey u)
    (near : Close ε' ((T.SL L).real B) ((typK L T).fresh.real (newKeys u >>= restL L T B)))
    (core : SlimCoreL L T X₀ d ε u B) :
    Amp d (ε + ε') ((T.SL L).real B) ((T.SL L).ideal (qviaSim (Final.apart T.β) T.β.lower
      ((T.SL L).extend (T.LL L) (T.XL L) (T.EL L) u ((retell T.W).sim X₀)).simulator) B) := fun F => by
  rw [ideal_qviaSim, ideal_extend _ _ _ _ (Retell.steady _ hX) (viaAdv_calls _ _ hu),
    Retell.ideal_sim (S := typK L T) (S' := T.SL L) _ rfl rfl rfl hX, ← add_assoc]
  erw [tell_slim]
  exact (near F).1.trans (add_le_add (core F) le_rfl)

theorem start_capL (ck t lens) (h : lens.length ≠ (T.SL L).nOut) :
    ((T.XL L).start ck t lens).Ends (·.2 = none) := by
  simp only [XL, Leak.clientSim]; split
  · rw [if_pos (.inl h)]; exact .pure _ rfl
  · exact .pure _ rfl

theorem qboundL {A : (Qrom M).Adv Srv (Srv.Ans Shown) α} {n} (h : AtServers A n) :
    SrvBound (M := T.qmodel M) (upA T.β.lower askStr A)
      n.hash n.key n.upkeep n.eval n.value n.check n.session n.close :=
  ⟨h.hash.upA askStr_qbound, .upA (h.key.mono_weight (by simp)), .upA (h.upkeep.mono_weight (by simp)),
    .upA (h.eval.mono_weight (by simp)), .upA (h.value.mono_weight (by simp)),
    .upA (h.check.mono_weight (by simp)), .upA (h.session.mono_weight (by simp)),
    .upA (h.close.mono_weight (by simp))⟩

theorem pwBoundL {A : (Qrom M).Adv Pw (Pw.Ans Shown) Bytes} {n} (a : Within A Pw.srvCalls Pw.cliCalls n) :
    PwBound (M := T.qmodel M) (upA T.β.lower askStr A) n.hash n.key n.upkeep n.eval n.value n.check
      n.session n.close n.load n.start n.finish := by
  refine ⟨a.hash.upA askStr_qbound, .upA (a.key.mono_weight ?_), .upA (a.upkeep.mono_weight ?_),
    .upA (a.eval.mono_weight ?_), .upA (a.value.mono_weight ?_), .upA (a.check.mono_weight ?_),
    .upA (a.session.mono_weight ?_), .upA (a.close.mono_weight ?_), .upA (a.load.mono_weight ?_),
    .upA (a.start.mono_weight ?_), .upA (a.finish.mono_weight ?_)⟩ <;>
  intro q <;> cases q <;> exact le_rfl

theorem zero_le {q u n U : ℕ} (h : q + 6 * n + 7 ≤ U) : Claim.zeroBound q u n ≤ qcollRest U := by
  simp only [Claim.zeroBound, qcollRest, div_eq_mul_inv, inv_two_pow num(digestBits - 14) 14 rfl]
  calc _ ≤ 9 * (U : ℝ≥0∞) ^ 3 * kap := by unfold kap; gcongr
    _ = U ^ 3 * (9 * kap) := by ring
    _ ≤ _ := by gcongr; norm_num

namespace OuterL
variable {k : Numbers} (h : OuterL L T k.b) {qH qU qE qF qV qS qN U : ℕ}
  {B : (T.qmodel M).Adv Srv (Srv.Ans Shown) α}
include h

theorem slimmed (b : SrvBound B qH u qU qE qF qV qS qN) :
    Slimmed (restL L T B) (qH + 2 ^ 10 * qE + qF + 5 * qV + (2 ^ 38 + 2 ^ 12) * qS + 2 ^ 5 * qN) qE
      (qF + qV + P.nMain * qS) := by
  obtain ⟨cF, hF, hC⟩ := h.cores.costs
  have c : ∀ {w n}, Calls B w n → Calls (T.hat B) w n := fun h => viaAdv_calls _ _ h
  have n1 := Nat.mul_le_mul_right qS h.cores.main.2
  have n3 := Nat.mul_le_mul_right qS hF
  have n4 := Nat.mul_le_mul_right qN hF
  have v := slimRest_value' (L := T.LL L) (E := T.EL L) start_capL (c b.value) (c b.check) (c b.session)
  refine ⟨fun m => Retell.calls_tell _ (slimRest_slim ..) _, fun m => Cost.mono (Retell.hashes_tell _ (c := 1)
    (fun _ _ _ => T.wL_afterTag under_one ..) (slimRest_hashes hC ⟨h.last.reply, h.last.again, h.last.verdict⟩
      ⟨viaAdv_hashes _ _ b.hash, c b.key, c b.upkeep, c b.eval, c b.value, c b.check, c b.session,
        c b.finish⟩ _) (v _) (qV := 0) (Cost.mono_weight ?_ (slimRest_slim ..)) _) ?_,
    fun m => Retell.calls_tell _ (slimRest_eval (c b.eval) _) _, fun m => Retell.calls_tell _ (v _) _⟩
  · rintro (_ | q)
    · exact le_rfl
    · cases q <;> simp [Srv.wCheck, Srv.wFat]
  · change _ + 1 * (_ + P.nMain * qS + 0) ≤ _
    nlinarith

end OuterL
end Sylvanite.Final.QPrfL
