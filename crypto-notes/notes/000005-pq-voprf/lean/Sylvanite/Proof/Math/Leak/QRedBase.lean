import Sylvanite.Spec.Leak.QRed
import Sylvanite.Proof.Math.Leak.QSharpClaims
import Sylvanite.Proof.Math.Quantum.PrfAtSearch
import Sylvanite.Proof.Math.Quantum.SeekFront
import Sylvanite.Proof.Math.Quantum.LeakInst
import Sylvanite.Proof.Math.Leak.QPrfKey
/-! The slim adversary with leakage from a given side table, and the step from KeyGen. -/
open ENNReal
set_option maxRecDepth 8000
set_option linter.unusedSectionVars false
namespace Sylvanite.Final.QPrfL
open Sylvanite.Comp hiding pure
open Quantum hiding hon
open Model Scheme Bridge Suite Suite.QPrf QPrf Leak Setting Function
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (L : N.Shows) (T : Setting C N)
  {M : Reg Bytes} {α : Type}

/-- `restL` with the side table started at `Λ`. -/
noncomputable def restFromL (Λ : Log _ T.β.SideR) (B : (T.qmodel M).Adv Srv (Srv.Ans Shown) α) :
    Rest (T.regI M) α := fun m => T.hatFrom Λ (restSL L T B m)

theorem liftT_via (Λ) : liftT (M := T.qmodel M) (M₁ := qrom (TR C N) (T.regI M)) (G := Srv)
    (RG := Srv.Ans Λ) (viaProg (Final.apart T.β)) = viaStep (Final.apart T.β) := by
  funext x L
  rcases x with (o | q | q) | g <;> rfl

theorem restFromL_eq (Λ) (B : (T.qmodel M).Adv Srv (Srv.Ans Shown) α) : restFromL L T Λ B =
    (retell T.W).after ((T.SL L).slimRest (T.LL L) (T.XL L) (T.EL L) (T.hatFrom Λ B)) := by
  funext m
  have a := liftT_slimRest (M := T.qmodel M) (M₁ := qrom (TR C N) (T.regI M))
    (f := viaProg (Final.apart T.β)) (freePublicL L T) (fun c hc t => viaProg_hon _ T.β.lower hc t) B
    (m.map (retell T.W).given) Λ
  have b := Retell.liftT_tell (retell T.W) (M := T.qmodel M) (M₁ := qrom (TR C N) (T.regI M))
    (f := viaProg (Final.apart T.β)) (fun _ _ _ => free_afterTag T ..)
    (fun c hc t => viaProg_hon _ T.β.lower hc t) m
    ((T.SL L).slimRest (T.LL L) (T.XL L) (T.EL L) B (m.map (retell T.W).given)) Λ
  rw [a, liftT_via, liftT_via] at b
  exact b

theorem restFromL_nil (B : (T.qmodel M).Adv Srv (Srv.Ans Shown) α) :
    restFromL L T [] B = restL L T B := restFromL_eq ..

variable {L T}

theorem OpenedL.focusedFrom {u n} {D : (T.qmodel M).Adv Srv (Srv.Ans Shown) α} (h : OpenedL u n D) (Λ) :
    Focused u n (restFromL L T Λ D) := by
  rw [restFromL_eq]
  obtain ⟨k, rfl, hk⟩ := h
  have e : T.hatFrom Λ (opening srv u n k) = opening srv u n fun m s => T.hatFrom Λ (k m s) := by
    refine (congrArg (Prod.fst <$> ·) (sim_opening (M := T.qmodel M)
      (M' := qrom (TR C N) (T.regI M)) (h := viaStep (Final.apart T.β)) (fun _ => rfl) u n k)).trans ?_
    simp only [opening, map_bind]
    rfl
  intro m hm
  refine ⟨_, (congrArg ((retell T.W).tell m) ((congrArg ((T.SL L).slimRest _ _ _ · _) e).trans
    (slim_opening _ _ _ (by simpa using hm) _))).trans (Retell.tell_corrupts ..), fun s => ?_⟩
  exact Retell.calls_tell _ ((Calls.wrap (calls_slimCall _ Srv.wCorrupt (a := 0) (fun _ _ _ => le_rfl)
    (fun _ _ => le_rfl) (by simp) _) (hatFrom_calls (hk _ _)) _).map _) _

theorem hard_restFromL {u} {D : (T.qmodel M).Adv Srv (Srv.Ans Shown) α} (hu : Calls D Srv.wKey u) {E p}
    (h : (T.SL L).Hard D E p) (Λ) : (typK L T).Hard (newKeys u >>= restFromL L T Λ D) E p := by
  have : (T.SL L).Hard (slimL L T u (T.hatFrom Λ D)) E p := by
    intro _ _ _ _ _ M' Y
    have := h M' (Simulator.pre (M := T.qmodel M) (viaProg (Final.apart T.β)) Λ
      ((T.SL L).fronting (T.LL L) (T.XL L) (T.EL L) u Y))
    have e := Scheme.ideal_pre (M := T.qmodel M) (M₁ := qrom (TR C N) (T.regI M))
      (viaProg (Final.apart T.β)) (T.SL L) Λ ((T.SL L).fronting (T.LL L) (T.XL L) (T.EL L) u Y) D
    rw [liftT_via] at e
    exact (congrArg (Pr · E) (e.trans (ideal_fronting _ _ _ _ _ (hatFrom_calls hu)))).ge.trans this
  rw [restFromL_eq, ← Retell.tell_newKeys]
  intro _ _ _ _ _ M' Y
  exact Retell.hard (S := typK L T) (retell T.W) rfl rfl rfl this M' Y

section
variable {b : ℕ} (h : OuterL L T b) {qH qL u qU qE qF qV qS qN : ℕ}
  {B : (T.qmodel M).Adv Srv (Srv.Ans Shown) α} (a : SrvBound B qH u qU qE qF qV qS qN)
include h a

theorem OuterL.slimBoundS (m) : SlimBound (restSL L T B m)
    (qH + 2 ^ 10 * qE + qF + 5 * qV + (2 ^ 38 + 2 ^ 12) * qS + 2 ^ 5 * qN) qU qE
    (qF + qV + P.nMain * qS) := by
  obtain ⟨cF, hF, hC⟩ := h.cores.costs
  have n1 := Nat.mul_le_mul_right qS h.cores.main.2
  have n3 := Nat.mul_le_mul_right qS hF
  have n4 := Nat.mul_le_mul_right qN hF
  have v := slimRest_value' (L := T.LL L) (E := T.EL L) start_capL a.value a.check a.session
  refine ⟨Retell.calls_tell _ (slimRest_slim ..) _, Cost.mono (Retell.hashes_tell _ (c := 1)
    (fun _ _ _ => T.wL_afterTag under_one ..) (slimRest_hashes hC
      ⟨h.last.reply, h.last.again, h.last.verdict⟩ a _) (v _) (qV := 0)
      (Cost.mono_weight ?_ (slimRest_slim ..)) _) ?_, Retell.calls_tell _ (slimRest_upkeep a.upkeep _) _,
    Retell.calls_tell _ (slimRest_eval a.eval _) _, Retell.calls_tell _ (v _) _⟩
  · rintro (_ | q)
    · exact le_rfl
    · cases q <;> simp [Srv.wCheck, Srv.wFat]
  · change _ + 1 * (_ + P.nMain * qS + 0) ≤ _
    simp only [add_mul]; omega

theorem lite_restSL (hL : Lite wLite B qL) (m) : Lite wLite (restSL L T B m)
    (qL + 2 ^ 10 * qE + qF + 5 * qV + 3 * 2 ^ 10 * qS + 2 ^ 5 * qN) := by
  obtain ⟨cF, hF, hC⟩ := h.cores.costs
  have n1 := Nat.mul_le_mul_right qS h.cores.main.2
  have n3 := Nat.mul_le_mul_right qS hF
  have n4 := Nat.mul_le_mul_right qN hF
  have v := slimRest_value' (L := T.LL L) (E := T.EL L) start_capL a.value a.check a.session
  refine Cost.mono (lite_tell _ wLite_le (c := 1)
    (fun _ _ _ => T.wL_afterTag under_one ..) (slimRest_lite wLite_le hC
      ⟨h.last.reply, h.last.again, h.last.verdict⟩ lite_startL a hL _) (v _) (qV := 0)
      (Cost.mono_weight ?_ (slimRest_slim ..)) _) ?_
  · rintro (_ | q)
    · exact le_rfl
    · cases q <;> simp [Srv.wCheck, Srv.wFat]
  · change _ + 1 * (_ + P.nMain * qS + 0) ≤ _
    simp only [add_mul]; omega

theorem lightFromL (hL : Lite wLite B qL) (Λ) :
    Light (restFromL L T Λ B) (qL + 2 ^ 10 * qE + qF + 5 * qV + 3 * 2 ^ 10 * qS + 2 ^ 5 * qN) qE
      (qF + qV + P.nMain * qS) :=
  ⟨fun m => hatFrom_calls (h.slimBoundS a m).slim, fun m => lite_hatFrom (lite_restSL h a hL m) Λ,
    fun m => hatFrom_calls (h.slimBoundS a m).eval, fun m => hatFrom_calls (h.slimBoundS a m).value⟩
end

variable {kept : Kept C N} {u : ℕ} {d : (C.suite N).ServerKey}
  {Xk : (C.suite N).pk.Sim} {Y : PMF Xk.Z} {rs : P.MatA → PMF (C.suite N).H.RA}
  {K cc cv : ℕ} [Nonempty (Fin (C.suite N).P.m)] (h : PrfHyp T Xk Y rs K cc cv)

include h in
theorem total_atK {z} (hz : KeyStep L T kept z (1 / 2 ^ 256)) {M : Reg (Q₂ C N)}
    {F : Family C N (u + 1) M} {q n : ℕ} {x g : ℝ≥0∞}
    (hb : ∀ n ks ks', Like n ks ks' → F ks n = F ks' n)
    (hq : ∀ ks i, (F ks i).Cost (weight 1 (Sum.elim (fun _ => 1) fun _ => 0)) q)
    (a1 : (u + 1) * z + q + 256 ≤ n) (hv : (afterK L T kept d F).Steps K n x g) :
    rt (Ex (phaseK L T (u + 1)) F.total) ≤ rt (u + 1 : ℕ) * (rt (K * (x + (g + 1) / 2 ^ num(level))) +
      (1 / 2 ^ 103 + n / 2 ^ num(digestBits / 2 - 12) + n ^ 2 / 2 ^ num(fpBits / 2 - 12))) := by
  obtain ⟨r, c, -, -, -, hn, -⟩ := h.key
  have ht : P.keyTries = 256 := hn.tries
  refine (hz.2.2 F d q hb hq Xk Y rs (PMF.pure (C.suite N).noLogs) _ hv).trans
    (mul_le_mul' le_rfl (le_trans ?_ (small_closedK _ (by omega))))
  exact add_le_add (rt_mono (add_le_add (add_le_add le_rfl (by rw [h.ε, ht]; simp)) le_rfl))
    (qKeyErr_le ht a1)

omit [Nonempty (Fin (C.suite N).P.m)] in
theorem keptLazy_else {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K] (c : Nizk.ClientCfg P K)
    (k : Nizk.KeyCfg P) (pk π p) : (keptLazy C c k pk π p).Cost Seeding.wElse 0 :=
  .bind0 (Cost.ask _) fun _ => .bind0
    (Cost.subst (fun q => Cost.ask (w := Seeding.wElse) (.inr (.inr q))) (Cost.zero _)) fun _ => .pure ..

end Sylvanite.Final.QPrfL
