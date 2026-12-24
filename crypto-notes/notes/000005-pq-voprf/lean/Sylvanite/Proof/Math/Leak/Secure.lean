import Sylvanite.Proof.Math.Leak.Clients
import Sylvanite.Proof.Math.Final.Secure
import Sylvanite.Proof.Math.Final.LazySecure
import Sylvanite.Proof.Math.Uc.LeakNear
import Sylvanite.Spec.Leak.Data
/-! The claims of Spec/Leak/Data.lean for a suite, from its cores. -/
open ENNReal
namespace Sylvanite.Final
open Model Scheme Bridge Suites
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes}

namespace Setting
variable {T : Setting C N} {setup : (C.suite N).OmuAdv → (C.suite N).Setup} {L : N.Shows}
  {kept : Leak.Kept C N} [Nonempty (Fin (C.suite N).P.m)] {k : Numbers}

/-- The one-key bound with the leakage of KeyGen, and the resources of its reduction. -/
def OneBoundL (T : Setting C N) (setup : (C.suite N).OmuAdv → (C.suite N).Setup) (L : N.Shows)
    (kept : Leak.Kept C N) (K : ℝ≥0∞) : Prop :=
  ∀ (A : OneAdv T.model Leak.Shown) qH qE qV U, A.Bounded qH qE qV →
    qH + 2 ^ 10 * qE + 2 * qV + 2 ^ 41 ≤ U →
    let F := T.forger Data.emptyTag (Leak.redKey L T.W kept A)
    (T.SL L).fresh.omuAdv (one A) ≤ K * (setup F).hard 1 + K * U / 2 ^ num(level)
      + U ^ 2 / 2 ^ num(digestBits - 5) + 1 / 2 ^ 200 ∧ F.Bounded U qE qV ∧
      (setup F).redPrf.QBound ((2 * P.nMain + P.nChk) * qE + qV + 1)

theorem serverHypL [DecidableEq (TQ C N)] [∀ q, Fintype (TR C N q)] [∀ q, Nonempty (TR C N q)]
    (c : T.LeakCores L k.b) {k₀ : Numbers} (c₀ : T.ClientCores k₀.b) (s : ServerCores T setup k₀.K)
    (l : T.cLoad + T.cEval ≤ 2 ^ 10)
    (o : OneBoundL T setup L kept k.K) (F₀) :
    ServerHyp (Z := C.suite N) T.β.lower (T.SL L) (T.LL L) (T.XL L) (T.EL L) (asString T.W)
      (setup F₀) (fun A => (T.data setup).base (Leak.redKey L T.W kept A)) k T.Ok isH2
      (simErr k.b) := by
  obtain ⟨cF, hF, hC⟩ := c.costs
  have hon {H} := honestLaws_leak (H := H) c.ok c.tries c.lens
  refine ⟨fun _ => rfl, one_div (_ : ℝ≥0∞) ▸ ⟨T.pointwise, T.local_h2, T.apart_leak c.ok,
      T.patch_leak, fun _ h => lastLaws_leak h, fun _ _ => sessionLaw_leak c.ok c.tries c.lens _⟩,
    ⟨T.kdfCore _ s.kdf, c.sim, Leak.zeroCore T.permits_leak s.prime,
      FreshCore.name (fun _ => rfl) (T.freshCore_leak c.ok s.tries),
      fun _ _ => startLaw_leak c.ok c.tries, fun _ _ => hon.toLoads, fun _ _ => hon.consistent,
      fun _ _ => echoLaw_leak c.ok c.tries c.lens,
      hC.weaken le_rfl le_rfl le_rfl (by norm_num) hF le_rfl⟩,
    T.lastCosts_leak l, c.main.2.trans (by norm_num), uniformDigest_le,
    fun H _ => ⟨derives _, hon⟩,
    fun _ => rfl, T.asString_gives, T.asString_qbound, T.asString_avoids,
    (serverHyp (k := k₀) c₀ s F₀).nrm_parse,
    fun sh _ => (T.under_touch.up ((w_loadShort sh).map _)).map _, ideal_left _ _ _ fun _ => rfl,
    fun qH qL qS qF U hU => ?_, fun A _ _ _ _ _ b hU => adv_le_of_close (c.simAll b hU ⊤),
    fun A qH qE qV U b hU => ?_⟩
  · refine le_trans ?_ (le_self_add.trans (client_ge k qS U))
    have : simT qH qL qS qF ≤ U := by unfold simT; omega
    rw [simErr, simRest, add_assoc, div_eq_mul_inv]; gcongr
  · obtain ⟨x, y, z⟩ := o A qH qE qV U b hU
    refine ⟨?_, y, ?_⟩
    · rw [s.fixed, assumed_eq s.eta]; exact x
    · rw [s.fixed]; exact z

theorem secureL (c : T.LeakCores L k.b) {k₀ : Numbers} (c₀ : T.ClientCores k₀.b) (s : ServerCores T setup k₀.K)
   
    (l : T.cLoad + T.cEval ≤ 2 ^ 10) (o : OneBoundL T setup L kept k.K) :
    Secure (Z := C.suite N) (((T.SL L).lower T.β.lower).play (T.data setup).good Rom)
      ((T.SL L).lower T.β.lower) ((T.XL L).lower T.β.lower) ((T.LL L).left T.β.lower)
      (((T.SL L).lower T.β.lower).simulator ((T.LL L).left T.β.lower) ((T.XL L).lower T.β.lower))
      (setup fun _ _ => pure (Data.emptyTag, []))
      (reductions T.β.lower (T.SL L) (T.LL L) (T.XL L) (T.EL L) (asString T.W)
        fun A => (T.data setup).base (Leak.redKey L T.W kept A)) k := by
  classical
  let : ∀ q, Fintype (TR C N q) := fun q => by cases q <;> infer_instance
  have : ∀ q, Nonempty (TR C N q) := fun q => by cases q <;> infer_instance
  have h := serverHypL c c₀ s l o fun _ _ => pure (Data.emptyTag, [])
  refine ⟨fun O => ⟨scheme_consistent O (T.plain_leak c.ok) c.lens,
    verifies_leak.lower (T.eval_subst_lower O), (names_leak c.ok).lower (T.eval_subst_lower O),
    (namesShort_leak c.ok (T.ok_ext O)).lower (T.eval_subst_lower O), fun sk t x => ?_⟩,
    fun _ _ _ => h.omu, fun _ _ _ => h.poprf, fun _ _ _ => h.omuAll,
    fun g p _ _ _ => h.password g p, fun _ _ _ => h.popriv1, c.priv _, c.simClaim _, c.keyClaim⟩
  obtain ⟨o, a, -, l, -, -, b, -⟩ := (lastLaws_leak (L := L) (T.ok_ext O)).point sk t x
  have p := point_gives (T := T) (H := T.ext O) sk t x
  cases eq_of_pure (a.symm.trans p)
  refine (congrArg (PMF.map _) ((T.eval_subst_lower O _).trans b)).trans (Eq.trans ?_
    (congrArg (PMF.map _) ((Comp.eval_map ..).trans
      (congrArg (PMF.map _) ((T.eval_subst_lower O _).trans p)))).symm)
  simp only [PMF.pure_map]
  generalize T.pointOf (zf (T.ext O)) sk.1.kid sk.1.coins.k t x = w
  cases w <;> rfl

end Setting

section
open Nizk Consts
variable {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K] {c : ClientCfg P K} {k : KeyCfg P}

theorem clientSimL_avoids (L : N.Shows) (W : (C.suite N).Codec) (Good) :
    (Leak.clientSim L W Good).Avoids SpareT := by
  refine ⟨?_, fun _ _ => ((clientSim_avoids W Good).finish ..).map _, (clientSim_avoids W Good).fn⟩
  unfold Leak.clientSim; dsimp only
  repeat' first
    | exact Off.pure' _ | exact off_liftR _ | refine Off.map ?_ _ | intro _ | split

theorem lastL_avoids (L : N.Shows) (W : (C.suite N).Codec) (Good) :
    (Leak.lastT L W Good).Avoids SpareT := by
  obtain ⟨a, b, c, -, -⟩ := lastT_avoids W Good
  refine ⟨a, b, c, ?_, ?_⟩
  all_goals unfold Leak.lastT Leak.afterTag; dsimp only
  all_goals repeat' first
    | exact Off.pure' _ | exact off_liftR _ | refine Off.map ?_ _ | intro _ | split

/-- `lazyRead` can stand for the bridge. -/
noncomputable def lazierL (h : C.Fits) (f : ProofFits c k) (s : C.Small c k) (z : LazyFits c k) (Good) :
    Lazier (typed (C.wire c k) (Leak.parties (shows _ c k) (C.wire c k)) Good)
      (Leak.lastT _ (C.wire c k) Good) (Leak.clientSim _ (C.wire c k) Good)
      (lazyRead (bridge h (proofBytes h f))) (bridge h (proofBytes h f)).lower
      (goodKey (C.wire c k) Good) :=
  have n O := lazy_nearShows O h f s z
  { lazier h f s z Good with
    hS := fun O => (lazy_agree h f s z O).typed Good
      ((lazy_agree h f s z O).partiesL (shows_ok ..) (n O))
    hX := fun O => (lazy_agree h f s z O).clientSimL (n O) _
    hL := fun O => (lazy_agree h f s z O).lastL _
    aS := lazy_avoids ..
    aX := (clientSimL_avoids ..).lower (cost_lazyRead _)
    aL := (lastL_avoids ..).left (cost_lazyRead _) fun _ h => h }

namespace Data
variable (D : Data C (proofs C.hashes c k))

abbrev LazierL := Lazier (typed D.W (Leak.parties (shows _ c k) D.W) D.Good) (Leak.lastT _ D.W D.Good)
  (Leak.clientSim _ D.W D.Good) (lazyRead D.β) D.β.lower (goodKey D.W D.Good)

variable {T : Setting C (proofs C.hashes c k)} {setup} (e : T.data setup = D) {n : Numbers}
  (a : T.LeakCores (shows _ c k) n.b) [Nonempty (Fin (C.suite (proofs C.hashes c k)).P.m)]
include e a

theorem secureL (z : D.LazierL) {n₀ : Numbers} (c₀ : T.ClientCores n₀.b) (s : T.ServerCores setup n₀.K)
    (l : T.cLoad + T.cEval ≤ 2 ^ 10)
    (o : T.OneBoundL setup (shows _ c k) (Leak.keptShown C c k) n.K) :
    D.SecureL (D.specL.play D.good Rom) n ∧ D.LazySecureL n := by
  subst e
  exact ⟨z.secure_own (Setting.secureL a c₀ s l o), z.secure (Setting.secureL a c₀ s l o)⟩

omit [Nonempty (Fin (C.suite (proofs C.hashes c k)).P.m)] in
theorem verifiableL (z : D.LazierL) (d : T.DevBitsL (shows _ c k) n.e) :
    D.VerifiableL (D.specL.play D.good Rom) n ∧ D.LazyVerifiableL n := by
  subst e; exact ⟨a.verifiable _ d, z.verifiable (a.verifiable _ d)⟩
end Data
end
end Sylvanite.Final
