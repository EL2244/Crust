import Sylvanite.Spec.Math.Final.Secure
import Sylvanite.Spec.Final.Data
import Sylvanite.Proof.Math.Final.Closed
import Sylvanite.Proof.Math.Final.SecureLeak
import Sylvanite.Proof.Math.Final.ClientSuites
import Sylvanite.Proof.Math.Final.PoprfSuites
import Sylvanite.Proof.Math.Final.OmuSuites
/-! The claims for a suite, from its cores. -/
open ENNReal
namespace Sylvanite.Final
open Model Scheme Bridge Suites
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes}

theorem assumed_eq {Z : Suite} [Nonempty (Fin Z.P.m)] (e : Z.η = Consts.cbdElt Z.P) (c : Z.Setup) :
    assumed c = c.hard 1 := by
  rw [assumed, Suite.Setup.hard, e, one_pow, one_mul (prfAdv _ _)]
  push_cast; rfl

theorem uniformDigest_le (y : Bytes) : uniformDigest y ≤ 1 / 2 ^ num(digestBits) := by
  have e : ∀ p : PMF Bytes, Pr p (· = y) = p y := fun p => by
    rw [Privacy.Pr_eq_tsum, tsum_eq_single y] <;> simp +contextual
  rw [← e, Privacy.Pr_map, one_div, ← Nizk.KeyCfg.card_digest]
  exact Pr_uniform_le_inv _ fun a b x z => encD_injective (x.trans z.symm)

/-- `Data.Secure` before the leakage is mapped. -/
def Data.Secure₀ (D : Data C N) [Nonempty (Fin (C.suite N).P.m)] (k : Numbers) : Prop :=
  Final.Secure (Z := C.suite N) (D.spec.play D.good Rom) D.spec D.sim D.last
    (D.spec.simulator D.last D.sim) (D.setup fun _ _ => pure (Data.emptyTag, [])) D.red k

namespace Setting
variable (T : Setting C N) (setup : (C.suite N).OmuAdv → (C.suite N).Setup)

variable [Nonempty (Fin (C.suite N).P.m)] {T setup} {k : Numbers}

/-- The one-key bound. -/
def OneBound (T : Setting C N) (setup : (C.suite N).OmuAdv → (C.suite N).Setup) (K : ℝ≥0∞) : Prop :=
  ∀ (A : OneAdv T.model ℕ) qH qE qV U, A.Bounded qH qE qV → qH + 2 ^ 10 * qE + qV + 5 ≤ U →
    T.sch.fresh.omuAdv (one A) ≤ K * (setup (T.forger Data.emptyTag A)).hard 1
      + K * U / 2 ^ num(level) + U ^ 2 / 2 ^ num(digestBits - 4) + 1 / 2 ^ 200 ∧
      (setup (T.forger Data.emptyTag A)).redPrf.QBound
        ((2 * P.nMain + P.nChk) * qE + qV + 1)

/-- What the server claims need beyond the client cores. -/
structure ServerCores (T : Setting C N) (setup : (C.suite N).OmuAdv → (C.suite N).Setup)
    (K : ℝ≥0∞) : Prop where
  kdf : T.KdfApart
  prime : 2 ^ num(fpBits) ≤ P.p
  tries : P.keyTries = 256
  cv : T.cv + 1 ≤ 2 ^ 9
  last : T.sch.LastCosts T.lst T.sim (echo T.W T.Good) 0 (2 ^ 10) 3
  eta : (C.suite N).η = Consts.cbdElt P
  fixed : ∀ F F', against (setup F') F = setup F
  one : OneBound T setup K

theorem serverHyp [DecidableEq (TQ C N)] [∀ q, Fintype (TR C N q)] [∀ q, Nonempty (TR C N q)]
    (c : T.ClientCores k.b) (s : ServerCores T setup k.K) (F₀) :
    ServerHyp (Z := C.suite N) T.β.lower T.sch T.lst T.sim (echo T.W T.Good) (asString T.W)
      (setup F₀) (T.data setup).base k T.Ok isH2 (simErr k.b) := by
  obtain ⟨cF, hF, hC⟩ := c.costs
  refine ⟨fun _ => rfl, one_div (_ : ℝ≥0∞) ▸ T.lastStep c.lens false,
    T.cores c.lens s.kdf s.prime s.tries c.sim (hC.weaken le_rfl le_rfl le_rfl (by norm_num) hF (by norm_num)),
    ⟨s.last.name, fun _ _ _ => (s.last.point ..).mono (by omega),
      fun _ _ _ => (s.last.permit ..).mono (by omega),
      fun _ _ _ _ _ => (s.last.verdict ..).mono (by omega), s.last.reply, s.last.again⟩,
    c.main.2.trans (by norm_num), uniformDigest_le, fun H o => ⟨derives _, honestLaws c.lens⟩,
    fun _ => rfl, T.asString_gives, T.asString_qbound, T.asString_avoids, fun q => ?_,
    fun sh _ => (T.under_touch.up ((w_loadShort sh).map _)).map _, ideal_left _ _ _ fun _ => rfl,
    fun qH qL qS qF U hU => ?_, fun A _ _ _ _ _ b hU => adv_le_of_close (c.simAll b hU ⊤),
    fun A qH qE qV U b hU => ?_⟩
  · rcases q with b | ((_ | _ | _ | _ | _ | _) | _) | _
    · exact (Comp.Cost.ask ..).mono (by simp [touch, isH2])
    case inr.inl.inl.h2 => exact ((Comp.Cost.ask ..).mono (by
      simp only [touch, isH2, Bool.or_true, if_true]; split <;> simp)).map _
    all_goals exact (Comp.Cost.ask ..).mono (Nat.zero_le _)
  · refine le_trans ?_ (le_self_add.trans (client_ge k qS U))
    have : simT qH qL qS qF ≤ U := by unfold simT; omega
    rw [simErr, simRest, add_assoc, div_eq_mul_inv]; gcongr
  · obtain ⟨x, y⟩ := s.one A qH qE qV U b (by omega)
    have := Nat.mul_le_mul_right qE s.cv
    have z := (T.one_le Data.emptyTag b).2
    have z' : (T.forger Data.emptyTag A).Bounded U qE qV :=
      fun pk π => ⟨(z pk π).1.mono (by omega), (z pk π).2⟩
    refine ⟨?_, z', ?_⟩
    · rw [s.fixed, assumed_eq s.eta]
      exact x.trans (add_le_add (add_le_add le_rfl (by gcongr <;> norm_num)) le_rfl)
    · rw [s.fixed]; exact y

theorem secure₀ (c : T.ClientCores k.b) (s : ServerCores T setup k.K) :
    (T.data setup).Secure₀ k := by
  classical
  let : ∀ q, Fintype (TR C N q) := fun q => by cases q <;> infer_instance
  have : ∀ q, Nonempty (TR C N q) := fun q => by cases q <;> infer_instance
  have h := serverHyp c s fun _ _ => pure (Data.emptyTag, [])
  refine ⟨fun O => ⟨scheme_consistent O T.plain_attempts c.lens, scheme_verifies O,
    scheme_names O, scheme_namesShort O, fun sk t x => ?_⟩, fun _ _ _ => h.omu,
    fun _ _ _ => h.poprf, fun _ _ _ => h.omuAll,
    fun g p _ _ _ => h.password g p, fun _ _ _ => h.popriv1, c.priv _, c.simClaim _, c.keyClaim⟩
  obtain ⟨o, a, -, l, -, -, b, -⟩ := (lastLaws (T.ok_ext O)).point sk t x
  have p := point_gives (T := T) (H := T.ext O) sk t x
  cases eq_of_pure (a.symm.trans p)
  refine (congrArg (PMF.map _) ((T.eval_subst_lower O _).trans b)).trans (Eq.trans ?_
    (congrArg (PMF.map _) ((Comp.eval_map ..).trans
      (congrArg (PMF.map _) ((T.eval_subst_lower O _).trans p)))).symm)
  simp only [PMF.pure_map]
  generalize T.pointOf (zf (T.ext O)) sk.1.kid sk.1.coins.k t x = w
  cases w <;> rfl

omit [Nonempty (Fin (C.suite N).P.m)] in
theorem verifiable (c : T.ClientCores k.b) (d : T.DevBits k.e) {Leak} (f : ℕ → Leak) :
    (T.data setup).Verifiable f (((T.data setup).spec.mapLeak f).play (T.data setup).good Rom) k :=
  Verifiable.mapLeak f (c.verifiable _ d)

end Setting
end Sylvanite.Final
