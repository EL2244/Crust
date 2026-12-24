import Sylvanite.Spec.Passwords.OprfTermsQ
import Sylvanite.Proof.Math.Quantum.PrfPwClaims
import Sylvanite.Proof.Math.Cost.Pub
import Sylvanite.Proof.Math.Quantum.MultiLaw
import Sylvanite.Proof.Math.Passwords.InstRom
import Sylvanite.Proof.Math.Passwords.BridgeCostHarden
import Sylvanite.Proof.Math.Uc.QGlue
import Sylvanite.Spec.Final.QClaims
/-! Quantum simulation theorems in the form of InstCore. -/
open ENNReal
namespace Sylvanite.Pw
open Final Final.Model Final.Uc Sylvanite.Comp Nizk Quantum

theorem emit_cost {Leak : Type} {M : Reg Bytes} (X : Uc.QSim H Digest M Leak) (blank) {β}
    {p : Quantum.Prog (Uc.XR H Digest) X.reg _ (Uc.YR H Digest) β} {n} (c : p.Cost wOracle n) :
    (p.subst (X.emit encD blank)).Cost
      (Sum.elim (Sum.elim (World.qrom H X.reg encD blank).M.cost fun _ => 1) fun _ => 1) n := by
  refine Cost.subst ?_ c
  rintro ((I | q) | q | q) <;> exact Cost.ask _

theorem steps_qsim {Leak : Type} {M : Reg Bytes} (X : Uc.QSim H Digest M Leak) {a c} {c' : Uc.SimQ → ℕ} (h : X.Costs a c')
    (hc : ∀ q, c' q ≤ callPrice c q) (blank) : Steps (X.simulator encD blank) a c := by
  rintro (((I | q) | q) | q) s
  · exact Cost.bind' (emit_cost X blank (h.wake s)) (fun _ => (Cost.ask _).map _) le_rfl
  · exact ((emit_cost X blank (h.query q s)).map _).mono (mul_one a).ge
  · exact (emit_cost X blank (h.hash q s)).mono (mul_one a).ge
  · exact (emit_cost X blank (h.call q s)).mono (hc q)

variable {Leak : Type} {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P} {T : Final.Setting C (proofs C.hashes c k)} (s : Std T) (f : ℕ → Leak)
  {M : Reg Bytes} (hard : Stretch → Bytes → Bytes → Bytes)

variable {S₀ : Scheme Bytes H ℕ} {a b : ℕ} {ver : Bool} {fits : Count → ℕ × ℕ → ℕ → Prop} {cls : Class}
  {ε : Count → ℕ × ℕ → ℕ → Env (Qrom M) (outside C) ℕ Bool → ℝ≥0∞} {good : Env (Qrom M) (outside C) ℕ Bool → Prop}

/-- From a theorem about parties `S₀` that act as the specification, for the environments in `good`, with as many
errors allowed as there are responses. -/
theorem qromSim_of (hr : ∀ lim (Z : Env (Qrom M) (outside C) ℕ Bool),
      real (Final.scheme T.W (attempts T.W) T.Good T.β) lim Z = real S₀ lim Z)
    (hid : (specOf T f).reqId = S₀.reqId) (hn : (specOf T f).nOut = S₀.nOut)
    (hg : ∀ {G RG α} {g : Game G RG α}, cls g → ∀ A, good (seen f (wider s) (env hard g A)))
    {X : ℕ → Uc.QSim H Digest M ℕ} {c' : Uc.SimQ → ℕ} (hX : ∀ u, (X u).Costs a c') (hc : ∀ q, c' q ≤ callPrice b q)
    (h : ∀ n g t, fits n g t → 0 < n.key → ∀ Z, Within Z Call.srvCalls Call.cliCalls n → Calls Z Call.wHash g.1 →
      Calls Z Call.wCorrupt g.2 → good Z →
      ucAdv S₀ ((X (n.key - 1)).simulator encD (Classical.arbitrary _)) ver n.finish Z ≤ ε n g t Z) :
    QromSim hard (fun g => g.play (specOf T f) hard) (specOf T f) a b ver
      (oprfOf hard fits fun n g t Z => ε n g t (seen f (wider s) Z)) cls (shown f X) := fun n g t ok u => by
  have e := h n g t ok u
  refine ⟨cost_mapLeak f (steps_qsim _ (hX _) hc _), ?_⟩
  rintro G RG α g w₀ b A rfl rfl l k C hA
  obtain ⟨w, c⟩ := seen_within f (wider s) (C.within (hard := hard) hA).1 (C.within hA).2
  have m : Calls (seen f (wider s) (env hard g A)) Call.wCorrupt _ := cost_widen _ _
    ((C.corrupts (hard := hard) hA).seeing (φ := Call.relabel f)|>.mono_weight (by rintro (_ | _ | _ | _ | _ | _ | _ | _ | _) <;> exact le_rfl))
  refine (play_adv hard _ _ ver l A).trans_le ((ucAdv_prune ..).symm.trans_le (le_trans (le_of_eq ?_) (e _ w c m (hg k A))))
  rw [ucAdv, ucAdv, ← real_lim _ (Within.fin w), ← ideal_lim _ _ _ (Within.fin w), ← hr, seen, real_widen,
    ideal_widen, ← ideal_mapLeak, ← real_mapLeak, ideal_up, ideal_congr (S' := S₀.mapLeak f) hid hn]

theorem adv_of_amp {p p' : PMF Bool} {η d ε} (h : ∀ P, Pr p P ≤ (rt (Pr p' P + η) + d) ^ 2 + ε) :
    adv p p' ≤ spread η d + ε :=
  Wrap.adv_le_of_le fun P => (h P).trans ((add_le_add (Wrap.amp_le (Privacy.Pr_le_one ..)) le_rfl).trans_eq (add_assoc ..))

end Sylvanite.Pw
