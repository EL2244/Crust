import Sylvanite.Spec.Lemmas.Math.Passwords.InstRom
import Sylvanite.Proof.Math.Passwords.InstCore
import Sylvanite.Proof.Math.Uc.SimCost
import Sylvanite.Proof.Math.Uc.JkxSuites
import Sylvanite.Proof.Math.Uc.Tie
import Sylvanite.Proof.Math.Final.ClientDefs
/-! The classical simulation theorem in the form of InstCore. -/
open ENNReal
namespace Sylvanite.Pw
open Final Final.Model Final.Uc Sylvanite.Comp Nizk

section
variable {Q O Leak Leak' α : Type} {R : Q → Type} {M : Model Q R} {W : World Q R O} {fr : Q → Prop}

theorem ideal_congr {S S' : Scheme Q R Leak} (h : S.reqId = S'.reqId) (h' : S.nOut = S'.nOut)
    (X : Simulator M W Leak) (v lim) (Z : Env M fr Leak α) : ideal S X v lim Z = ideal S' X v lim Z := by
  unfold ideal; congr 3; funext q s
  rcases q with q | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp only [functionality, h, h']

theorem cost_mapLeak (f : Leak → Leak') {X : Simulator M W Leak} {w} {x : M.E ⊕ Q → ℕ} {c : Uc.SimQ → ℕ}
    (h : ∀ q s, (X.step q s).Cost w (Sum.elim x c q)) (q s) : ((X.mapLeak f).step q s).Cost w (Sum.elim x c q) := by
  rcases q with q | q
  exacts [h (.inl q) s, (h (.inr q) s).map _]
end

theorem price_le {a a' : ℕ} {c c' : Uc.SimQ → ℕ} (h : a ≤ a') (h' : ∀ q, c q ≤ c' q) (q : (Rom.E ⊕ Bytes) ⊕ Uc.SimQ) :
    Sum.elim (fun _ => a) c q ≤ Sum.elim (fun q => a' * Sum.elim Rom.cost (fun _ => 1) q) c' q := by
  rcases q with (e | q) | q
  exacts [e.elim, h.trans_eq (mul_one _).symm, h' q]

theorem steps_of {O F Leak : Type} [Field F] [DecidableEq F] [Fintype O] [Nonempty O] {S : Scheme Bytes H Leak}
    {C : S.ClientSim} {P : Uc.Shape S C O F} {U : Aux P} {bytes : O → Bytes} {fr : Bytes → Prop}
    {cKey cLoad cBlind cEval cFin cVal cExt : ℕ} (h : Uc.Setting U bytes fr cKey cLoad cBlind cEval cFin cVal cExt)
    (q s) : ((P.simulator bytes).step q s).Cost
    (Sum.elim (Sum.elim (World.rom Bytes H bytes).M.cost fun _ => 1) fun _ => 1)
    (Sum.elim (fun _ => 2 + (cLoad + cExt + cVal)) (Uc.SimQ.cost cKey cLoad cBlind cEval cFin cVal) q) := by
  rcases q with (e | q) | q
  · exact e.elim
  · have := h.cost_hash q s
    exact ((this.1.add this.2).mono_weight (by rintro ((e | _ | _) | _) <;> first | exact e.elim | simp [wQ, wP])).mono
      (by simp; try omega)
  · have := h.cost_call q s
    exact (this.1.add this.2).mono_weight (by rintro ((e | _ | _) | _) <;> first | exact e.elim | simp [wQ, wP])

theorem simCost_le (q) : Uc.SimQ.cost (2 ^ 41) (2 ^ 30) (2 ^ 38) (2 ^ 23) 32 67 q ≤ callPrice (2 ^ 42) q := by
  cases q <;> simp only [Uc.SimQ.cost, callPrice] <;> norm_num

variable {Leak Leak' α : Type} {M : Model Bytes H} {fr : Bytes → Prop}

theorem seen_within (f : Leak → Leak') (h : ∀ b, free b → fr b) {Z : Env M free Leak' α} {n g}
    (w : Within Z Call.srvCalls Call.cliCalls n) (c : Calls Z Call.wHash g) :
    Within (seen f h Z) Call.srvCalls Call.cliCalls n ∧ Calls (seen f h Z) Call.wHash g := by
  have m : ∀ {y : Uc.Call free → ℕ} {y' : Uc.Call fr → ℕ} {n}, Calls Z y n → (∀ q, y' (q.widen h) = y q) →
      Calls (seen f h Z) y' n := fun c e => cost_widen h _ (by simp only [e]; exact Calls.seeing _ c)
  refine ⟨⟨cost_widen h _ (Hashes.seeing _ w.hash), m w.key ?_, m w.upkeep ?_, m w.eval ?_, m w.value ?_,
    m w.check ?_, m w.session ?_, m w.close ?_, m w.load ?_, m w.start ?_, m w.finish ?_⟩, m c ?_⟩
  all_goals rintro (_ | _ | _ | _ | _ | _ | _ | _) <;> rfl

theorem Within.fin {Z : Env M fr Leak α} {n} (w : Within Z Call.srvCalls Call.cliCalls n) : Calls Z wFin n.finish :=
  w.finish.mono_weight (by rintro (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> simp [Call.cliCalls, Cli.shape, Cli.wFinish])

variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P} {T : Final.Setting C (proofs C.hashes c k)} (s : Std T) (f : ℕ → Leak)

/-- The specification, with its leakage relabelled. -/
noncomputable abbrev specOf (T : Final.Setting C (proofs C.hashes c k)) (f : ℕ → Leak) :=
  (Final.scheme T.W (attempts T.W) T.Good T.β).mapLeak f

include s
theorem steps_rom : Steps ((lazySim T).mapLeak f) (2 ^ 31) (2 ^ 42) :=
  cost_mapLeak f fun q t => (steps_of s.setting q t).mono (price_le (by norm_num) simCost_le q)

theorem values_rom : Values ((lazySim T).mapLeak f) :=
  cost_mapLeak f (by
    rintro ((e | q) | q) t
    · exact e.elim
    · exact (s.setting.cost_hash q t).2.mono_weight (by rintro ((e | _ | _) | _) <;> simp [wP])
    · exact (s.setting.cost_call q t).2.mono_weight (by rintro ((e | _ | _) | _) <;> simp [wP]))

theorem play_lazy {ok} (p : M.Pointwise ok) (hard) {G RG α} {g : Game G RG α} (l : g.Linear) (A : Adv M Leak G RG α) :
    g.play (specOf T f) hard A = g.play ((lazyScheme T).mapLeak f) hard A := by
  rw [play_eq_real hard _ l, play_eq_real hard _ l, real_mapLeak, real_mapLeak, real_lowering T s.agrees p]; rfl

theorem lazy_costs : ((lazyScheme T).mapLeak f).ClientCosts (2 ^ 30) (2 ^ 38) 32 :=
  have c := s.setting.costs
  ⟨fun _ _ => (c.validate ..).map _, fun _ _ => (c.stored ..).map _, fun _ _ _ => (c.blind ..).map _,
    fun _ _ => (c.finalize ..).map _⟩

variable [Nonempty (Fin (C.suite (proofs C.hashes c k)).P.m)] {B : (C.suite (proofs C.hashes c k)).Setup}
  {red : (lim : ℕ∞) → (u qH m : ℕ) → Env Rom free Leak Bool → (C.suite (proofs C.hashes c k)).OmuAdv} {κ : Numbers}
  (hard : Stretch → Bytes → Bytes → Bytes)

theorem romSim_plain (h : Simulates (free := free) (fun lim E => real (specOf T f) lim E true)
    (specOf T f) ((lazySim T).mapLeak f) B red κ) :
    RomSimBy hard (fun g => g.play (specOf T f) hard) (specOf T f) (2 ^ 31) (2 ^ 42) false
      (plainOprf B red κ hard) ((lazySim T).mapLeak f) := by
  refine ⟨steps_rom s f, values_rom s f, fun n g t ok u => Near.close fun Z w c => ?_⟩
  rw [ucAdv, ideal_upRom]
  exact (h ⊤ _ n g.1 t w c u ok).1

theorem romSim_verifiable (h : SimulatesVerifiable (free := free) (fun lim E => real (specOf T f) lim E true)
    (specOf T f) ((lazySim T).mapLeak f) B red κ) :
    RomSimBy hard (fun g => g.play (specOf T f) hard) (specOf T f) (2 ^ 31) (2 ^ 42) true
      (verOprf B red κ hard) ((lazySim T).mapLeak f) := by
  refine ⟨steps_rom s f, values_rom s f, fun n g t ok u => Near.close fun Z w c => ?_⟩
  rw [ucAdv, ideal_upRom, real_lim _ (Within.fin w), ideal_lim _ _ _ (Within.fin w)]
  exact (h _ _ n g.1 t w c u ok).1

end Sylvanite.Pw
