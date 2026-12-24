import Sylvanite.Spec.Lemmas.Math.Uc.Secure
import Sylvanite.Spec.Uc.Data
import Sylvanite.Proof.Math.Uc.Closed
import Sylvanite.Proof.Math.Uc.InstSuites
import Sylvanite.Proof.Math.Uc.JkxSuites
import Sylvanite.Proof.Math.Uc.BindLazy
import Sylvanite.Proof.Math.Final.CoresLower
import Sylvanite.Proof.Math.Final.LazySuites
/-! The simulation claims for a suite, from its cores. -/
open ENNReal
namespace Sylvanite.Final.Uc
open Bridge Scheme Nizk
variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P} {T : Final.Setting C (proofs C.hashes c k)}

theorem Setting.weaken {Q A O F Leak} [DecidableEq Q] [Field F] [DecidableEq F]
    {S : Scheme Q (fun _ => A) Leak} {X : S.ClientSim} {P : Shape S X O F} {U : Aux P} {bytes free free'}
    {a b c d e v v' x} (h : Setting U bytes free a b c d e v x) (hv : v ≤ v')
    (hf : ∀ q, free' q → free q) : Setting U bytes free' a b c d e v' x :=
  ⟨{ h.static with free := fun q g => h.static.free q (hf q g) }, h.apart, h.laws,
    h.costs.weaken le_rfl le_rfl le_rfl le_rfl le_rfl hv,
    { h.more with
      symbol := fun _ _ _ _ => (h.more.symbol ..).mono hv
      permit := fun _ _ _ => (h.more.permit ..).mono hv
      verdict := fun _ _ _ _ _ => (h.more.verdict ..).mono hv }⟩

theorem Setting.refree {Q A O F Leak} [DecidableEq Q] [Field F] [DecidableEq F]
    {S : Scheme Q (fun _ => A) Leak} {X : S.ClientSim} {P : Shape S X O F} {U : Aux P} {bytes free free'}
    {a b c d e v x} (h : Setting U bytes free a b c d e v x)
    (hf : ∀ q, free' q → P.read q = none ∧ P.keep q = false) : Setting U bytes free' a b c d e v x :=
  { h with static := { h.static with free := hf } }

/-- A setting that holds for `Uc.free C` holds for any set `free` of untouched queries, with any parties and any reading
of typed queries. -/
theorem Std.untouched (s : Std T) {Leak} {Y : Parties C _ Leak} {X : (typed T.W Y T.Good).ClientSim} {dev L ι}
    {U : Aux (shape T.W X dev L (finder T.W T.β) ι)} {a b c d e v x free}
    (h : Setting U encD (Uc.free C) a b c d e v x) (hf : ∀ q, free q → Untouched C q) :
    Setting U encD free a b c d e v x :=
  h.refree fun q g => (hf q g).elim (h.static.free q) fun n =>
    ⟨by_contra fun r => n (by simp [kind_of_read T.fits r]), by_contra fun r => n (by
      have := Bind.keep_kind s.fits s.E (b := q) (Bool.not_eq_false _ ▸ r)
      simp only [List.mem_cons] at this ⊢; tauto)⟩

variable [Nonempty (Fin (C.suite (proofs C.hashes c k)).P.m)] {setup} {n : Numbers}

namespace Supplies
variable (h : Supplies T setup n)
include h

theorem coresWide {free} (hf : ∀ b, free b → Untouched C b) : Cores (lazyAux T) free
    ((T.data setup).setup fun _ _ => pure (Data.emptyTag, [])) n (T.data setup).red.own.omu where
  setting := h.std.untouched (h.std.setting.weaken (by norm_num) fun _ e => e) hf
  nOut := h.main
  sim := h.clients.simFull h.std.agrees
  bind := h.bind
  zero := ZeroCore.lower Model.Pointwise.rom (fun O => ⟨_, _, eval_lazyRead O _, T.eval_lower O,
      (h.std.alike O).typed _ (h.std.alike O).attempts, (h.std.alike O).lastT _⟩)
    (askStr_lower T.β) askStr_qbound (T.zeroCore h.prime)
  entropy := h.entropy
  omu := h.secure.omu

theorem cores {free} (hf : ∀ b, free b → Uc.free C b) : Cores (lazyAux T) free
    ((T.data setup).setup fun _ _ => pure (Data.emptyTag, [])) n (T.data setup).red.own.omu :=
  h.coresWide fun b e => .inl (hf b e)

omit [Nonempty (Fin (C.suite (proofs C.hashes c k)).P.m)] h in
theorem real_eq (s : Std T) {Leak free} (f : ℕ → Leak) (lim) (E : Env Final.Rom free Leak Bool) :
    real ((T.data setup).spec.mapLeak f) lim E true =
      real (T.S₀.lower (lazyRead T.β)) lim (Model.seeing (Call.relabel f) E) true := by
  rw [real_mapLeak]; exact congrArg (· true) (real_lowering T s.agrees Model.Pointwise.rom ..)

omit [Nonempty (Fin (C.suite (proofs C.hashes c k)).P.m)] h in
theorem tools_eq : (T.data setup).ucTools = (lazyAux T).tools := rfl

omit [Nonempty (Fin (C.suite (proofs C.hashes c k)).P.m)] h in
theorem sim_eq : (T.data setup).ucSim = lazySim T := rfl

omit [Nonempty (Fin (C.suite (proofs C.hashes c k)).P.m)] h in
theorem red_eq {Leak free} (f : ℕ → Leak) : (T.data setup).ucRed (free := free) f = fun lim u qH m E =>
    (T.data setup).red.own.omu u (forger (shape (X := T.X₀) T.W id T.L₀ (finder T.W T.β) (lazyRead T.β))
      encD (lazyAux T).tools lim qH m (Model.seeing (Call.relabel f) E)) := by
  rw [← tools_eq (setup := setup)]; rfl

theorem simulates (h₁ : P.nMain = 1) {Leak} (f : ℕ → Leak) : (T.data setup).Simulates f
    (fun lim E => real ((T.data setup).spec.mapLeak f) lim E true) n := fun _ hf => by
  rw [red_eq, sim_eq]
  beta_reduce
  have b := Simulates.mapLeak (S := T.S₀.lower (lazyRead T.β)) (S' := (T.data setup).spec) f
    (Eq.trans (b := T.S₀.reqId) rfl rfl) (Eq.trans (b := P.nMain) rfl rfl)
    (real_eq (setup := setup) h.std f) ((h.coresWide hf).simulates h₁)
  convert b using 1

theorem simulatesVerifiable (d : T.sch.DevCore T.sim T.model
    fun lim qH _ _ qF => lim / 2 ^ n.e + 2 * (lim + qH + qF : ℕ) ^ 2 / 2 ^ num(digestBits)) {Leak} (f : ℕ → Leak) :
    (T.data setup).SimulatesVerifiable f
      (fun lim E => real ((T.data setup).spec.mapLeak f) lim E true) n := fun _ hf => by
  rw [red_eq, sim_eq]
  beta_reduce
  have b := SimulatesVerifiable.mapLeak (S := T.S₀.lower (lazyRead T.β)) (S' := (T.data setup).spec) f
    (Eq.trans (b := T.S₀.reqId) rfl rfl) (Eq.trans (b := P.nMain) rfl rfl)
    (real_eq (setup := setup) h.std f) ((h.coresWide hf).simulatesVerifiable (h.clients.devFull h.std.agrees d))
  convert b using 1

end Supplies
end Sylvanite.Final.Uc
