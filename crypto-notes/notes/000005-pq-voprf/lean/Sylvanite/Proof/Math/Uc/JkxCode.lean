import Sylvanite.Proof.Math.Uc.JkxClaim
import Sylvanite.Proof.Impl.Uc
import Sylvanite.Proof.Headline
import Sylvanite.Proof.Math.Uc.FrugalSuites
/-! The hypotheses of `Jkx.fig3` for the suites. -/
open ENNReal
namespace Sylvanite.Final.Uc
section
open Bridge Hash Consts
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {Leak : Type} {W : (C.suite N).Codec}
  {Good : P.PkWit → Prop} {β : Bridge Bytes Block (C.seeding N).Q (C.seeding N).R}
  {ι : ∀ q, Comp Bytes (RB Bytes Block) (TR C N q)} {E : Finder C N}

theorem permit_free (r t n) : ((lastT W Good).permit r t n).Cost wSym 0 := by
  simp only [lastT]
  split
  swap; · exact .pure _ _
  split
  · exact .pure _ _
  · exact .map (Cost.liftR (Cost.ask _)) _

theorem shape_inert {Y : Parties C N Leak} {X : (typed W Y Good).ClientSim} {dev : X.Dev → P.F}
    {L : (typed W Y Good).Last} (hι : Follows β ι) (hE : E.Ok β)
    (hL : ∀ r t n, (L.permit r t n).Cost wSym 0) :
    Jkx.Inert ((shape W X dev L E ι).simulator encD) := by
  refine Jkx.shape_inert _ _ fun r t n => cost_subst_zero (fun q e => ?_) (hL r t n)
  rcases q with b | ((q | q) | q)
  case inl | inr.inl.inr | inr.inr => cases e
  exact hι.hash q _ fun i => if_neg fun e' => absurd (hE.hash q i) (Bool.not_eq_false _ ▸ e')

theorem Std.inert {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K] {c : Nizk.ClientCfg P K}
    {k : Nizk.KeyCfg P} {T : Final.Setting C (proofs C.hashes c k)} (s : Std T) :
    Jkx.Inert ((shape (X := T.X₀) T.W id T.L₀ (finder T.W T.β) (lazyRead T.β)).simulator encD) :=
  Uc.shape_inert (follows_lazy T.fits _) (by rw [s.β]; exact finder_ok _ s.fits _) permit_free
end

open Bridge Consts Nizk Model
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P} {T : Final.Setting C (proofs C.hashes c k)}

theorem Std.zeroLazy (s : Std T) (hp : 2 ^ num(fpBits) ≤ P.p) :
    (lazyScheme T).ZeroCore Final.Rom (T.L₀.left (lazyRead T.β)) zeroBound :=
  Scheme.ZeroCore.lower Model.Pointwise.rom (fun O => ⟨_, _, eval_lazyRead O _, T.eval_lower O,
      (s.alike O).typed _ (s.alike O).attempts, (s.alike O).lastT _⟩)
    (askStr_lower T.β) askStr_qbound (T.zeroCore hp)

theorem Std.keyGen_gives (s : Std T) (H σ) : ∃ k, Gives H ((lazyScheme T).keyGen σ) k := by
  have : ((typed T.W (attempts T.W) T.Good).keyGen σ).Det := by
    simp only [typed]; split
    · exact .pure _
    · refine Det.subst (((Fresh.det_keyGen T _).map _).bind fun o => ?_) fun _ => .ask _
      split
      exacts [(Det.ask _).bind fun _ => .pure _, .pure _]
  obtain ⟨a, e⟩ := this.eval_pure (T.ext H)
  exact ⟨a, ((s.agrees H).keyGen σ).trans e⟩

theorem Std.runs (s : Std T) (hp : 2 ^ num(fpBits) ≤ P.p) {ok a} {free : Bytes → Prop}
    (h : ∀ c, Final.Rom.run
      (hon ((scheme T.W (attempts T.W) T.Good T.β).honest ok fun _ _ => pure c)) false ≤ a) :
    Jkx.Runs (free := free) (fun lim E => real (lazyScheme T) lim E true) (lazyScheme T) ok
      fun t => a + t ^ 2 / 2 ^ num(digestBits - 3) where
  real _ _ := rfl
  keyGen H σ _ := s.keyGen_gives H σ
  evaluate H sk t x := by
    obtain ⟨o, -, -, l, -, -, e, -⟩ := (s.setting.laws H).last.point sk t x
    exact ⟨_, e⟩
  costs := ⟨_, 67, by norm_num, s.setting.costs⟩
  live tag x A q t hq ht := by
    refine add_le_add (le_of_eq_of_le ?_ (h (tag, [x]))) ((Jkx.misses_le (s.zeroLazy hp) s.setting.costs.keyGen
      hq (fun H σ _ => s.keyGen_gives H σ) (fun H => (s.setting.laws H).last)
      (fun H => (s.setting.laws H).honest.consistent) fun H => (s.setting.laws H).honest.loads).trans
      ((zero_tau (T := t) (by omega)).trans ?_))
    · rw [rom_hon]
      simp only [Pr, Set.ofPred_eq_eq_singleton, PMF.toOuterMeasure_apply_singleton]
      exact congrArg (· false) (ro_eq_of_eval _ fun O _ =>
        ((s.agrees O).refines (agrees_lower T _ _ O)).honest ok _)
    · rw [tau_shift t 3 (by omega)]; gcongr; norm_num

end Sylvanite.Final.Uc

