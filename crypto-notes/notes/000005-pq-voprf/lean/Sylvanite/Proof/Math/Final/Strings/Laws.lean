import Sylvanite.Proof.Math.Final.Strings.Tracks
import Sylvanite.Proof.Math.Final.Strings.Correct
import Sylvanite.Proof.Math.Final.ClientLim
import Sylvanite.Proof.Math.Quantum.SearchInst
import Sylvanite.Proof.Math.Final.World
import Sylvanite.Proof.Math.Quantum.Seed
import Sylvanite.Proof.Math.Passwords.ToolsBytes
import Sylvanite.Spec.Lemmas.Eqns.Spec.Encode
import Sylvanite.Proof.Math.Final.Judge
import Sylvanite.Proof.Math.Quantum.LocalInst
import Sylvanite.Proof.Math.Final.ClientUnlink
import Sylvanite.Spec.Lemmas.Eqns.Spec.Final.Model
import Sylvanite.Proof.Math.Final.Kdf
import Sylvanite.Spec.Suite
import Sylvanite.Proof.Math.Final.ClientSuites
import Sylvanite.Proof.Math.Final.LazyCosts
import Sylvanite.Proof.Math.Quantum.Pointwise
/-! What the games on clients need of a suite read from strings. -/
open ENNReal
namespace Sylvanite.Final
open Scheme Model Nizk

/-- A scheme on typed queries with the laws of keys, simulator and derived seeds, its reading `ι` from strings,
and a reading `ι'` with the same results and few queries. -/
structure Strings.ClientLaws {Q' : Type} {R' : Q' → Type} {Leak : Type} (T : Scheme Q' R' Leak) (X : T.ClientSim) (good : Bytes → Bytes → Comp Q' R' Bool)
    (ι ι' : ∀ q, Comp Bytes Strings.RS (R' q)) (F : (∀ q, Strings.RS q) → ∀ q, R' q) : Prop where
  reads : ∀ O, Tracks T X good ι O (F O)
  reads' : ∀ O, Tracks T X good ι' O (F O)
  keys : ∀ O, T.KeyLaws (F O)
  sim : ∀ O, SimLaws X (F O)
  derive : ∀ O a b, ∃ s ∈ T.seed.support, (T.derive a b).eval (F O) = PMF.pure s
  costs : (T.lower ι').Costs (X.lower ι') (2 ^ 41) (2 ^ 30) (2 ^ 38) (2 ^ 23) 32 67

open Strings
variable {P : Params} {C : Consts P}

theorem Setting.clientLaws {N : Proofs P C.hashes} (T : Setting C N) (hL : T.Lens) {ι'}
    (tr : ∀ O, Tracks T.sch T.sim (goodKey T.W T.Good) ι' O (T.ext O))
    (hc : (T.sch.lower ι').Costs (T.sim.lower ι') (2 ^ 41) (2 ^ 30) (2 ^ 38) (2 ^ 23) 32 67) :
    ClientLaws T.sch T.sim (goodKey T.W T.Good) T.β.lower ι' T.ext where
  reads O := .exact (T.eval_lower O)
  reads' := tr
  keys O := keyLaws T.plain_attempts (T.ok_ext O)
  sim O := (honestLaws hL).sim
  derive O a b := ⟨_, (PMF.mem_support_map_iff _ _ _).2 ⟨_, PMF.mem_support_uniformOfFintype _, rfl⟩, by
    simp only [typed, hashStr, Comp.eval_map, Comp.eval_ask, PMF.pure_map]; rfl⟩
  costs := hc

theorem lazy_tracks {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K] {c : ClientCfg P K}
    {k : KeyCfg P} (h : C.Fits) (f : Consts.ProofFits c k) (s : C.Small c k) (z : LazyFits c k) (Good O) :
    Tracks (typed (C.wire c k) (attempts (C.wire c k)) Good) (clientSim (C.wire c k) Good)
      (goodKey (C.wire c k) Good)
      (lazyRead (Consts.bridge h (Consts.proofBytes h f))) O
      (fullFn (Consts.bridge h (Consts.proofBytes h f)) O) :=
  have a := lazy_agree h f s z O
  .of (eval_lazyRead O _) (a.typed Good a.attempts) (a.clientSim Good) (a.goodKey Good)

theorem Setting.ext_eq {N : Proofs P C.hashes} (T : Setting C N) (O) : T.ext O = fullFn T.β O := by
  funext q; cases q <;> rfl

end Sylvanite.Final

namespace Sylvanite.Suites
open Final Strings
set_option maxRecDepth 8000

protected theorem _root_.Sylvanite.SuiteId.clientLaws (s : SuiteId) : ClientLaws s.setting.sch s.setting.sim (goodKey s.setting.W s.setting.Good)
    s.setting.β.lower (lazyRead s.bridge) s.setting.ext :=
  s.setting.clientLaws s.lens (fun O => s.setting.ext_eq O ▸
    lazy_tracks s.fits s.proofFits s.small s.lazyFits _ O) (s.lazy_costs _)

end Sylvanite.Suites
