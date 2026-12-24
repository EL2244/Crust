import Sylvanite.Spec.Uc.Claims
import Sylvanite.Spec.Uc.Price
import Sylvanite.Spec.Uc.QOutside
import Sylvanite.Spec.Final.Data
import Sylvanite.Spec.Final.Lazy
/-! The simulation claims for a Sylvanite suite, with the simulator and the reduction filled in. -/
open ENNReal

/-- Strings that the simulator neither logs nor alters: all but this suite's calls of KID and H2 and
the leaves and nodes of key proofs (0xbf is a kind that only the model uses). -/
def Sylvanite.Final.Uc.Untouched {P : Sylvanite.Params} (C : Sylvanite.Consts P) (b : Sylvanite.Final.Bytes) :
    Prop := free C b ∨ kindOf b ∉ [0, 2, 0x82, 0x83, 0xbf]

namespace Sylvanite.Final.Data
open Bridge Nizk
variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P} (D : Data C (proofs C.hashes c k))

/-- The simulator's parties read only the strings that matter (Spec/Final/Lazy). -/
noncomputable def ucShape :=
  Uc.shape (X := clientSim D.W D.Good) D.W id (lastT D.W D.Good) (Uc.finder D.W D.β) (lazyRead D.β)

noncomputable def ucSim : Uc.Simulator Rom Uc.World.strings ℕ := D.ucShape.simulator encD

noncomputable def ucTools : Uc.Tools Bytes Block P.F ℕ where
  again pk t r a := ((echo D.W D.Good).again pk t r a).subst (lazyRead D.β)
  ratio := Uc.ratio D.W
  okLens lens := lens.length = P.nMain ∧ ∀ n ∈ lens, n < 65535
  relen _ := id
  relenFin _ := id

variable [Nonempty (Fin (C.suite (proofs C.hashes c k)).P.m)] {Leak : Type} (f : ℕ → Leak)
  (real : ∀ {free}, ℕ∞ → Uc.Env Rom free Leak Bool → ℝ≥0∞) (n : Numbers)

noncomputable def ucRed {free} (lim : ℕ∞) (u qH m : ℕ) (E : Uc.Env Rom free Leak Bool) :=
  D.red.own.omu u (Uc.forger D.ucShape encD D.ucTools lim qH m (Model.seeing (Uc.Call.relabel f) E))

/-- The claims for parties whose leakage is `f` of the number of attempts of Blind, beside any other
protocols whose hash inputs the simulator leaves alone. -/
def Simulates : Prop := ∀ free, (∀ b, free b → Uc.Untouched C b) →
  Uc.Simulates (Z := C.suite _) (free := free) real (D.spec.mapLeak f) (D.ucSim.mapLeak f)
    (D.setup fun _ _ => pure (emptyTag, [])) (D.ucRed f) n

def SimulatesVerifiable : Prop := ∀ free, (∀ b, free b → Uc.Untouched C b) →
  Uc.SimulatesVerifiable (Z := C.suite _) (free := free) real (D.spec.mapLeak f) (D.ucSim.mapLeak f)
    (D.setup fun _ _ => pure (emptyTag, [])) (D.ucRed f) n

end Sylvanite.Final.Data
