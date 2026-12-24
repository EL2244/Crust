import Sylvanite.Spec.Final.RedAll
import Sylvanite.Spec.Final.RedCache
import Sylvanite.Spec.Final.RedEcho
import Sylvanite.Spec.Final.RedOwn
/-! The claims of Claims.lean for a Sylvanite suite, with its scheme, simulators, setup and reductions. The games `Γ`, the
leakage `f` and the constants `k` remain parameters. -/
namespace Sylvanite.Final
open Scheme Bridge
variable {P : Params} (C : Consts P) (N : Proofs P C.hashes)

/-- The encodings of messages, the size condition on key witnesses, the encodings of hash inputs,
and the extractor and simulators that the reductions use. -/
structure Data where
  W : (C.suite N).Codec
  Good : P.PkWit → Prop
  β : Bridge Bytes Block (C.seeding N).Q (C.seeding N).R
  setup : (C.suite N).OmuAdv → (C.suite N).Setup

namespace Data
variable {C N} (D : Data C N)

noncomputable abbrev spec := scheme D.W (attempts D.W) D.Good D.β
noncomputable abbrev good (pk ref : Bytes) := (goodKey D.W D.Good pk ref).subst D.β.lower
noncomputable abbrev sim := (clientSim D.W D.Good).lower D.β.lower
noncomputable abbrev last := Final.last D.W D.Good D.β

def emptyTag : (C.suite N).H.Tag := ⟨⟨[], by simp⟩, fun _ => rfl⟩

/-- From one key on strings to the typed game: answer repeats from the cache, then simulate the
strings and the seeds. -/
noncomputable def base (A : OneAdv (Rom.via D.β.lower) ℕ) : (C.suite N).OmuAdv :=
  (C.seeding N).typedOmu (Seeding.raiseOmu D.β fun pk π =>
    Comp.subst (Q := (Empty ⊕ TQ C N) ⊕ (C.suite N).OQ)
      (R := SumR (SumR Empty.elim (TR C N)) (C.suite N).OR) toByte (cache D.W emptyTag A pk π))

noncomputable def red : Reductions (C.suite N) ℕ :=
  reductions D.β.lower (typed D.W (attempts D.W) D.Good) (lastT D.W D.Good) (clientSim D.W D.Good)
    (echo D.W D.Good) (asString D.W) D.base

section
variable [Nonempty (Fin (C.suite N).P.m)] {Leak : Type} (f : ℕ → Leak) (Γ : Play Rom Leak) (k : Numbers)

/-- The claims for parties whose leakage is `f` of the number of attempts of Blind. -/
def Secure : Prop :=
  Final.Secure (Z := C.suite N) Γ (D.spec.mapLeak f) (D.sim.mapLeak f) (D.last.mapLeak f)
    ((D.spec.simulator D.last D.sim (M := Rom)).mapLeak f)
    (D.setup fun _ _ => pure (emptyTag, [])) (D.red.own.seeing f) k

def Verifiable : Prop := Final.Verifiable Γ (D.spec.mapLeak f) (D.sim.mapLeak f) k
end

section lazy
variable {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K] {c : Nizk.ClientCfg P K}
  {k : Nizk.KeyCfg P} (D : Data C (proofs C.hashes c k))

noncomputable abbrev lazySpec := lazy D.β D.W (attempts D.W) D.Good
noncomputable abbrev lazyGood (pk ref : Bytes) := (goodKey D.W D.Good pk ref).subst (lazyRead D.β)
noncomputable abbrev lazySim := (clientSim D.W D.Good).lower (lazyRead D.β)
noncomputable abbrev lazyLast := (lastT D.W D.Good).left (lazyRead D.β)

/-- `Secure` of Claims.lean for the games of `lazy`, with the reductions `D.red.own`, which run the adversary in
`ownSpare`. -/
def LazySecure [Nonempty (Fin (C.suite (proofs C.hashes c k)).P.m)] (n : Numbers) : Prop :=
  Final.Secure (Z := C.suite _) (D.lazySpec.play D.lazyGood Rom) D.lazySpec D.lazySim D.lazyLast
    (D.lazySpec.simulator D.lazyLast D.lazySim) (D.setup fun _ _ => pure (emptyTag, [])) D.red.own n

end lazy
end Data
end Sylvanite.Final
