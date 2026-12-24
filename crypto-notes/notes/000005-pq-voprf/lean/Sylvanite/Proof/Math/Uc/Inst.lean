import Sylvanite.Spec.Math.Uc.Inst
import Sylvanite.Proof.Math.Uc.Defs
import Sylvanite.Spec.Uc.Sylvanite
import Sylvanite.Spec.Final.RedEcho
import Sylvanite.Proof.Math.Final.Setting
/-!
Lowerings that compute what the typed programs compute: `Lowers`, `Agrees` for every program the laws mention, and
`agrees_lower` for the bridge of a setting.
-/
namespace Sylvanite.Final.Uc
open Function (partialInv)
open Bridge
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (W : (C.suite N).Codec)
  {Leak : Type} {Y : Parties C N Leak} {Good : P.PkWit → Prop}

variable {X : (typed W Y Good).ClientSim} (dev : X.Dev → P.F) (L : (typed W Y Good).Last)
  (E : Finder C N) (Ec : (typed W Y Good).Echo X) (ι : ∀ q, Comp Bytes (RB Bytes Block) (TR C N q))

/-- Under `O`, the lowered program computes what `c` computes under `H`. -/
def Lowers (O : Bytes → Block) (H : ∀ q, TR C N q) {α} (c : Comp (TQ C N) (TR C N) α) : Prop :=
  (c.subst ι).eval O = c.eval H

variable {W} in
/-- This holds of every program that the laws mention. -/
structure Agrees (O : Bytes → Block) (H : ∀ q, TR C N q) : Prop where
  str : ∀ b, H (.inl b) = O b
  derive : ∀ m l, Lowers ι O H ((typed W Y Good).derive m l)
  keyGen : ∀ s, Lowers ι O H ((typed W Y Good).keyGen s)
  blindEval : ∀ k t r, Lowers ι O H ((typed W Y Good).blindEval k t r)
  evaluate : ∀ k t x, Lowers ι O H ((typed W Y Good).evaluate k t x)
  verify : ∀ k t x y, Lowers ι O H ((typed W Y Good).verify k t x y)
  upkeep : ∀ k, Lowers ι O H ((typed W Y Good).upkeep k)
  validate : ∀ pk r, Lowers ι O H ((typed W Y Good).validate pk r)
  shorten : ∀ pk, Lowers ι O H ((typed W Y Good).shorten pk)
  stored : ∀ sh r, Lowers ι O H ((typed W Y Good).stored sh r)
  blind : ∀ k t xs, Lowers ι O H ((typed W Y Good).blind k t xs)
  finalize : ∀ st r, Lowers ι O H ((typed W Y Good).finalize st r)
  fn : ∀ pk r t x, Lowers ι O H ((typed W Y Good).fn pk r t x)
  start : ∀ k t l, Lowers ι O H (X.start k t l)
  finish : ∀ st r, Lowers ι O H (X.finish st r)
  xfn : ∀ k d t x, Lowers ι O H (X.fn k d t x)
  name : ∀ r, Lowers ι O H (L.name r)
  point : ∀ k t x, Lowers ι O H (L.point k t x)
  permit : ∀ r t n, Lowers ι O H (L.permit r t n)
  verdict : ∀ r t n m b, Lowers ι O H (L.verdict r t n m b)
  reply : ∀ st, Lowers ι O H (Ec.reply st)
  again : ∀ pk t r a, Lowers ι O H (Ec.again pk t r a)
  symbol : ∀ k r t x, Lowers ι O H (liftR (symbol W k r t x))

theorem agrees_lower (T : Final.Setting C N) {Y : Parties C N Leak} {X : (typed T.W Y Good).ClientSim}
    (L : (typed T.W Y Good).Last) (Ec : (typed T.W Y Good).Echo X) (O) :
    Agrees L Ec T.β.lower O (T.ext O) := by
  constructor <;> intros <;> first | exact T.eval_subst_lower .. | rfl

end Sylvanite.Final.Uc
