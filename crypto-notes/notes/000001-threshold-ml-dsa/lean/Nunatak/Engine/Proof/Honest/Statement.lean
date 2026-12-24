import Nunatak.Engine.Proof.Honest.Play
import Nunatak.Engine.Proof.Toward.Eager
/-! # Two honest signers: the claims

Over a uniform table of hidden seeds, the engine agrees with the engine in which a run whose other signer is honest
computes on shapes (`Ops.honest`). The forger sees of such a run only the shape of each body and each verdict, and the
verdicts have one law in both. `HonestAgree` states this for live runs. `HonestFirst` states more: the law of the kind of the
first slip is also the same. -/
noncomputable section
namespace Nunatak.Engine
open Classical Finset Function Common Nunatak.Protocol
open scoped ENNReal

section Hosts
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable [EarlyRule] (H : Bytes → Out) (E : Rho → Mat) {F : Field₂} {M : EtaMac}
  (Fpr : PairKey → Sid → Seed F M) (c : Corruption) (a : Rho × Mat) (s : Pair) (named : Party → ModPair)
  (keys : Party → PairKey)
/-- The engine over a table of seeds in which the runs whose other signer is honest compute as `π`. -/
def hostPlay (π : Play F M) (pc : Party → ModPair) (κ : FieldKernel F M) (Θ : SeedTable F M) : (x : FCall (EW H E) F M) →
    (RState F M × EagerState F M) × Table F M → PMF (FReply (EW H E) F M x × (RState F M × EagerState F M) × Table F M) :=
  under (oracles H E) (engineWith c (Ops.play π (hookEager H E Fpr c a s named keys κ Θ) a.2 c pc))
/-- **The engine with two honest signers on shapes**, over a table of seeds: as `hostEager`, with the operations
`Ops.honest`. -/
def hostHonest (pc : Party → ModPair) (κ : FieldKernel F M) (Θ : SeedTable F M) : (x : FCall (EW H E) F M) →
    (RState F M × EagerState F M) × Table F M → PMF (FReply (EW H E) F M x × (RState F M × EagerState F M) × Table F M) :=
  under (oracles H E) (engineWith c (Ops.honest (hookEager H E Fpr c a s named keys κ Θ) a.2 c pc))
/-- The log of signing and the kind of the first slip, if any, of a state of the engine over a table of seeds. -/
def firstEager (u : (RState F M × EagerState F M) × Table F M) : Log × Option SlipKind := (u.1.2.proto.log, u.1.1.slips.head?)
end Hosts

/-- **Two families of hosts agree up to the first slip in the mean over a uniform table**: for every program, every test `f`
of its result and the log, and every test `g` of the kind of the first slip, the mean of `f` on live runs plus that of `g`
on the others is the same for both families. -/
def SameFirst {Q : Type} {R : Q → Type} {σ τ ι : Type} [Fintype ι] [Nonempty ι]
    (h : ι → (x : Q) → σ → PMF (R x × σ)) (s : σ) (o : σ → Log × Option SlipKind)
    (h' : ι → (x : Q) → τ → PMF (R x × τ)) (t : τ) (o' : τ → Log × Option SlipKind) : Prop :=
  ∀ (α : Type) (p : Prog Q R α) (f : α × Log → ℝ≥0∞) (g : SlipKind → ℝ≥0∞),
    (mean (unif ι) fun Θ => mean (lawWith (h Θ) p s) fun r => (o r.2).2.elim (f (r.1, (o r.2).1)) g) =
      mean (unif ι) fun Θ => mean (lawWith (h' Θ) p t) fun r => (o' r.2).2.elim (f (r.1, (o' r.2).1)) g

/-- **Two honest signers may run on shapes, on live runs.** For every hash, ExpandA, field of the checks, field of the tag on
`η`, function in place of the PRF, corruption, matrix, stock key, named pieces, named pair keys, pieces of the honest dealer
and kernel of the hidden signing fields that reads only what a framed kernel may read, the engine over a uniform table of
seeds agrees on live runs with the engine with two honest signers on shapes. It says nothing of runs with a slip. -/
def HonestAgree : Prop := ∀ [EarlyRule] (H : Bytes → Out) (E : Rho → Mat) (F : Field₂) (M : EtaMac)
    (Fpr : PairKey → Sid → Seed F M) (c : Corruption) (a : Rho × Mat) (s : Pair) (named : Party → ModPair)
    (keys : Party → PairKey) (pc : Party → ModPair) (κ : FieldKernel F M), κ.Reads c →
  SameMix (hostEager H E Fpr c a s named keys pc κ) startEager seenEager
    (hostHonest H E Fpr c a s named keys pc κ) startEager seenEager

/-- **Two honest signers may run on shapes, up to the first slip.** With the premises of `HonestAgree`, the two engines agree
on live runs, and the kind of the first slip has one law in both. It says nothing of what follows the first slip. -/
def HonestFirst : Prop := ∀ [EarlyRule] (H : Bytes → Out) (E : Rho → Mat) (F : Field₂) (M : EtaMac)
    (Fpr : PairKey → Sid → Seed F M) (c : Corruption) (a : Rho × Mat) (s : Pair) (named : Party → ModPair)
    (keys : Party → PairKey) (pc : Party → ModPair) (κ : FieldKernel F M), κ.Reads c →
  SameFirst (hostEager H E Fpr c a s named keys pc κ) startEager firstEager
    (hostHonest H E Fpr c a s named keys pc κ) startEager firstEager
end Nunatak.Engine
