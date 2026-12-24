import Nunatak.Engine.Proof.AssembleEnds
import Nunatak.Engine.Proof.AssembleReads
import Nunatak.Engine.Proof.Honest.Levels
import Nunatak.Engine.Proof.Links.All
import Nunatak.Engine.Proof.Hosts.KeepWalk
import Nunatak.Engine.Proof.SimHop.Compact
import Nunatak.Engine.Proof.Toward.All
import Nunatak.Engine.Proof.Posterior.All
/-! # The chain of hosts from the real engine to the simulator

The real engine with random seeds agrees on live runs with the engine whose batches join signing with the seeds' own values.
The simulator agrees on live runs with the engine whose batches join signing with values drawn afresh. For either way of
joining, the engine agrees with the engine over a uniform table of seeds in which two honest signers run on shapes, the
dealer's answers are stored, and both proofs toward a corrupt signer are simulated. There the two ways of joining agree, and
the piece of the key that the corrupt party lacks is not read. This file joins these steps. -/
noncomputable section
namespace Nunatak.Engine.Assemble
open Classical Function Common Nunatak.Protocol
open scoped ENNReal

section Join
variable {Q σ τ υ ι : Type} {R : Q → Type} [Fintype ι] [Nonempty ι] {s : σ} {t : τ} {u : υ} {o : σ → Log × ℕ}
  {o' : τ → Log × ℕ} {o'' : υ → Log × ℕ}
theorem live_symm {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} (e : SameLive h s o h' t o') :
    SameLive h' t o' h s o := fun α p f hf => (e α p f hf).symm
theorem live_trans {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {h'' : (x : Q) → υ → PMF (R x × υ)}
    (e : SameLive h s o h' t o') (e' : SameLive h' t o' h'' u o'') : SameLive h s o h'' u o'' :=
  fun α p f hf => (e α p f hf).trans (e' α p f hf)
theorem mix_symm {h : ι → (x : Q) → σ → PMF (R x × σ)} {h' : ι → (x : Q) → τ → PMF (R x × τ)} (e : SameMix h s o h' t o') :
    SameMix h' t o' h s o := fun α p f hf => (e α p f hf).symm
theorem mix_trans {h : ι → (x : Q) → σ → PMF (R x × σ)} {h' : ι → (x : Q) → τ → PMF (R x × τ)}
    {h'' : ι → (x : Q) → υ → PMF (R x × υ)} (e : SameMix h s o h' t o') (e' : SameMix h' t o' h'' u o'') :
    SameMix h s o h'' u o'' := fun α p f hf => (e α p f hf).trans (e' α p f hf)
/-- Two hosts that read no table agree on live runs if they agree as constant families. -/
theorem live_of_mix {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)}
    (e : SameMix (fun _ : ι => h) s o (fun _ : ι => h') t o') : SameLive h s o h' t o' :=
  fun α p f hf => (mean_const _ _).symm.trans ((e α p f hf).trans (mean_const _ _))
end Join

section Chain
variable [EarlyRule] (H : Bytes → Out) (E : Rho → Mat) (F : Field₂) (M : EtaMac) (Fpr : PairKey → Sid → Seed F M)
  (c : Corruption) (a : Rho × Mat) (s : Pair) (named : Party → ModPair) (keys : Party → PairKey)
/-- For every framed kernel and all pieces of the honest dealer, the engine with random seeds agrees on live runs with the
engine over a uniform table of seeds in which both proofs toward a corrupt signer are simulated. -/
theorem toSeven (κ : FieldKernel F M) (hκ : κ.Reads c) (pc : Party → ModPair) :
    SameMix (fun _ : SeedTable F M => hostKernel H E Fpr c a s named keys pc (framed c a.2 (truePiece c s named) (EW H E) κ))
      startRandom seenRandom (hostSeven H E Fpr c a s named keys κ pc) startStage seenStage :=
  mix_trans (eagerAgree H E F M Fpr c a s named keys pc κ) <|
  mix_trans (honestAgree H E F M Fpr c a s named keys pc κ hκ) <|
  mix_trans (Links.linksAgree H E F M Fpr c a s named keys κ hκ pc) <|
  mix_trans (dealerProofHop H E F M Fpr c a s named keys κ hκ pc) (signerProofHop H E F M Fpr c a s named keys κ hκ pc)

/-- The engine with the true pieces whose batches join signing with the seeds' own values agrees on live runs with the engine
with the named pieces whose batches join signing with values drawn afresh. -/
theorem keep_redraw :
    SameLive (hostKernel H E Fpr c a s named keys (truePiece c s named) (keep c a.2 (truePiece c s named) (EW H E)))
      startRandom seenRandom (hostKernel H E Fpr c a s named keys named (redraw c a.2 (truePiece c s named) (EW H E)))
      startRandom seenRandom := by
  have e := Posterior.redrawHop H E F M Fpr c a s named keys (truePiece c s named) fun _ _ => rfl
  rw [Posterior.piecesUnread H E F M Fpr c a s named keys (redrawFields c a.2 (truePiece c s named)) (truePiece c s named)
    named fun p hp => update_of_ne hp _ _] at e
  exact live_of_mix <|
    mix_trans (toSeven H E F M Fpr c a s named keys _ (keepFields_reads c) _) <|
    mix_trans e (mix_symm (toSeven H E F M Fpr c a s named keys _ (redrawFields_reads c _ _) _))
end Chain

/-- **The real engine with random seeds and the engine over the planted hook agree on live runs**, given the steps of the
chain that other files prove. -/
theorem liveAgree_of (compact : SimHop.CompactAgree) (redraws : SimHop.RedrawAgree) : LiveAgree := by
  intro _ H E F M Fpr c a s named keys
  exact live_trans (keepAgree_holds H E F M Fpr c a s named keys) <|
    live_trans (keep_redraw H E F M Fpr c a s named keys) <|
    live_symm (live_trans (compact H E F M Fpr c a s named keys) (redraws H E F M Fpr c a s named keys))

/-- **The core of the simulation**, given the steps of the chain that other files prove. -/
theorem core_from (compact : SimHop.CompactAgree) (redraws : SimHop.RedrawAgree) : Core :=
  core_of (liveAgree_of compact redraws)
end Nunatak.Engine.Assemble
