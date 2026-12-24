import Graupel.Statement.Reductions.IdealGame
import Graupel.Statement.Reductions.SignSolvers
/-! # Graupel's reductions: the solvers on the table and on the generator

The file gives the layers `tabled` and `labelled`, which play all steps of the ideal signer, on a table or on blocks
that come from below, and return whether the caller forged. `toOpening` and `toCircular` are made from `tabled`, and
the solver `toBlocks` of the generator is made from `labelled`. Each runs its caller once, and keeps all oracles of
the signer, H among them, as private ones. -/
open Graupel.Proof.Sign Graupel.Reductions
namespace Graupel.Proof.Two.Sign
export Graupel.Proof.Sign (Caps Given Holder Marks Mid MidReply Output Plant Public Reply Rowed Top Tries hosting marking planted)
export Graupel (Gamma Residues GeneratorSeed Site Streams)
end Graupel.Proof.Two.Sign
noncomputable section
namespace Graupel.Proof.Two.Sign
open Classical Finset Function Common
open Graupel (Key)
open Common (Layer Nothing)
variable {Q β γ ρ σ : Type} {R : Q → Type} (C : Caps) (E : Engine)

/-- **The signing steps on the table that `rows` gives.** The layer draws ρ, the table's seed and A uniformly, and a
`Holder` for A at ρ: a key s = (s₁, s₂) of ML-DSA-65's distribution that passes the key test, t = A s₁ + s₂, Γ and
five lock secrets. It runs `rows` on the holder, which gives the generator's seed K, the rows under sk and the rows
under ok, and it sends the calls of `rows` below. It shows the caller ρ, t, the table's seed and both halves c0. It
then plays every step of the ideal signer itself. Calls for A at ρ and for the halves a at the seed get the written
values, all other points and oracles are its own, batches make blocks in the clear from K, and attempts run on the
holder's secrets. It returns whether the caller forged. -/
def _root_.Graupel.Reductions.tabled (rows : Holder → Prog Q R (Rowed E)) : Layer (Public E) (Reply E) Output Unit R Bool where
  σ := (Plant E × Holder × GeneratorSeed) × Tries E.Block × Unit
  Z := Top
  V := Sign.Top.Ans E
  ν := Top.dist E
  first _ := do
    let (rho, seed, A) ← sample (unif (Key × Key × Mat)); let k ← sample (holder E rho A)
    let r ← (rows k).via fun x => call (Sum.inl x)
    pure (⟨rho, k.T, seed, r.2.1.2, r.2.2.2⟩, (⟨rho, seed, A, r.2.1.1, r.2.2.1⟩, k, r.1), .start, ())
  host := hosting C (planted C E) (·.2.1.pk)
  last o s := (planted C E s.1).forges s.1.2.1.pk o s.2
/-- A solver of ring-LWE under the opening key with named payloads, made from `tabled`. Used in the proof alone. -/
def toSub := tabled C E (R := fun _ : E.sub.R => E.sub.R × E.sub.R) fun k => do
  let x ← sample E.main.secret; let r ← sample (E.main.drawn true x (E.pay x k.s k.γ))
  (fun y => (E.key x, r, y.1 + E.moved k.D, y.2)) <$> call (E.feed x k.s.1 + E.plain k.D)
/-- A solver of circular security with named payloads, made from `tabled`. Used in the proof alone. -/
def toCirc := tabled C E (R := fun _ : Pair × Gamma => GeneratorSeed × E.main.R × E.main.R) fun k => do
  let r ← call (k.s, k.γ); (r.1, r.2, ·) <$> sample (unif _)

/-- A holder for a uniform ρ and a uniform matrix A. -/
def holders : PMF Holder := (unif (Key × Mat)).bind fun x => holder E x.1 x.2
/-- **The signing steps on the blocks that `make` gives.** The caller is one that `toCore` leaves: it expects (ρ, A, t).
The layer draws a `Holder` for uniform ρ and A, and a uniform seed K for `make`. It plays every step of the ideal
signer itself, with the holder's secrets and its own oracles. At a batch within the cap on blocks, it draws the piece
u, the coin and an identifier for each block uniformly, takes each block with its streams from `make`, whose calls go
below, writes these values at their points and replies with u. A call of `Label` reads the written values first, and
otherwise the layer's own oracle. It returns whether the caller forged. -/
def _root_.Graupel.Reductions.labelled (make : GeneratorSeed → Prog Q R (Streams × E.Block)) : Layer Given MidReply Output Unit R Bool where
  σ := (Holder × GeneratorSeed) × Tries E.Block × Marks
  Z := Mid
  V := Sign.Mid.Ans
  ν := Mid.dist
  first _ := do
    let k ← sample (holders E); let K ← sample (unif GeneratorSeed); pure (k.given, (k, K), .start, fun _ => none)
  host := hosting C (marking C E make) (·.1.pk)
  last o s := (marking C E make s.1).forges s.1.1.pk o s.2
/-- **The solver of the generator.** It is `labelled` with one call to the problem `generator` for each block, which gives
streams and a block: the block of the problem's seed on these streams, or a fresh one. The seed that the layer draws
goes unread. The solver makes at most `C.blocks` calls to the problem, and writes at most three values for each block,
the streams among them. It answers an oracle call from its written values or by one call of its own oracle, and each
other step makes at most 35 calls of its own oracles. -/
def _root_.Graupel.Reductions.toBlocks := labelled C E (R := fun _ : Unit => Streams × E.Block) fun _ => call ()
end Graupel.Proof.Two.Sign
