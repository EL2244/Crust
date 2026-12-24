import Nunatak.Proof.Cut
import Nunatak.Proof.Plan
import Nunatak.Proof.Mask.Plan
/-! # The games of the first phase, as kernels on the cut state

Under fixed functions in place of the hash and of ExpandA, each answer of the first phase has a law: the game at depth
`d`, in which an attempt whose previous attempt on its nonce has an index below `d` draws a fresh hidden nonce piece
with the nonce's rounding (`gK`), and the distinguisher's answer with its sample at attempt `τ` (`pK`). -/
noncomputable section
namespace Nunatak.Detach
open Classical Finset Function Common Cut
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal

/-- The nonce's pieces for an attempt: a fresh hidden piece with the same rounding if `cond` holds of the previous attempt,
and else the nonce's own. -/
def freshIf (cond : Option ℕ → Bool) (J : Piece) (X : Piece → NoncePiece) (prev : Option ℕ) : PMF (Piece → NoncePiece) :=
  if cond prev then (redrawn J X).map (update X J) else PMF.pure X
/-- The previous attempts below `d`. -/
def below (d : ℕ) (prev : Option ℕ) : Bool := prev.elim false (· < d)
/-- The law of `refresh`. -/
def fresh (d : ℕ) : Piece → (Piece → NoncePiece) → Option ℕ → PMF (Piece → NoncePiece) := freshIf (below d)

theorem law_refresh (d : ℕ) (J : Piece) (X : Piece → NoncePiece) (prev : Option ℕ) :
    law (refresh (Q := Empty) (R := fun _ => Unit) d J X prev) = fresh d J X prev := by
  unfold refresh fresh freshIf below
  split_ifs
  · rw [Gyre.Online.law_map, Gyre.Online.law_sample]; rfl
  · exact Gyre.Online.law_pure _

/-- The view of an attempt under a fixed hash. -/
def viewOf (H : Bytes → Out) (A : Mat) (s : Pair) (X : Piece → NoncePiece) (b : Piece → Vec 6 Fq)
    (u : Piece → Vec 6 (Fin 16)) (mu : Bytes) : View :=
  (w1Of (x's A X b u), psi'Of (x's A X b u) (cOf H mu (w1Of (x's A X b u))) s, psiOf X (cOf H mu (w1Of (x's A X b u))) s)

theorem outcome_fixed (H : Bytes → Out) (A : Mat) (s : Pair) (X : Piece → NoncePiece) (b : Piece → Vec 6 Fq)
    (u : Piece → Vec 6 (Fin 16)) (mu : Bytes) : outcome (fixedHash H) A s X b u mu =
      pure (viewOf H A s X b u mu, ctOf H mu (w1Of (x's A X b u)), cOf H mu (w1Of (x's A X b u))) := rfl

/-- What `settle` gives under a fixed hash. -/
def settleVal (H : Bytes → Out) (A : Mat) (s : Pair) (J : Piece) (X : Piece → NoncePiece) (P : Piece → AttemptPiece)
    (mu : Bytes) : Shown × Option Sig :=
  let v := viewOf H A s X (fun K => maskImage A (P K)) (fun K => dither'Of (P K)) mu
  if Passes (image A s) (cOf H mu v.1) v then
    ((v, some (dither (X J), P J)), some (signature A (image A s) (ctOf H mu v.1) (cOf H mu v.1) (gOf X) v
      (ditherSum fun K => dither (X K)) (maskSum P)))
  else ((v, none), none)

theorem settle_fixed (H : Bytes → Out) (A : Mat) (s : Pair) (J : Piece) (X : Piece → NoncePiece)
    (P : Piece → AttemptPiece) (mu : Bytes) : settle (fixedHash H) A s J X P mu = pure (settleVal H A s J X P mu) := rfl

/-- What a true attempt gives, with the hidden attempt piece `p`. -/
def trueGives (H : Bytes → Out) (A : Mat) (s : Pair) (J : Piece) (X : Piece → NoncePiece) (P : Piece → AttemptPiece)
    (p : AttemptPiece) (mu : Bytes) (stop : Bool) : Gives :=
  ⟨X, ((settleVal H A s J X (update P J p) mu).1.1.1, (settleVal H A s J X (update P J p) mu).1.1.2.1),
    (settleVal H A s J X (update P J p) mu).1.1.2.2, (settleVal H A s J X (update P J p) mu).1.2,
    (settleVal H A s J X (update P J p) mu).2, stop⟩

/-- The game at depth `d`: an attempt whose previous attempt on its nonce is below `d` draws a fresh hidden nonce piece,
every attempt is true, and attempt `j` stops the run if `stop j`. -/
def gK (H : Bytes → Out) (A : Mat) (s : Pair) (d : ℕ) (stop : ℕ → Bool) : Kern := fun j J X prev P _ mu =>
  (fresh d J X prev).bind fun X => (unif AttemptPiece).map fun p => trueGives H A s J X P p mu (stop j)

/-- A program with no calls. -/
abbrev Closed := Prog Empty fun _ => Unit

theorem law_true_step (H : Bytes → Out) (A : Mat) (s : Pair) (J : Piece) (X : Piece → NoncePiece)
    (P : Piece → AttemptPiece) (mu : Bytes) :
    (law ((sample (unif AttemptPiece) : Closed _) >>= fun p => settle (fixedHash H) A s J X (update P J p) mu >>=
      fun r => (pure (X, update P J p, r, false) : Closed _))).map Gives.of =
      (unif AttemptPiece).map fun p => trueGives H A s J X P p mu false := by
  rw [Gyre.Online.law_bind, Gyre.Online.law_sample, PMF.map_bind, ← PMF.bind_pure_comp]
  refine congrArg _ (funext fun p => ?_)
  rw [settle_fixed, pure_bind, Gyre.Online.law_pure, PMF.pure_map]; rfl

theorem kern_detached (H : Bytes → Out) (expandA : Rho → Mat) (d : ℕ) (A : Mat) (s : Pair) :
    Kern.of (detachedAnswer (.plain H expandA) d A s) = gK H A s d fun _ => false := by
  funext j J X prev P msg mu
  have e : detachedAnswer (.plain H expandA) d A s j J X prev P msg mu =
      ((refresh d J X prev : Closed _) >>= fun X' => (sample (unif AttemptPiece) : Closed _) >>= fun p =>
        settle (fixedHash H) A s J X' (update P J p) mu >>= fun r => (pure (X', update P J p, r, false) : Closed _)) :=
    rfl
  simp only [Kern.of, e]
  rw [Gyre.Online.law_bind, law_refresh, PMF.map_bind]
  exact congrArg _ (funext fun X' => law_true_step H A s J X' P mu)

theorem kern_true (H : Bytes → Out) (expandA : Rho → Mat) (A : Mat) (s : Pair) :
    Kern.of (trueAnswer (.plain H expandA) A s) = gK H A s 0 fun _ => false := by
  funext j J X prev P msg mu
  have hf : fresh 0 J X prev = PMF.pure X := by
    unfold fresh freshIf below; rw [if_neg]; cases prev <;> simp
  have e : trueAnswer (.plain H expandA) A s j J X prev P msg mu =
      ((sample (unif AttemptPiece) : Closed _) >>= fun p => settle (fixedHash H) A s J X (update P J p) mu >>=
        fun r => (pure (X, update P J p, r, false) : Closed _)) := rfl
  simp only [Kern.of, e, gK, hf, PMF.pure_bind]
  exact law_true_step H A s J X P mu

/-- What the sample `b` gives at the distinguisher's own attempt, with the dither of `p`. -/
def probeGives (H : Bytes → Out) (A : Mat) (s : Pair) (J : Piece) (X : Piece → NoncePiece) (P : Piece → AttemptPiece)
    (b : Vec 6 Fq) (p : AttemptPiece) (mu : Bytes) : Gives :=
  ⟨X, ((viewOf H A s X (update (fun K => maskImage A (P K)) J b) (update (fun K => dither'Of (P K)) J (dither'Of p)) mu).1,
    (viewOf H A s X (update (fun K => maskImage A (P K)) J b) (update (fun K => dither'Of (P K)) J (dither'Of p)) mu).2.1),
    (viewOf H A s X (update (fun K => maskImage A (P K)) J b) (update (fun K => dither'Of (P K)) J (dither'Of p)) mu).2.2,
    none, none, true⟩

/-- The answer of the distinguisher `detachTest` at depth `d`, with the sample `b` at attempt `τ`. -/
def pK (H : Bytes → Out) (A : Mat) (s : Pair) (d τ : ℕ) (b : Vec 6 Fq) : Kern := fun j J X prev P _ mu =>
  (fresh d J X prev).bind fun X =>
    if j = τ then (unif AttemptPiece).map fun p => probeGives H A s J X P b p mu
    else (unif AttemptPiece).map fun p => trueGives H A s J X P p mu false

theorem kern_probe (H : Bytes → Out) (expandA : Rho → Mat) (d : ℕ) (a : Rho × Mat) (s : Pair) (b : Vec 6 Fq) (τ : ℕ) :
    Kern.of (probeAnswer (.plain H expandA) d a s b τ) = pK H a.2 s d τ b := by
  funext j J X prev P msg mu
  have e : probeAnswer (.plain H expandA) d a s b τ j J X prev P msg mu =
      ((refresh d J X prev : Closed _) >>= fun X' =>
        if j = τ then (fun x => (X', P, x)) <$> (probe (fixedHash H) false a.2 s b J X' P mu : Closed _)
        else (sample (unif AttemptPiece) : Closed _) >>= fun p => settle (fixedHash H) a.2 s J X' (update P J p) mu >>=
          fun r => (pure (X', update P J p, r, false) : Closed _)) := rfl
  simp only [Kern.of, e]
  rw [Gyre.Online.law_bind, law_refresh, PMF.map_bind]
  refine congrArg _ (funext fun X' => ?_)
  split_ifs with hj
  · have e2 : (probe (fixedHash H) false a.2 s b J X' P mu : Closed _) = (sample (unif AttemptPiece) : Closed _) >>=
        fun p => (pure (((viewOf H a.2 s X' (update (fun K => maskImage a.2 (P K)) J b)
          (update (fun K => dither'Of (P K)) J (dither'Of p)) mu, none), none), true) : Closed _) := rfl
    rw [e2, Gyre.Online.law_map, Gyre.Online.law_bind, Gyre.Online.law_sample, PMF.map_comp, PMF.map_bind,
      ← PMF.bind_pure_comp]
    refine congrArg _ (funext fun p => ?_)
    rw [Gyre.Online.law_pure, PMF.pure_map]; rfl
  · exact law_true_step H a.2 s J X' P mu

theorem detachTest_eq (H : Bytes → Out) (expandA : Rho → Mat) (fresh : Bool) (B : Forger (.plain H expandA)) (τ : ℕ)
    (a : Rho × Mat) (b : Vec 6 Fq) : detachTest (.plain H expandA) fresh B τ a b = (do
      let s ← sample Stock.key
      play (.plain H expandA) false B a s (probeAnswer (.plain H expandA) (if fresh then τ + 1 else τ) a s b τ)) := rfl
end Nunatak.Detach
