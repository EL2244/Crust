import Graupel.Statement.Reductions.Forger
open Graupel.Proof.Sign Graupel.Rejection
/-! # Graupel: the key-only forger that leaves some rejected attempts unwritten

A forgery may use the μ of an attempt that was opened and never finished, so a forger that writes H at each opening
could lose each such forgery. This forger rejects an attempt in advance with chance 1 - `most`, and writes nothing for
it. Other attempts are written, also those that are then rejected. The proof shows that, up to small terms, the caller
does not see the coin before it asks for the lock. So the step costs a factor near 1 / (1 - `most`), which is under
2 ^ 1.21. -/
noncomputable section
namespace Graupel.LastMessage
open Classical Finset Function Common
open Common (Layer)
open Graupel.Proof.Figures (coin)
open Graupel.Proof.Sign
variable {Q : Type} {R : Q → Type} (C : Caps) (E : Engine) (up : (z : Proof.Sign.Inner) → Prog Q R z.Ans)

/-- A bound on the simulator's rate of acceptance g(v) exp(-⟨e(c), r⟩ / L) at a good challenge. The proof shows it
where g is at most 0.5675 and each entry of r is at most 64 in size, and again after a move of r by norm at most 11,900. -/
def most : ℝ := 0.5676
/-- The simulated attempt, given that it was not rejected in advance: the rate of acceptance is divided by `most`. -/
def kept (r : Fin 128 → ℝ) : E.Shot := fun b k c dev u => E.P0.bind fun l =>
  (Proof.Figures.coin (E.g l * Real.exp (-Rejection.slope * ∑ k, autocorrelation c k * r k) / most)).bind fun acc =>
    outcome l acc dev (scaledNonce (E.nonce b k) - u)
/-- Drops the values written at 16 inputs of H. -/
def erase (set : Cover) (y : Fin 16 → Bytes) : Cover := fun z => if ∃ j, y j = z then none else set z
/-- With chance 1 - `most` an opening with a message is rejected in advance. It shows a uniform w, reads the oracle H
itself, and no written value, at the 16 inputs that μ and w give, and drops any value written at these inputs. If one
of the 16 challenges is good, it picks the first and draws v from `P0`, with all accept bits false. Other openings are
simulated by `soon`, with outcomes from `kept` and with written values. -/
def sparing (k : Proof.Sign.Plain) : Code R Inner.Ans E.Block (Fin 8) Unit Cover :=
  let c := soon C up (fresh C E) (fun x b c => sample (kept E k.r b x.k c x.dev x.u)) k.pk.A k.T
  { c with
    opens := fun x mu b set => sample (Proof.Figures.coin most) >>= fun
      | true => c.opens x mu b set
      | false => do
        let w ← sample (unif (Vec 6 Fq)); let y := x.cells k.pk.A mu w
        let o ← each 16 fun j => up (.inl (.h (y j)))
        let h ← (firstGood (← balls (Proof.Sign.read up set) o)).elim (pure none) fun j =>
          (fun l => some (short (o j), ⟨j, l, fun _ => false⟩, modq 0)) <$> sample E.P0
        pure (w, h, erase set y) }
/-- The forger `Graupel.toForger` with `sparing` in place of `simulated`. It gets the seed, the matrix and t of a
stock key, and a step makes at most 34 oracle calls. It outputs the adversary's forgery unchanged, or the same fixed
pair if there is none, as when `watch` has dropped it. -/
def toForger : Layer Given InReply Output ((Rho × Mat) × Vec 6 Fq) (fun _ : Bytes => Out) (Bytes × Sig) :=
  { Graupel.toForger C E with host := hosting C (sparing C E outer) (·.pk) }
end Graupel.LastMessage
