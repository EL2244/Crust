import Moulin.Proof.Signer.U.SpecLaw
import MoulinUnaided.Proof.Shared.FirmRosterWideSpec
import MoulinUnaided.Whole.StrongGame
/-! # Strong unforgeability on one flat game

This module states claims of strong unforgeability (SU) on complete attempts for one game. In this game, key
generation starts only on a committee whose first honest party i_0 stands among the first l + 1 places, for some l
below 127. One list serves all keys, and the adversary names no place. The places appear only in the bound, and each
of the l + 1 places pays its own terms. `Bound` assumes a cap N on attempts of at most 2^200. It covers the win on
points and the win on the named message, at each order a with 1 < a and a at most 2^16. Its terms are the checks,
twice the hiding of the lattice commitment after the final check, and the bound on the ideal signer F_sign with the
strong win. The win on the named message adds a collision term. This bound is not the per-place bound for (SU) from
the proof. For a quantum adversary, the bound on the named message says nothing at the joint counts of the parameter
rows. `Figure` relates each capped machine to F_sign through given per-place terms. The module states no row and no
witness. It also makes no claim that a forgery for (U) wins here. The solvers' advantages stay as terms. The game makes no
claim on corruption or on leaks chosen over time. -/
open Moulin.Proof MoulinUnaided.Whole.Committees MoulinUnaided.Whole.Lines MoulinUnaided.Whole.StrongWin
noncomputable section
namespace MoulinUnaided.Whole.Real.Listed
open Classical Finset Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Proof.Chain (law21)
open Moulin.Engine (Task)
open MoulinUnaided.Whole.KeyStore (Store)
open MoulinUnaided.Whole.StrongWin.Flat (onPlea)
open Common (Gains)
variable {G : Setup} {l : Places} {k : Kit G} {byMsg : Bool} (idle : Fin 128 → Party G × Moulin.Engine.Task (eng G))
  (A : Player l k (StrongWin.verdict byMsg))
/-- The adversary of the ideal signer F_sign with the strong win, for keys whose first honest party stands at place `x`.
It runs `A` at place `x` with the tasks `idle` and the output map `onPlea`. It passes the run through the deferring
layer. It then runs the result with the ring store and with the matrix A written into the SHAKE128 streams as `but x`
gives. This writing is programming and not a trapdoor. -/
def caller (x : Fin 128) : Firm.Caller := (Taken.Firm.own Store.ring (KeyStore.withTrapdoors (but x))).run
  ((defer G _ _ _).run (boxed idle onPlea A x))
def forging (v : Gains) (M : ℕ) (a : ℝ) (x : Fin 128) : ℝ := checks G + 2 * Parts.hides G + Firm.bound G.caps law21 a
  ((inner v M k).under id (131 * 1024 * (360 * M + 2270))) (131 * 32 * (360 * M + 2270)) (caller idle A x)
def again (v : Gains) (M : ℕ) (k : Kit G) : ℝ :=
  ((inner v M k).under id (2 * (360 * M + 2270))).collide 1 (1024 * (93600 * M + 590464)) (1 / 2 ^ 512)
def Bound : Prop := Each fun G l k idle => G.N ≤ 2 ^ 200 → ∀ a, 1 < a → a ≤ 2 ^ 16 →
  Against l k (StrongWin.verdict false) (fun A v M => Within idle onPlea A v M (forging idle A v M a)) ∧
  Against l k (StrongWin.verdict true) fun A v M => Within idle onPlea A v M fun x => forging idle A v M a x + again v M k
/-- For every sized setup and every capped machine `F`, assume that `Y x` bounds what `caller` solves for `F.shadow` at
each place `x` of `lines l` and each `r` below `G.R`. Then `F` is close to the game, with the term of F_sign at `Y x`
for each place `x`, with error 0 for the win on points and error `e` for the win on the named message. -/
def Figure : Prop := Each fun G l k idle => Parts.Sizes.Sized G k →
  (∀ (F : Machine l k (StrongWin.verdict false)) e (Y : Fin 128 → ℝ), Capped F e →
    (∀ x ∈ Lines.lines l, ∀ r < G.R, Firm.solved G.caps r (caller idle F.shadow x) ≤ Y x) →
    Close idle onPlea F 0 fun x => Firm.Wide.forging G (Y x)) ∧
  ∀ (F : Machine l k (StrongWin.verdict true)) e (Y : Fin 128 → ℝ), Capped F (some e) →
    (∀ x ∈ Lines.lines l, ∀ r < G.R, Firm.solved G.caps r (caller idle F.shadow x) ≤ Y x) →
    Close idle onPlea F e fun x => Firm.Wide.forging G (Y x)
def Claims : Prop := Bound ∧ Figure
end MoulinUnaided.Whole.Real.Listed
