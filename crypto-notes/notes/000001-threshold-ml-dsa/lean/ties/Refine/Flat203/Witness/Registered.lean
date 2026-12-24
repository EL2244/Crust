import Refine.Flat203.Main
import Refine.Flat203.Proof.Same.RegWitness
import Refine.Flat.Proof.Witness.Sample
import Refine.Flat.Proof.Game.Missed

/-! # The premises of the claims on the registered form can be met, and the code accepts -/

noncomputable section
namespace Refine.Flat203.Witness.Registered
open Aeneas Aeneas.Std Result Classical Common _root_.Aggregate Refine.Flat Refine.Registration Refine.Flat203.Listed
open Refine.Aggregate (Sha Block slice)
open Aggregate.Flat3 (Val)
open Aggregate.Flat (Addr)
open Aggregate.Flat.Ring (Stream)

/-- The inputs of the model's hash, and the inputs and outputs of SHA-512, are finite types. -/
theorem finite : Nonempty (Fintype (Aggregate.Registered.In suite)) ∧ Nonempty (Fintype (Slice U8)) ∧ Nonempty (Fintype Block) := Listed.finite

/-- Each function in the place of SHA-512 meets the premise on files and frames. -/
theorem under (h : Sha) : ∃ G T, Listed.Under ⟨h, slice Tables.terms, slice Tables.constants⟩ G T := under_met h

/-- No frame is a proper prefix of another. -/
theorem prefixFree {z z' j j'} (h : 0 < frames.width z) (h' : 0 < frames.width z') (e : frames.frame z j <+: frames.frame z' j') :
    frames.frame z j = frames.frame z' j' := prefix_free h h' e

/-- The code accepts some object under some function. -/
theorem plays : ∃ h y pairs, Listed.code h y = ok (some pairs) ∧ pairs ≠ [] := plays_of registeredRefined

/-- Some keys, streams, message, signatures and digest meet the premises of completes. The proof takes a published test vector. -/
theorem signed : ∃ (T : Addr → Stream) (x : Aggregate.Registered.Claim) (sig z : _),
    Listable x.keys ∧ x.Signed sig ∧ x.Filled (pairsOf T) sig z ∧ x.Sums (pairsOf T) z := Listed.signed

/-- Take a list that can be registered, fixed streams T, present signers with distinct addresses and pairs, a message of at
most 207 bytes, valid signatures and their digest. Some prover makes at most 27 · 2^34 calls of SHA-512, and the code refuses its header and object with a
chance of 2^-43 at most. SampleInBall must end within 264 bytes, or 136 for messages over 71 bytes, where FIPS 204 allows
no bound under 221. No signer and no named prover enters. -/
theorem completes [Fintype (Slice U8)] [Fintype Block] {T : Addr → Stream} {x : Aggregate.Registered.Claim} (hl : Listable x.keys)
    {sig z} (a : x.Signed sig) (b : x.Filled (pairsOf T) sig z) (e : x.Sums (pairsOf T) z) :
    ∃ n ≤ 27 * 2 ^ 34, SomeProver T n (1 / 2 ^ 43) fun h π => Listed.code h (playOf x π) = ok (some x.pairs) :=
  completes_of registeredRefined hl a b e

/-- A control: against a code that accepts the key that it is given, an adversary with no call wins surely. -/
theorem winnable (b) [Fintype (Slice U8)] [Fintype Block] :
    onBytes (F := digested b) (U := 1) (fun _ pk => ok (some [(pk, [])])) id (fun pk => pure (pk 0)) = 1 :=
  Refine.Flat.Witness.won _

/-- The empty inputs. -/
def nothing : Listed.Play := ⟨keysOf [], slice [], slice [], slice []⟩
/-- A control on extraction: a code that accepts all is caught surely on the empty list, which fails the test on sizes. -/
theorem caught (T : Addr → Stream) [Fintype (Aggregate.Registered.In suite)] [Fintype (Slice U8)] [Fintype Block] :
    missed (w := 216) (Refine.Registration.cells suite tag) T (fun _ (_ : Listed.Play) => (ok (some ()) : Result (Option Unit)))
      (fun y => (Aggregate.Registered.system suite).verify (pairsOf T, y.read.1) y.read.2)
      (fun y log => y.read.1.Sized ∧
        y.read.1.Holds (pairsOf T) ((Aggregate.Registered.system suite).extract log (pairsOf T, y.read.1) y.read.2))
      (pure nothing) = 1 := by
  refine missed_one _ _ _ _ _ _ (fun h r e => by obtain rfl := Result.ok.injEq.mp e; rfl) fun _ log hf => ?_
  obtain ⟨-, ⟨i, hi⟩, hs, -⟩ := hf.1
  have := hs hi
  have e : nothing.read.1.keys = [] := by
    show nothing.keys = []
    simp [Listed.Play.keys, nothing, keysOf]
  rw [e] at this
  simp at this

end Refine.Flat203.Witness.Registered
