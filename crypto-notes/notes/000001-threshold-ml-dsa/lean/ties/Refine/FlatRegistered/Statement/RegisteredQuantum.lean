-- Copied by test/flat-copies.py. Do not edit.
import Refine.FlatRegistered.Statement.Registered
import Refine.Flat.Statement.Readers

/-! # The quantum bounds on the code of the registered form

Flat/Statement/Readers gives the errors, the costs and the limits. The code derives the identifier in the same run. The
model's check makes up to 2^25 calls of its hash, registration included. -/

noncomputable section
namespace Refine.FlatRegistered.Listed
open Common _root_.Aggregate Refine.Flat Refine.Registration
open Refine.Aggregate (Sha)
open Aggregate.Registered (entries)
open Aggregate.Flat3 (Val)
open Aggregate.Flat (addr)

/-- **Quantum adversaries on the model's hash,** by the digest on uniform streams, with the error paid once or for each
key, and by extraction under each fixed table. -/
def Shadows : Prop := ∀ b (r : Sha) (a e : ℝ), 0 < a → 0 < e →
  let sha (G : Aggregate.Registered.In suite → Val) T := frames.patch (both G T) r
  let ε := Aggregate.Registered.quantumError suite a e
  (∀ [Fintype (digested b).proof.In] [AddCommGroup (digested b).proof.Out],
    DigestOnCode (F := digested b) code ε (2 ^ 25) entries Aggregate.Registered.Claim.places
      (.streams _ Aggregate.Flat.Ring.source.write) (Aggregate.Registered.extract suite) addr (3 / 2 ^ 276) Play.read sha) ∧
  ∀ T [Fintype (extracted b T).proof.In] [AddCommGroup (extracted b T).proof.Out],
    PlainOnCode (F := extracted b T) code ε (2 ^ 25) (Aggregate.Registered.extract suite) Play.read (sha · T)

end Refine.FlatRegistered.Listed
