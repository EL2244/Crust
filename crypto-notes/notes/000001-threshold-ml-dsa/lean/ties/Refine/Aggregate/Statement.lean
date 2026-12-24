import Refine.Aggregate.Statement.Whole

/-! # The crate aggregate-verify refines the verifier of two-layer Moraine

The claims are on the default build (no feature vector or clmul) of the two-layer form on the module digest, for each
function in place of SHA-512 and for values that these calls made. Those on loading, checking and the games take the
premise Stored on the files that the crate ships. No claim shows that a system loads, so code that refuses all meets them.
Scripts serve the rest: test/aggregate-unpack-run.sh proves Unpacks on the files, and test/aggregate-run.sh runs the
translated code on stored aggregates. The accessors of files, the sort of keys and SHA-512 are models. A message in
prehashed form stands for its digest alone. The bound has the size and limits of the model's: a term for each honest key,
a list decoder in each reduction (under 2^95 gates at Outer.koetter), and an error of 2^-78 at 2^64 calls and 1/2 at 2^128. -/

noncomputable section
namespace Refine.Aggregate
open Aeneas Aeneas.Std Aggregate.Iop Aggregate.Iop.Mod.Scheme aggregate_verify Aggregate.Reader Aggregate.Reader.Mod Refine.Aggregate Common
open _root_.Aggregate Aggregate.Form
open Aggregate.Iop.KeyLists (addr Addr)

/-- **Refinement.** Each call named here returns on all bytes and gives what the model gives. -/
def Claim : Prop := Made ∧ Filled ∧ Trusted ∧ Written ∧ Weighed ∧ Listing ∧ Paired ∧ Compared ∧ Loads ∧ Opened ∧ Read ∧
  Verified ∧ VerifiedEach ∧ Foreign ∧ Refined ∧ Apart ∧ Registered ∧ Rebuilt ∧ Screened

/-- The premise Stored, which does not read the hash. -/
def Tables (files : Usize → Slice U8 × Slice U8 × Slice U8) (F : Fixed Nw) : Prop :=
  ∃ file, ∀ h, @Stored F ⟨h, files⟩ file

/-- **The game carries, for adversaries that call G.** The code runs on the function that G and any r give. -/
def Carried : Prop := ∀ files F, Tables files F → ∀ b S U [Fintype In] r (A : Attacker F b S U In Val),
  game files (patch · r) A forged ≤ advantage (plain A).machine ∧
    game files (patch · r) A misweighed ≤ unextracted (plain A).machine

/-- **The game with registration carries,** with SHA-512 as a random oracle on byte strings, and with the counts that the
model's bounds on demand read. -/
def CarriedWhole : Prop := ∀ files F, Tables files F → Commits F → ∀ b U [Fintype (Slice U8)] [Fintype Block] (A : Forger F b U),
  wholeGame files A forged ≤ advantage (reader A).whole.machine ∧
  wholeGame files A misweighed ≤ unextracted (reader A).whole.machine ∧
  (∀ n c, (∀ pk, (A pk).Calls (·.isRight) n) → (∀ pk, (A pk).Calls (· matches .inl (.register _)) c) →
    Hashes (reader A).whole n ∧ (reader A).Reads Built.named n 16129 ∧ (reader A).Registers (c + n + 1)) ∧
  ∀ m, (∀ pk, (A pk).Calls (· matches .inl (.sign ..)) m) → (reader A).Signs m

open Mod.Fidelity.End Lazy Digest.Family in
/-- **The bound on the code at the built circuit,** for a classical adversary that calls SHA-512 n times. The lists pass the
circuit's three tests, the packed files decode to these lists, and F₀ has ExpandA, the absent key and the crate's keys. -/
def Bound : Prop := ∀ files F₀ file P sol, SolverOk sol → Passed file P → F₀.eA = Built.expand → F₀.absent = Registry.absent →
  (∀ h, ∀ p ∈ pins.two_layer.TWO_LAYER.val, wds p.pin.key.val = List.ofFn (F₀.key (byte p.class)) ∧ @Unpacks ⟨h, files⟩ file p) →
  ∀ b U n [Fintype (Slice U8)] [Fintype Block] (A : Forger (fixed F₀ file P sol) b U), (∀ pk, (A pk).Calls (·.isRight) n) →
    let B := reader A
    let aim (u : Fin U) (pk : Fin U → Common.Bytes) := addr (pk u)
    wholeGame files A misweighed ≤ Outer.error n ∧ wholeGame files A forged ≤ Outer.error n +
      ∑ u, (∑ r, lwe module (mix module r (overStreams
          (Lazy.tester (streams Addr) Built.named B (aim u) (· = u) (Outer.Relation (fixed F₀ file P sol))))) +
        (mldsa65 Fips204.real b).euf .closed (Lazy.forger (streams Addr) Built.named B (aim u) (· = u) u) +
        (Built.layers F₀ file P sol b Built.onRequest).decided (Lazy.player Built.named B (aim u) (· = u)))

open Mod.Fidelity.End Lazy Digest.Family in
/-- **The counts of the programs that Bound names,** for an adversary with n calls of SHA-512, c registrations and m
requests for signatures: the samples of a tester, the streams and requests of a forger, and the salts of a player. The player's
reads of streams are not stated. -/
def Counts : Prop := ∀ files F₀ file P sol, SolverOk sol → F₀.eA = Built.expand → F₀.absent = Registry.absent →
  (∀ h, ∀ p ∈ pins.two_layer.TWO_LAYER.val, wds p.pin.key.val = List.ofFn (F₀.key (byte p.class)) ∧ @Unpacks ⟨h, files⟩ file p) →
  ∀ b U n c m [Fintype (Slice U8)] [Fintype Block] (A : Forger (fixed F₀ file P sol) b U), (∀ pk, (A pk).Calls (·.isRight) n) →
    (∀ pk, (A pk).Calls (· matches .inl (.register _)) c) → (∀ pk, (A pk).Calls (· matches .inl (.sign ..)) m) →
    let B := reader A
    let aim (u : Fin U) (pk : Fin U → Common.Bytes) := addr (pk u)
    ∀ u, (∀ r, (mix module r (overStreams (Lazy.tester (streams Addr) Built.named B (aim u) (· = u)
        (Outer.Relation (fixed F₀ file P sol))))).Calls (fun _ => true) (2 * (n + 16129))) ∧
      (∀ pk k, (Lazy.forging (streams Addr) Built.named B (aim u) (· = u) u pk k).Calls (·.isRight) (n + 16129)) ∧
      (∀ pk, (Lazy.forger (streams Addr) Built.named B (aim u) (· = u) u pk).Calls (fun _ => true) m) ∧
      ∀ keys s, (Lazy.playing Built.named B (aim u) (· = u) keys s).Calls (·.isLeft) (c + n + 1)

end Refine.Aggregate
