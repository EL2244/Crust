import Aggregate.Built.Statement
import Aggregate.High.Statement
import Aggregate.High.Statement.Circuit
open Aggregate.Iop.Fidelity Aggregate.Lazy

/-!
# Two-layer Moraine near category 3: what a win of the inner game shows

Here the matrices and the root are those of the built circuit. The claims take `Premises`: three tests on the lists and
placements, and keys that differ. The script run/aggregate-kernel-ring.sh proves the tests in the kernel on the files of the build, in modules that it
generates. All but the joined bounds hold for any verifier of
the outer proof. No theorem reduces the three events to a standard assumption, and none shows that the relation can be met
at the built matrices. Where it cannot, these claims say nothing.
-/

noncomputable section
namespace Aggregate.High
open Classical Finset Aggregate.Iop Aggregate.Form Digest.Family
open Aggregate.Iop.Fidelity (limbs)
open Aggregate.Iop.Fidelity.Built (asked value)
open Aggregate.Iop.KeyLists (Addr addr)
open Common (Bytes)
open Fips204 (real Bound)

variable (F₀ : Fixed) (file : ℕ → List UInt8) (P : ℕ → Tie.Cert)

/-- The label of an input with its digest, or with its next chaining value. On all inputs this function has trivial
collisions, such as a round with no call, so only the calls of registration and of the native runs count. -/
def hash (c : Input) := ((proofs F₀ file).system.label c, (proofs F₀ file).system.key c (Built.value limbs c))
/-- The first collision among the calls `A`. -/
def firstClash (A : List Input) : Input × Input :=
  ((A ×ˢ A).find? fun x => x.1 ≠ x.2 ∧ hash F₀ file x.1 = hash F₀ file x.2).getD (idle.last, idle.last)
/-- The list is taken, the signers lie in it, and the statement names their addresses, keys and message. -/
def Names (T : Table) (π : InnerProof) (places : Finset Addr) (signer : Addr → Bytes × Bytes) : Prop :=
  Taken T π.list ∧ π.signers ⊆ range π.list.length ∧ π.msg.length ≤ 207 ∧
    places = π.signers.image (fun j => addr (key π.list j)) ∧
    ∀ j ∈ π.signers, signer (addr (key π.list j)) = (key π.list j, π.msg)

/-- The layer below the outer proof. -/
def layers (E : Engine) (b : Bound) : (form (fixed F₀ file) E b).Layers where
  Pf := InnerProof
  In := Input
  Dig := _
  Claim := Evaluation
  Fold := FoldRun
  hash := hash F₀ file
  accepts p x π := (π.list, π.salt) ∈ p.2.2 ∧ Names p.1 π x.places x.signer ∧ Runs F₀ file p.1 π x.digest
  holds c := ClaimFold.Holds c.2.1 c.2.2
  folds := Folds F₀ file
  signer o _ β := (key o.list (((keys o.list).map addr).idxOf β), o.msg)
  proof y := innerProof F₀ file P y.sub y.wit
  clash p y := firstClash F₀ file (challenge F₀ file P p.1 y.sub y.wit)
  fold p y := foldRun F₀ file P p.1 y.sub y.wit

/-- **The outer circuit checks the inner proof faithfully.** -/
def Fidelity : Prop := ∀ F₀ file P E b, Premises F₀ file P → (layers F₀ file P E b).Faithful

/-- **So a winner of the inner game,** classical or quantum, has an accepted inner proof, a collision of the inner hash or a
false fold. Each case includes the game's own win, and in the first the inner statement is false unless the trapdoor is wide. -/
def Below : Prop := ∀ F₀ file P E b Z, Premises F₀ file P → let L := layers F₀ file P E b
  _root_.Aggregate.Form.inner Z ≤ L.decided Z ∧ (L.cases Z).1 ≤ 1 / 2 ^ 276 + L.unsound (Z.map fun _ _ => L.below)

/-- **The bounds at the built circuit,** with the inner game split into these three cases. They explain the assumption and
do not weaken it. -/
def Joined : Prop := ∀ F₀ file P b U n (A : (scheme (fixed F₀ file) b).Adversary U), Premises F₀ file P → Hashes A n →
  let aim (u : Fin U) (pk : Fin U → Bytes) := addr (pk u)
  advantage A.machine ≤ error n + ∑ u, (Streams.lweOf source (_root_.Aggregate.Form.tester A.machine (aim u) (· = u) (Relation (fixed F₀ file))) +
    (mldsa65 real b).euf .closed (_root_.Aggregate.Form.forger A.machine (aim u) (· = u) u) +
    (layers F₀ file P (engine (fixed F₀ file)) b).decided (_root_.Aggregate.Form.player A.machine (aim u) (· = u)))
/-- **The same for quantum adversaries.** The reductions are classical runs that draw the table whole. `Readers` names quantum
programs, and `Below` applies to their players. The three cases have no reduction. -/
def JoinedQuantum : Prop := ∀ F₀ file P b U W [Fintype W] K, let F := fixed F₀ file
  ∀ [Fintype (scheme F b).proof.In] [AddCommGroup (scheme F b).proof.Out] (A : Quantum.Adversary (scheme F b) U W K) q d n
    (a e : ℝ), 0 < a → 0 < e → Premises F₀ file P → A.Meets q d n →
  let M := A.machine ((core F).keyed Flat3.cv).extract
  let aim (u : Fin U) (pk : Fin U → Bytes) := addr (pk u)
  advantage A.shadow.machine ≤ quantumError a e q d n + ∑ u, (Streams.lweOf source (_root_.Aggregate.Form.tester M (aim u) (· = u) (Relation F)) +
    (mldsa65 real b).euf .closed (_root_.Aggregate.Form.forger A.shadow.machine (aim u) (· = u) u) +
    (layers F₀ file P (engine F) b).decided (_root_.Aggregate.Form.player M (aim u) (· = u)))
open Aggregate.Lazy in
/-- **The same on demand,** for classical adversaries. The last term is no smaller than the inner game. The count of the entries
that the reductions make stands in `OnDemand`. -/
def JoinedOnDemand : Prop := ∀ F₀ file P b U n, let F := fixed F₀ file
  ∀ B : Reader (scheme F b) U, Premises F₀ file P → Hashes B.whole n →
  let aim (u : Fin U) (pk : Fin U → Bytes) := addr (pk u)
  let Q := Streams.pointwise source Addr
  advantage B.whole.machine ≤ error n + ∑ u, (Lazy.lwe _ (Lazy.mix (shown 1024) 0 (Streams.written source
      (_root_.Aggregate.Lazy.tester Q named B (aim u) (· = u) (Relation F)))) + (mldsa65 real b).euf .closed (_root_.Aggregate.Lazy.forger Q named B (aim u) (· = u) u) +
    (layers F₀ file P (engine F) b).decided (_root_.Aggregate.Lazy.player named B (aim u) (· = u)))

/-- **The collision term names a real target** on the permutation, as for the form over a module. The other two terms have
no such target. -/
def RealTarget : Prop := ∀ F₀ file P E b, Premises F₀ file P → let L := layers F₀ file P E b
  ∀ h y, Candidate.Passes y h → L.Collides (L.clash h.public y) → Built.Target (challenge F₀ file P h.table y.sub y.wit)

/-- **Each of the three cases is the bad event** that `IdealHash` prices, among the calls of registration and of the
native runs. The first case here has a false inner statement, which that of `Below` has unless the trapdoor is wide. -/
def Events : Prop := ∀ F₀ file P E b, Premises F₀ file P →
  let F := form (fixed F₀ file) E b
  let L := layers F₀ file P E b
  ∀ (p : F.Public) (y : F.Candidate), let x := (L.below y).1
    (L.accepts p x (L.below y).2 ∧ ¬ ∃ X, digest.Opens p.1 x.places x.digest X ∧ ∀ β ∈ x.places,
      Valid _ (x.signer β).1 (x.signer β).2 (F.unpack (x.signer β).1 (x.signer β).2 (X β))) ∨
    L.Collides (L.clash p y) ∨ L.Misfolds (L.fold p y) →
    Bad F₀ file (asked limbs (challenge F₀ file P p.1 y.sub y.wit))

/-- **The challenger's calls are rooted** at the salt of a submission that passes. So `Events` speaks of rooted calls. No
theorem joins the event among them to `IdealHash`. -/
def Chained : Prop := ∀ F₀ file P E b, Premises F₀ file P → ∀ (h : (form (fixed F₀ file) E b).Held) y,
  Candidate.Passes y h → Built.Rooted (Built.saltOf y.sub.salt) (challenge F₀ file P h.table y.sub y.wit)

end Aggregate.High
