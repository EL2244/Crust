import Graupel.Resets.Statement.Claim
/-! # Graupel under copies: the reductions as single layers

Each of the five reductions to a lattice problem or to key-only forgery is one composed layer, which runs the adversary
once. The flag rel chooses the count: false for the opening, and true for the last message and the release. -/
noncomputable section
namespace Graupel.Resets.Solver
open Classical Finset Common Graupel.Falls Graupel.Proof Graupel.Adaptive
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (rel : Bool)

/-- The chain down to the game with one ideal signer, then with a uniform table, then on fresh blocks. -/
def central := ((front F T N C).comp (Wide.imitate F T N C)).comp (Sums.toSign E T)
def tableless := (central F T N C).comp (Signer.toCore caps engine)
def freshBlocks := (tableless F T N C).comp (Signer.toInner caps)
/-- The solvers of ring-LWE under the opening key, of circular security, of the generator and for lock secret m. -/
def opening := (central F T N C).comp (Signer.toOpening rel)
def circular := (central F T N C).comp (Signer.toCircular rel)
def generator := (tableless F T N C).comp (Signer.toBlocks caps engine rel)
def lock (m : Fin 5) := ((freshBlocks F T N C).comp (Signer.toLock caps engine rel)).comp (Centre.reduction (Sign.setup caps engine) m)
/-- The key-only forger. -/
def forger := ((freshBlocks F T N C).comp (Signer.late caps engine)).comp (Signer.toForger rel)
/-- The layers give the advantages that the bound names. -/
def Named : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C rel (A : Adversary E),
  Signer.machinery rel (Resets.central F T N C A) = advantage openingLwe ((opening F T N C rel).run A ()) +
    advantage Graupel.circular ((circular F T N C rel).run A ()) + advantage Graupel.generator ((generator F T N C rel).run A ()) +
    ∑ m, advantage lockLwe ((lock F T N C rel m).run A ()) ∧
  Signer.advForgery rel (Resets.central F T N C A) = World.rom.nma65 true ((forger F T N C rel).run A)
end Graupel.Resets.Solver
