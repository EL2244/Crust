import Graupel.Statement.Solvers
/-! # Graupel: the quantum solvers have the advantages that the bound names

Solvers says that a quantum program stands for each reduction in every game whose own oracle is a random oracle, and
whose other calls are classical. This file shows that six of the seven problems of the bound are such games. The
search for a collision of the hash calls no game and is left out. Key-only forgery is defined in Common as a chance in
the random oracle model, so it is written here once more as a game. -/
noncomputable section
namespace Graupel.Solver
open Classical Common Common.Threshold
open Graupel.Proof.Solver (Host Lifts beside capped served unrolled oracles)

/-- Key-only forgery of ML-DSA-65. The game draws ρ, A and a stock key, shows ρ, A and all of t, answers the hash as a
random oracle, and runs the stock verifier on the output. -/
def keyOnly : Game ((Rho × Mat) × Vec 6 Fq) (fun _ : Bytes => Out) (Bytes × Sig) :=
  .on (fun _ : Bytes => unif Out)
    (do let a ← sample (unif (Rho × Mat)); let s ← sample Stock.key; pure ((a, image a.2 s), PK.of a (image a.2 s)))
    (fun x pk => (·, pk) <$> call x) fun f pk => (fun ok : Prop => decide ok) <$> accepts call 55 pk f.1 f.2
/-- If a quantum program stands for a layer whose calls to the game are classical, it wins the game, beside the layer's
private oracles, with the chance of the layer's run, and so does its form in the usual model. This holds for each game
whose own oracles have countably many answers. -/
def Hosted {I' Q' α' : Type} {R' : Q' → Type} (Γ : Game I' R' α') : Prop := ∀ (I Q α : Type) (R : Q → Type)
  (L : Layer I R α I' R' α') (B : Quantum.Attacker I Q R α) a k q d n m, Lifts L (fun _ => false) B a k q d n m →
  let P := capped (served L B) (fun _ => false) a n m
  (beside Γ L.ν).chance P.shadow = Γ.chance (L.run B.shadow) ∧ ∀ (G : Type) [Fintype G] [AddCommGroup G] enc,
    (∀ x, oracles (fun _ => false) x → Function.Injective (enc x)) →
    (beside Γ L.ν).chance (unrolled (G := G) P (oracles fun _ => false) enc k).shadow = Γ.chance (L.run B.shadow)
/-- The game has the chance that the bounds name, for every forger, and it lets a quantum forger call the hash in
superposition. The solvers of the other five problems make classical calls to their games. -/
def Games : Prop := (∀ P : (Rho × Mat) × Vec 6 Fq → Prog Bytes (fun _ => Out) (Bytes × Sig),
    World.rom.nma65 true P = keyOnly.chance P) ∧ Host (fun _ => true) keyOnly ∧
  ∀ (E : Evaluator) (F : Primitives E) (b : Bool), Hosted (prf F b) ∧ Hosted (openingLwe b) ∧ Hosted (Graupel.circular b) ∧
    Hosted (Graupel.generator b) ∧ Hosted (lockLwe b)
/-- If a quantum program stands for a layer that forges, it wins the game, beside the layer's private oracles, with the
chance of the layer's run. This covers the forgers of all claims of unforgeability. -/
def AnyForger : Prop := ∀ (I Q α : Type) (R : Q → Type)
  (L : Layer I R α ((Rho × Mat) × Vec 6 Fq) (fun _ : Bytes => Out) (Bytes × Sig)) (B : Quantum.Attacker I Q R α) a k q d n m,
  Lifts L (fun _ => true) B a k q d n m → (beside keyOnly L.ν).chance (capped (served L B) (fun _ => true) a n m).shadow =
    World.rom.nma65 true (L.run B.shadow)
/-- The quantum forger that Lifted counts wins the game, beside the private oracles of the reduction, with the chance
advForgery. -/
def ForgerWins : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C (B : QuantumAdversary F T N) (q d h M : ℕ),
  B.Caps Move.isOracle 1 q d h → (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M) → ∀ a,
  (beside keyOnly (forger F T N C).ν).chance
    (capped (served (forger F T N C) B) (fun _ => true) a (2 ^ 23 * (M + 2) + 2 * h) 0).shadow = advForgery F T N C B.shadow
def Challengers : Prop := Games ∧ AnyForger ∧ ForgerWins
end Graupel.Solver
