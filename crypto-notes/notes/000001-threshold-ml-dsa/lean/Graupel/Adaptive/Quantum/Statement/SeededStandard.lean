import Graupel.Adaptive.Quantum.Statement.StrongMore
/-! # A dealer on seeds under adaptive corruption: the ending at MLWE, SelfTargetMSIS and LWE

The bounds of Seeded and StrongMore for a dealer on seeds hold with the two terms replaced as in FromStandard of Solvers,
with the figures, void ranges and limits of these three files. The root form of the step on seeds falls on the replaced
terms too, so it may cost each advantage a factor 2. By hashes the bounds are also void from 2 ^ 188.5 classical calls. The
figures need about 70 seeds or more at the proved rate, and the claims are trivial with no seed and from 2 ^ 127 seeds (all
computed). The layers run the shadow, which is no feasible program. SeededLifted of Seeded and of StrongMore names the quantum
programs for the kept terms, and in the plain form it ties four kinds of terms to them as one sum alone. No witness reads
these bounds. -/
noncomputable section
namespace Graupel.Adaptive.Seeds
open Classical Finset Common Common.Threshold Graupel.Falls Graupel.Proof KeySeed
open Common (Layer)
open Graupel.Adaptive.Strong (Seeding fromKeys plainGoal pointGoal hashGoal sorted alone msis msisBoth)
/-- Below the layer U that keeps the two oracles, named quantum programs solve MLWE, SelfTargetMSIS and LWE around B from the
forger f and the reduction g to the generator. Their terms are those on the adversary for direct draws, and their oracles
have a code. -/
def Ends {I Q α : Type} {R : Q → Type} (B : Quantum.Attacker I (Q ⊕ Expand) (Two R Expand.Ans) α) (q d n : ℕ)
    (f : Layer I R α Standard.Instance Standard.Hash (Bytes × Sig)) (g : Layer I R α Unit (fun _ : Unit => Streams × PlainBlock) Bool) : Prop :=
  let U := privately I α R
  Standard.Solved (U.comp f) (U.comp g) B q d n ∧ Further f g (U.comp f) (U.comp g) B.shadow
variable (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ)
set_option exponentiation.threshold 500 in
/-- The plain bound of UnforgeableWith, with x for the generator's term and y for the forger's chance. -/
def plain {E : Evaluator} (F : Primitives E) (T N : ℕ) (A : Adversary F T N) (rel : Bool) (ε : ℝ) (q d h M : ℕ) : ℝ :=
  Steady.bound (d * q + calls (q + h) M) ε (advCollision F T N A)
    (advantage openingLwe ((Steady.Solver.opening F T N rel).run A ()) + advantage circular ((Steady.Solver.circular F T N rel).run A ()) +
      x ((Steady.Solver.generator F T N rel).run A ()) + ∑ m, advantage lockLwe ((Steady.Solver.lock F T N rel m).run A ()))
    ((if rel then 2 ^ (1.21 : ℝ) else 1) * y ((Steady.Solver.forger F T N rel).run A))
/-- All bounds on at most k seeds with these terms: at the opening and at the last message, and at a release on ciphertexts or
in the clear, plain, by points and by hashes. -/
def BoundsWith (k : ℕ) : Prop :=
  (∀ (E : Evaluator) (F : Primitives E) T N, let up (z : Oracle) := call (R := Query.Ans) (.inl z)
    ∃ rest, (scheme F T N).setup = keyGen.via up >>= rest ∧
      ∀ (B : Quantum.Attacker _ (Move (scheme F T N) ⊕ Expand) (Two Move.Reply Expand.Ans) _) ε q d h M,
      1 ≤ T → T ≤ N → N ≤ 128 → 0 ≤ ε → E.Correct ε → B.Caps (Sum.elim Move.isOracle fun _ => true) 1 q d h →
      (∀ i, Law.Calls (Sum.elim (!Move.isOracle ·) fun _ => false) (B.shadow i) M) →
      let chance (m : Moment) := (ofModel (model F T N) Query.law up rest ∅ ((model F T N).forged 4 (Unsigned F T N m))).seeded k B.shadow
      chance .opened ≤ raised q d h k (plain x y F T N (unseeded B.shadow) false ε q d h M) ∧
      chance .answered ≤ raised q d h k (plain x y F T N (unseeded B.shadow) true ε q d h M)) ∧
  ∀ clear : Bool, let e (ε : ℝ) := if clear then 2 * ε else ε
    (Seeding (Forgery types) fun _ F T N B ε q d h M => (fromKeys F T N clear (plainGoal F T N)).seeded k B.shadow ≤
      raised q d h k (plain x y F T N (unseeded B.shadow) true (e ε) q d h M)) ∧
    (Seeding Many fun _ F T N B ε q d h M => ∀ n, (∀ i, Leaves (·.2.2.length ≤ n) (B.shadow i)) → let A := unseeded B.shadow
      (fromKeys F T N clear (pointGoal F T N)).seeded k B.shadow ≤ raised q d h k (World.rom.msis65 ((msis F T N n).run A) +
        Strong.Solver.replaced F T N (sorted F T N n) x y A (d * q + calls (q + (h + 11 * n)) M) (e ε))) ∧
    Seeding (Forgery types × Sig) fun _ F T N B ε q d h M => let A := unseeded B.shadow; let c := calls (q + (h + 7)) M; let D := d * q + c
      (fromKeys F T N clear (hashGoal F T N)).seeded k B.shadow ≤ raised q d h k (World.rom.msis65 ((msisBoth F T N).run A) +
        D * c / 2 ^ 379 + Strong.Solver.replaced F T N (alone F T N) x y A D (e ε))
/-- The generator's term stays or gives way to LWE, and key-only forgery stays or gives way to MLWE and SelfTargetMSIS. -/
def FromStandard : Prop := ∀ x ∈ generatorTerms, ∀ y ∈ keyTerms, ∀ k, BoundsWith x y k
/-- The further solvers for the three forms. -/
def Solved : Prop :=
  (Seeding (Forgery types) fun _ F T N B _ q d h M => ∀ rel,
    Ends B q d (Steady.Solver.own M + 2 * h) (Steady.Solver.forger F T N rel) (Steady.Solver.generator F T N rel)) ∧
  (Seeding Many fun _ F T N B _ q d h M => ∀ n, Ends B q d (Steady.Solver.own M + 22 * n + 2 * h)
    (Strong.Solver.forger F T N (sorted F T N n)) (Strong.Solver.generator F T N (sorted F T N n))) ∧
  Seeding (Forgery types × Sig) fun _ F T N B _ q d h M => Ends B q d (Steady.Solver.own M + 14 + 2 * h)
    (Strong.Solver.forger F T N (alone F T N)) (Strong.Solver.generator F T N (alone F T N))
end Graupel.Adaptive.Seeds
