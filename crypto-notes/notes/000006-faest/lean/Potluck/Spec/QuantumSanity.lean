import Potluck.Spec.TightStatement
import Potluck.Spec.Sanity
/-!
# The quantum statements are not vacuous

The quantum games allow and answer queries through the register, and three terms of the bounds on a single signer cannot
be dropped. The proofs are in `Potluck/Quantum/Sanity*.lean`.
-/
namespace Faest.Quantum.Sanity
open Checks (AllSets AllGroups)

/-- Unitary gates and no classical call, so that every hash query goes through the register. -/
def NoCalls {S : Sig} {m d : Nat} {α : Type} (p : QProg S m d α) : Prop :=
  p.Unitary ∧ p.AtMost (fun _ => true) (fun _ => false) 0

/-- As `Checks.GamesWinnable`, for such forgers. Without answers from the oracle they could only guess. -/
def GamesWinnable : Prop := ∀ strong,
  (AllSets fun C => ∃ A, (∀ pk, NoCalls (A.run pk)) ∧ C.QPreBounded A (2 ^ 45) 0 0 ∧
    1 - (1 / 2) ^ 4096 ≤ probQROM (C.qPreGame strong A)) ∧
  (AllGroups fun G => ∃ A, (∀ pk, NoCalls (A.run pk)) ∧ G.QuantumBounded A ⟨fun _ => 2 ^ 45, 0, 0, 0, 0, 0⟩ ∧
    1 - (1 / 2) ^ 4096 ≤ probQROM (G.quantumGame strong A)) ∧
  (AllGroups fun G => ∃ A, (∀ pk shares, NoCalls (A.run pk shares)) ∧
    Static.QuantumBounded A ⟨fun _ => 2 ^ 45, 0, 0, 0, 0, 0⟩ ∧
    ∀ E F, 1 - (1 / 2) ^ 4096 ≤ probQROM (Static.quantumGame (G := G) E F strong A))

/-- The three bounds for a forger that asks for no presignature, with advantage zero against the tree in the last. -/
noncomputable def bounds (C : Ctx) (strong : Bool) (A : C.QPreForger) (q : Nat) : List Rat :=
  [C.qPreBound strong A q 0, C.qPreBoundPRP strong A q 0, Tight.bound C strong A q 0 0 0]

/-- Without `keyTerms` the bounds are false. -/
def KeyTermsNeeded : Prop := ∀ strong, AllSets fun C => C.WtreeInjective →
  ∃ A q, C.QPreBounded A q 0 0 ∧ (∀ pk, (A.run pk).Unitary) ∧ Tight.TreeHides C strong A 0 0 0 ∧
    ∀ ε ∈ bounds C strong A q, ε - 44 * C.P.lam * keyTerms C strong A 0 + 9 / 10 < probQROM (C.qPreGame strong A)

/-- Without `stat` the bounds are false, for the sets that are not FAEST-EM: a guess wins with probability `2^-λ`, and
every other term is zero. This forger also meets the hypotheses of `Tight.Numbers`. -/
def StatNeeded : Prop := AllSets fun C => C.WtreeInjective → C.P.em = false →
  ∃ A, (∀ pk, (A.run pk).Unitary) ∧ Tight.TreeHides C false A 0 0 0 ∧ probQROM (C.qPreGame false A) = 1 / 2 ^ C.P.lam ∧
    ∀ q, C.QPreBounded A q 0 0 ∧ Tight.Generic C false A q 0 ∧ ∀ ε ∈ bounds C false A q, ε = 44 * C.P.lam * stat C q 0

/-- For all sets and both notions, only `stat` is left of the bounds for a forger that gives up at once. -/
def IdleCostsNothing : Prop := ∀ strong, AllSets fun C => C.WtreeInjective →
  let A : C.QPreForger := ⟨1, fun _ => .pure ([], [])⟩
  Tight.TreeHides C strong A 0 0 0 ∧ ∀ q, ∀ ε ∈ bounds C strong A q, ε = 44 * C.P.lam * stat C q 0

/-- Without their terms for the tree the bounds are false, for the sets that are not FAEST-EM and one presignature. -/
def TreeNeeded : Prop := AllSets fun C => C.P.em = false →
  ∃ A q, C.QPreBounded A q 0 1 ∧ (∀ pk, (A.run pk).Unitary) ∧
    44 * C.P.lam * (keyTerms C false A 1 + stat C q 1) + 9 * prpSum C A 1 + 9 / 10 < probQROM (C.qPreGame false A)

/-- For a forger that only hashes, with any register and any queries in superposition, each game generates a key, runs the forger
and verifies its output, and each budget admits the forger with its number of queries. -/
def HashingForgers : Prop := ∀ (G : Group) strong d (p : PK G.C.P → QProg G.C.O G.C.P.M d (Bits × Bits)) q,
  let plain := probQROM ((QProg.ofProg G.C.keyGen).bind fun (_, pk) => (p pk).bind fun (msg, σ) => .ofProg (G.C.verifyBits' pk msg σ))
  let counted := ∀ pk t, (p pk).AtMost (fun x : Query => x.tag = t) (·.tag = t) q
  let inside {S : Sig} (ro : Query → Prog S G.C.Ans) pk := (p pk).lift (S := G.C.O) ro
  let listed {S : Sig} (ro : Query → Prog S G.C.Ans) pk := (inside ro pk).bind fun (msg, σ) => .pure (msg, [σ])
  (let A : G.C.QPreForger := ⟨d, inside fun x => Prog.ask (S := G.C.PreSig) (.ro x)⟩
   probQROM (G.C.qPreGame strong A) = plain ∧ (counted → G.C.QPreBounded A q 0 0)) ∧
  (let A : G.QuantumForger := ⟨d, listed fun x => Prog.ask (S := G.Api) (.ro x)⟩
   probQROM (G.quantumGame strong A) = plain ∧ (counted → G.QuantumBounded A ⟨fun _ => q, 0, 0, 0, 0, 0⟩)) ∧
  (let A : Static.QuantumForger G := ⟨d, fun pk _ => listed (fun x => Prog.ask (S := Static.Api G) (.ro x)) pk⟩
   (∀ E F, probQROM (Static.quantumGame E F strong A) = plain) ∧ (counted → Static.QuantumBounded A ⟨fun _ => q, 0, 0, 0, 0, 0⟩))

end Faest.Quantum.Sanity
