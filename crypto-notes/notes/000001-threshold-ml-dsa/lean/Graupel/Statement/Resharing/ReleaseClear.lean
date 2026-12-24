import Graupel.Statement.Release.Clear
import Graupel.Statement.Resharing.FromCca
import Graupel.Statement.Resharing.Costs
import Graupel.Statement.Resharing.ReleaseCosts
/-! # Graupel across resharing at a true release: the count in the clear, and one capsule

The first part is Release.Clear across resharing: v and b are read in the clear, on all streams that give the block, and
the bounds hold at 2 ε. The test in the clear is no efficient program, no reduction runs it, and no claim gives this count
at one ε. The second part is FromCca at both counts, with its premises, its price and its limits.

Take the rates of FromCca and ε = 2 ^ (-130.91). On ciphertexts the floor is near 2 ^ (-130.88), and the term for failed
decapsulation moves it to 2 ^ (-130.79) at 256 members and to 2 ^ (-129.84) at 32 committees of 128. In the clear the three
figures are 2 ^ (-129.90), 2 ^ (-129.85) and 2 ^ (-129.28). All six are computed. -/
noncomputable section
namespace Graupel.Reshare.Release
open Classical Finset Function Common Common.Threshold
open Graupel.Release (Clear padInputs)
variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) (C : Finset (Seat L)) (A : Adversary F)

/-! ## In the clear -/
/-- The entries of Release, with the test in the clear. -/
def clearEntries (κ : Keys) (core : Seat L → Core E L) : (x : Move (scheme F)) → x.Reply → List (Entry L)
  | .step i run (.inr (.inl (.values v'))), some (.inl (.responseShares _), _) => (core i).held.elim [] fun s =>
    match s.run run with
    | .told _ _ view live => (List.finRange 56).filterMap fun a => (live a).bind fun k => (v' a).bind fun l =>
        if Clear κ a k l then some (i, run, padInputs F.base s.secrets (F.base.hash (.values view v')) a k l) else none
    | _ => []
  | _, _ => []
/-- The chance of a forgery in the game whose record takes its entries from e, which may read the dealer's keys. -/
def forgeWith (e : Keys → (Seat L → Core E L) → (x : Move (scheme F)) → x.Reply → List (Entry L)) : ℝ := (Env.random Oracles.dist).Pr do
  let k ← (rings L kem).via (·.elim); let κ ← keyGen.via fun z => call (Sum.inl z)
  let a ← sample (unif (Fin (L.t 0 - 1) → RQ))
  let state (s : Seat L) := (cores F k.1 κ.table (fun i => ringElement κ.ok + ∑ k, point i ^ (k.val + 1) • a k) s, k.2 s, k.1)
  let r ← (A ((κ.table, k.1), fun i => if i ∈ C then some (state i) else none)).serve
    (fun x g => (fun r => (r.1, r.2, e κ (fun s => (g.1.state s).1) x r.1 ++ g.2)) <$> (model F).answer x g.1)
    ((⟨⟨(κ.table, k.1), C.toList.map .corrupt⟩, state, ()⟩ : Config (scheme F)), [])
  (model F).forged 4 (Unsigned F r.2.2) r.1 r.2.1
/-- With the entries of Release this is that game. With the test in the clear, the chance moves by ε at most. -/
def InClear : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) C (A : Adversary F),
  forge F C A = forgeWith F C A (fun _ => entries F) ∧
  ∀ ε, Fits C → 0 ≤ ε → E.Correct ε → |forgeWith F C A (clearEntries F) - forge F C A| ≤ ε
/-- The two bounds at this count. -/
def ClearBounds : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (C : Finset (Seat L)) (ε : ℝ) (M : ℕ),
  Fits C → 0 ≤ ε → E.Correct ε →
  (∀ (A : Adversary F) qH, (∀ x, Law.Calls Move.isOracle (A x) qH ∧ Law.Calls (!Move.isOracle ·) (A x) M) →
    forgeWith F C A (clearEntries F) ≤ bound (calls qH M) (2 * ε) (outer F C A) (machinery F C A) (2 ^ (1.21 : ℝ) * core F C A)) ∧
  ∀ (B : Quantum.Attacker (Given F) (Move (scheme F)) Move.Reply (Forgery (types L kem.EK))) q d h, B.Caps Move.isOracle 1 q d h →
    (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M) → let A : Adversary F := B.shadow
    forgeWith F C A (clearEntries F) ≤
      quantumBound (d * q + calls (q + h) M) (2 * ε) (outer F C A) (machinery F C A) (2 ^ (1.21 : ℝ) * core F C A)

/-! ## One capsule -/
/-- The reduction to ML-KEM with many capsules, which outer names. -/
def kemCaller := (toKem F C).run (caller F C A)
/-- It asks for at most cap s capsules for the machine s. -/
def Keeps (cap : Seat L → ℕ) : Prop := ∀ x s, Law.Calls (KemCall.toward s) (kemCaller F C A x) (cap s)
/-- The terms of outer, with the sum over single capsules in the place of the term on ML-KEM. -/
def outerCca (ρ : Rates kem) (cap : Seat L → ℕ) : ℝ := collision F ((toCollision F C).run A ()) +
  rungs (kemCaller F C A) cap (2 ^ 40) (2 ^ 40) ρ.δ ρ.δ' ρ.γ +
  ∑ level ∈ {1, 2, 4, 5, 6}, advantage (prfs F) ((toPrf F C level).run (caller F C A) ())
/-- The cap most C is always kept, and for each cap that is kept the sum may stand for outer in each bound at this count. -/
def FromCca : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) C (A : Adversary F),
  Keeps F C A (most C) ∧ ∀ ρ cap, Keeps F C A cap → outer F C A ≤ outerCca F C A ρ cap ∧ ∀ n ε m c,
    bound n ε (outer F C A) m c ≤ bound n ε (outerCca F C A ρ cap) m c ∧
    quantumBound n ε (outer F C A) m c ≤ quantumBound n ε (outerCca F C A ρ cap) m c
/-- The reduction to IND-CCA with one capsule: the machine s and capsule number j for it. -/
def cca (s : Seat L) (j : ℕ) := (noting F C (verdict F (Apart F))).comp ((toKem F C).comp (toCca s j))
/-- The counts of Counts, CcaRows and KeyRows at this count. The cap for each machine in Counts stands in FromCca. -/
def Rows : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) C,
  (∀ A : Adversary F, (∀ x, Law.Calls (· matches .enc _) (kemCaller F C A x) (2 ^ 40) ∧ Law.Calls (· matches .dec ..) (kemCaller F C A x) (2 ^ 40)) ∧
    (∀ level, Reshare.Solver.Names Prod.fst ((Solver.prf F C level).run A ()) ∅ (Reshare.Solver.keysAt L level)) ∧
    ∀ s j, (cca F C s j).run A = (toCca s j).run (kemCaller F C A) ∧ ∀ x, Asks ((cca F C s j).run A x) (2 ^ 40)) ∧
  ∀ (B : Quantum.Attacker (Given F) (Move (scheme F)) Move.Reply (Forgery (types L kem.EK))) (q d h M : ℕ) s j,
    B.Caps Move.isOracle 1 q d h → (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M) →
    ∀ a, Proof.Solver.Lifts (cca F C s j) (fun _ => false) B a 1 q d (2 ^ 23 * (M + 2) + 1 * h) (2 ^ 40)
end Graupel.Reshare.Release
