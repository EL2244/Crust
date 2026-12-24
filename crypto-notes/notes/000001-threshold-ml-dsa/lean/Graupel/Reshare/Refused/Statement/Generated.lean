import Graupel.Reshare.Refused.Statement.Dealt
import Graupel.Reshare.Strong.Statement.Generated
/-! # Graupel across resharing after the ideal key generation, when a refused request to reshare counts for nothing

The game of IdealKeygen/Resharing/Game has two steps before the machines run: the adversary's choice, which shows it the
halves c0, and its change of the table and of the name of the first sharing. The sieve follows the public table through
both steps. From the change on it is the sieve of Common.Threshold.Refused, with the forecast of Forecast at the picked
name. The premises, the limits, the figures and the counts of calls are those of the claims on the game as it stands. The
loss that stays and the forms that are not covered are those that Dealt names. -/
noncomputable section
namespace Graupel.Reshare.Refused.Generated
open Classical Finset Function Common Common.Threshold
open Graupel.Tamper.Release (Test Opens)
open Graupel.IdealKeygen (Correct fill)
open AfterKeygen (Phase title view dealing isOracle)
variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) (C : Finset (Seat L)) {α : Type}

/-- The replies to moves, to the change and to the choice. -/
abbrev Replies := AfterKeygen.Reply F
/-- What the sieve keeps: the table and the encapsulation keys before the draw and before the change, and then the picked
handle and the log of the game that the adversary plays. -/
inductive Watch
  | dealt (pub : Table × (Seat L → kem.EK)) | drawn (pub : Table × (Seat L → kem.EK))
  | running (handle : Option Digest) (w : Log (scheme F))
/-- The forecast, where the first name is the hash that the picked handle gives. -/
abbrev forecast (handle : Option Digest) : Refusal (scheme F) := refusalFrom F fun t => F.hash (title handle t)
/-- The sieve runs the adversary once, and passes the choice and the change on. -/
def sieve : Quantum.Code (Given F) (Replies F) α (Given F) (Replies F) α where
  σ := Watch F
  first y := pure (y, .dealt y.1)
  host
    | .inl (.inl x), .running handle w => (fun r => (r.1, .running handle r.2)) <$>
        (((model F).sieve (α := Unit) (forecast F handle) C).host x w).via fun z => call (R := Replies F) (.inl (.inl z))
    | .inl (.inr d), .drawn pub => (·, .running d.handle ⟨(d.table pub.1, pub.2), C.toList.map .corrupt⟩) <$>
        call (R := Replies F) (.inl (.inr d))
    | .inr c, .dealt pub => (fun b => (b, b.elim (.dealt pub) fun b => .drawn (fill b pub.1, pub.2))) <$>
        call (R := Replies F) (.inr c)
    | x, s => (·, s) <$> call (R := Replies F) x
  last a _ := pure a
variable {F} in
/-- The last state, with the log without refused requests. -/
def heeded : Phase F → Phase F
  | .running κ h g l f => .running κ h { g with log := g.log.heeded (Sum.inr Reply.refused) } l f
  | s => s
/-- The chance that A forges. The play is that of AfterKeygen.forge. -/
def forge (test : Test E) (A : AfterKeygen.Adversary F) : ℝ := (Env.random Oracles.dist).Pr do
  let k ← closed (rings L kem); let y ← (dealing L).via fun z => call (Sum.inl z)
  let r ← (A (view F (issued C k) y.1.table y.2)).serve (AfterKeygen.answer F C test k y.2) (.dealt y.1)
  AfterKeygen.goal F r.1 (heeded r.2)
/-- The chance of a win by points, in the run of Strong.Generated. -/
def forgeByPoints (test : Test E) (A : Strong.Lister F (Replies F)) : ℝ :=
  (Strong.Generated.course F C test).success (Refused.heeded Strong.pointGoal) A

/-- The bound of AfterKeygen.Unforgeable. -/
def Unforgeable : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (C : Finset (Seat L)) (ε : ℝ)
  (A : AfterKeygen.Adversary F) (qH M : ℕ), Fits C → 0 ≤ ε → Correct E ε → AfterKeygen.Bounded F A qH M →
  let A' : AfterKeygen.Adversary F := (sieve F C).run A
  forge F C Opens A ≤ bound (calls qH M) ε (AfterKeygen.outer F C A') (AfterKeygen.machinery F C A') (AfterKeygen.core F C A')
/-- The bound of AfterKeygen.QuantumUnforgeable. -/
def QuantumUnforgeable : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (C : Finset (Seat L)) (ε : ℝ)
  (B : AfterKeygen.Attacker F) (q d h M : ℕ), Fits C → 0 ≤ ε → Correct E ε → B.Caps (isOracle F) 1 q d h →
  (∀ x, Law.Calls (!isOracle F ·) (B.shadow x) M) → let A' : AfterKeygen.Adversary F := (B.inside (sieve F C)).shadow
  forge F C Opens B.shadow ≤ quantumBound (d * q + calls (q + h) M) ε (AfterKeygen.outer F C A')
    (AfterKeygen.machinery F C A') (AfterKeygen.core F C A')
/-- The bound of Strong.Generated.Unforgeable, for lists of at most n signatures. -/
def ByPoints : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (C : Finset (Seat L)) (ε : ℝ)
  (A : Strong.Lister F (Replies F)) (qH M n : ℕ), Fits C → 0 ≤ ε → Correct E ε → Strong.Bounded (isOracle F) A qH M n →
  let A' : Strong.Lister F (Replies F) := (sieve F C).run A; let S := Strong.Generated.onReal F C n
  forgeByPoints F C Opens A ≤
    S.terms A' (advantage generator) (World.rom.nma65 true) (S.outer C A') (bound (calls (qH + 11 * n) M) ε)
/-- The bound of Strong.Generated.QuantumUnforgeable. -/
def QuantumByPoints : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (C : Finset (Seat L)) (ε : ℝ)
  (B : Strong.QuantumLister F (Replies F)) (q d h M n : ℕ), Fits C → 0 ≤ ε → Correct E ε →
  Strong.QuantumBounded (isOracle F) B q d h M n →
  let A' : Strong.Lister F (Replies F) := (B.inside (sieve F C)).shadow; let S := Strong.Generated.onReal F C n
  forgeByPoints F C Opens B.shadow ≤ S.terms A' (advantage generator) (World.rom.nma65 true) (S.outer C A')
    (quantumBound (d * q + calls (q + (h + 11 * n)) M) ε)
/-- The chances themselves, for each test of a release and each goal of the folder Strong. The stricter chance is the
chance behind the sieve in the game as it stands, and for plain forgery it is at least the chance in that game. The
sieve keeps each count of calls and the set of outputs. The quantum program B.inside runs B once behind the sieve, keeps
the caps on oracle calls and the set of outputs, and its shadow has the distribution and the calls of the sieve's run on
the shadow of B. -/
def Transfers : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (C : Finset (Seat L)) (test : Test E),
  (∀ A, forge F C test A = AfterKeygen.forge F C test ((sieve F C).run A) ∧ AfterKeygen.forge F C test A ≤ forge F C test A) ∧
  ∀ α : Type, (∀ A : Given F → Prog (AfterKeygen.Call F) (Replies F) α,
    (∀ win : Strong.Win E L kem α, (Strong.Generated.course F C test).success (Refused.heeded win) A =
      (Strong.Generated.course F C test).success win ((sieve F C).run A)) ∧
    ∀ x, (∀ kind n, Law.Calls kind (A x) n → Law.Calls kind ((sieve F C).run A x) n) ∧
      ∀ P, Leaves P (A x) → Leaves P ((sieve F C).run A x)) ∧
  ∀ (B : Quantum.Attacker (Given F) (AfterKeygen.Call F) (Replies F) α) j q d h, B.Caps (isOracle F) j q d h →
    (B.inside (sieve F C)).Caps (isOracle F) j q d h ∧
    (∀ x, Alike ((sieve F C).run B.shadow x) ((B.inside (sieve F C)).shadow x)) ∧
    ∀ P, (∀ x, Leaves P (B.shadow x)) → ∀ x, Leaves P ((B.inside (sieve F C)).shadow x)
/-- What is left of the loss. At the end of each play after the change, each request that was not refused names two
committees of the line. If each committee of the line has fewer corrupt members than its threshold, the key is protected on
the log without refused requests. -/
def Left : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (C : Finset (Seat L)) (test : Test E) k x κ
  (α : Type) (p : Prog (AfterKeygen.Call F) (Replies F) α), Leaves (fun y => ∀ κ' h g l f, heeded y.2 = .running κ' h g l f →
    (∀ i run old new aux, g.log.Started i run (.reshare old new aux) →
      ∃ r r', old = ⟨g.log.pub.1.pk, committee r⟩ ∧ new = committee r') ∧
    ((∀ r : L.Place, #{s ∈ C | s.1 = r ∧ s.2.val < L.n r} < L.t r) → (model F).Protects g.log true ⟨g.log.pub.1.pk, committee 0⟩))
    (p.serve (AfterKeygen.answer F C test k x) (.dealt κ))
end Graupel.Reshare.Refused.Generated
