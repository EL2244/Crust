import Graupel.Reshare.Refused.Statement.Forecast
import Graupel.Statement.Resharing.LastMessage
import Graupel.Statement.Resharing.ReleaseClear
import Graupel.Reshare.Strong.Statement.Dealt
/-! # Graupel across resharing: the bounds when a refused request to reshare counts for nothing

In the game of Statement/Resharing/Game a request to reshare counts as consent also if the machine refuses it, so one
refused request beside t - 1 corrupt members makes the key count as lost. Here the goal is read on the log without the
refused requests. The key is then lost only if machines that took up one request reach the old threshold together with the
corrupt ones, toward a committee of the line with at least its threshold of corrupt machines. A committee is on the key's
line only if the requests toward it that were taken up reach the threshold in the same way. Beside t - 1 corrupt members,
one honest member that sends its first round toward such a committee is enough, whoever the other signers are and also if
nothing is dealt. This loss stays, and it is the premise of Theorem 3(a) in proofs/graupel-keygen.md. Left in Forecast
states that no other loss is left, and Witness/Spec has the loss that stays as a control.

Each bound is the bound of the game as it stands, with its premises, its limits and the same counts of calls, at the
adversary behind the sieve of Common.Threshold.Refused. The sieve keeps the log, counts the caps and runs the forecast of
Forecast for each request, and its time is not counted. A refused request still uses its run number and counts toward the
cap of 2 ^ 32 requests. The figures of the bounds do not change.

Not covered: the forms with ideal links (AfterKeygen.Ideal, Shown and IdealAnswered, and the run linked of
Strong.Generated), the games with disputes, and the game on the crates' calls. They read the whole log, so one refused
request still makes the key count as lost there. The adaptive game of Graupel/Moves is not covered either. The witness and
the control are for the two moments from a dealt key. -/
noncomputable section
namespace Graupel.Reshare.Refused
open Classical Finset Function Common Common.Threshold
variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) (C : Finset (Seat L)) {α : Type}

/-- The sieve for this game. -/
abbrev sieve := (model F).sieve (α := α) (refusal F) C
/-- The chance that A forges, when refused requests to reshare count for nothing. -/
def forge (moment : Moment) (A : Adversary F) : ℝ :=
  (model F).adv (.random Oracles.dist) C ((goal F moment).heeded (Sum.inr Reply.refused)) A
/-- The same at a true release. The play and the record are those of Release.forge. -/
def forgeAtRelease (A : Adversary F) : ℝ := (Env.random Oracles.dist).Pr do
  let (pub, state, shared) ← (scheme F).setup
  let r ← (A (pub, fun i => if i ∈ C then some (state i) else none)).serve
    (fun x g => (fun r => (r.1, r.2, Release.entries F (fun s => (g.1.state s).1) x r.1 ++ g.2)) <$> (model F).answer x g.1)
    ((⟨⟨pub, C.toList.map .corrupt⟩, state, shared⟩ : Config (scheme F)), [])
  ((model F).forged 4 (Release.Unsigned F r.2.2)).heeded (Sum.inr Reply.refused) r.1 r.2.1
/-- The same with the value and the bit read in the clear. The play and the record are those of Release.forgeWith. -/
def forgeInClear (A : Adversary F) : ℝ := (Env.random Oracles.dist).Pr do
  let k ← (rings L kem).via (·.elim); let κ ← keyGen.via fun z => call (Sum.inl z)
  let a ← sample (unif (Fin (L.t 0 - 1) → RQ))
  let state (s : Seat L) := (cores F k.1 κ.table (fun i => ringElement κ.ok + ∑ k, point i ^ (k.val + 1) • a k) s, k.2 s, k.1)
  let r ← (A ((κ.table, k.1), fun i => if i ∈ C then some (state i) else none)).serve
    (fun x g => (fun r => (r.1, r.2, Release.clearEntries F κ (fun s => (g.1.state s).1) x r.1 ++ g.2)) <$> (model F).answer x g.1)
    ((⟨⟨(κ.table, k.1), C.toList.map .corrupt⟩, state, ()⟩ : Config (scheme F)), [])
  ((model F).forged 4 (Release.Unsigned F r.2.2)).heeded (Sum.inr Reply.refused) r.1 r.2.1
/-- A goal of the folder Strong, read on the log without refused requests. -/
def heeded (win : Strong.Win E L kem α) : Strong.Win E L kem α := fun F l a w => win F l a (w.heeded (Sum.inr Reply.refused))
/-- The chance of a win by points, in the run of Strong.Dealt with the rule e for its record. -/
def forgeByPoints (e : Strong.Dealt.Rule F) (A : Strong.Lister F (Moves F)) : ℝ :=
  (Strong.Dealt.course F C e).success (heeded Strong.pointGoal) A
/-- A makes at most qH oracle calls and sends at most M messages. -/
def Bounded (A : Adversary F) (qH M : ℕ) : Prop :=
  ∀ x, Law.Calls Move.isOracle (A x) qH ∧ Law.Calls (!Move.isOracle ·) (A x) M
/-- A quantum program in the game's interface. -/
abbrev Attacker := Quantum.Attacker (Given F) (Move (scheme F)) Move.Reply (Forgery (types L kem.EK))
/-- B makes q calls in superposition in d layers and h classical calls, and sends at most M messages. -/
def Capped (B : Attacker F) (q d h M : ℕ) : Prop :=
  B.Caps Move.isOracle 1 q d h ∧ ∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M

/-- The bound of Reshare.Unforgeable, counted at the first online round. -/
def Unforgeable : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (C : Finset (Seat L))
  (ε : ℝ) (A : Adversary F) (qH M : ℕ), Fits C → 0 ≤ ε → E.Correct ε → Bounded F A qH M →
  let A' : Adversary F := (sieve F C).run A
  forge F C .opened A ≤ bound (calls qH M) ε (outer F C .opened A') (machinery F C A') (core F C A')
/-- The bound of Reshare.QuantumUnforgeable. -/
def QuantumUnforgeable : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (C : Finset (Seat L))
  (ε : ℝ) (B : Attacker F) (q d h M : ℕ), Fits C → 0 ≤ ε → E.Correct ε → Capped F B q d h M →
  let A' : Adversary F := (B.inside (sieve F C)).shadow
  forge F C .opened B.shadow ≤
    quantumBound (d * q + calls (q + h) M) ε (outer F C .opened A') (machinery F C A') (core F C A')
/-- The bound of Reshare.UnforgeableAtLastMessage. -/
def UnforgeableAtLastMessage : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (C : Finset (Seat L))
  (ε : ℝ) (A : Adversary F) (qH M : ℕ), Fits C → 0 ≤ ε → E.Correct ε → Bounded F A qH M →
  let A' : Adversary F := (sieve F C).run A
  forge F C .answered A ≤ bound (calls qH M) ε (outer F C .answered A') (LastMessage.machinery F C A')
    (2 ^ (1.21 : ℝ) * LastMessage.core F C A')
/-- The bound of Reshare.QuantumUnforgeableAtLastMessage. -/
def QuantumUnforgeableAtLastMessage : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT)
  (C : Finset (Seat L)) (ε : ℝ) (B : Attacker F) (q d h M : ℕ), Fits C → 0 ≤ ε → E.Correct ε → Capped F B q d h M →
  let A' : Adversary F := (B.inside (sieve F C)).shadow
  forge F C .answered B.shadow ≤ quantumBound (d * q + calls (q + h) M) ε (outer F C .answered A')
    (LastMessage.machinery F C A') (2 ^ (1.21 : ℝ) * LastMessage.core F C A')
/-- The bound of Reshare.Release.Unforgeable. -/
def UnforgeableAtRelease : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (C : Finset (Seat L))
  (ε : ℝ) (A : Adversary F) (qH M : ℕ), Fits C → 0 ≤ ε → E.Correct ε → Bounded F A qH M →
  let A' : Adversary F := (sieve F C).run A
  forgeAtRelease F C A ≤ bound (calls qH M) ε (Release.outer F C A') (Release.machinery F C A')
    (2 ^ (1.21 : ℝ) * Release.core F C A')
/-- The bound of Reshare.Release.QuantumUnforgeable. -/
def QuantumUnforgeableAtRelease : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT)
  (C : Finset (Seat L)) (ε : ℝ) (B : Attacker F) (q d h M : ℕ), Fits C → 0 ≤ ε → E.Correct ε → Capped F B q d h M →
  let A' : Adversary F := (B.inside (sieve F C)).shadow
  forgeAtRelease F C B.shadow ≤ quantumBound (d * q + calls (q + h) M) ε (Release.outer F C A') (Release.machinery F C A')
    (2 ^ (1.21 : ℝ) * Release.core F C A')
/-- The bound of Strong.Dealt.Unforgeable, for lists of at most n signatures. -/
def ByPoints : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (C : Finset (Seat L)) (ε : ℝ)
  (A : Strong.Lister F (Moves F)) (qH M n : ℕ), Fits C → 0 ≤ ε → E.Correct ε → Strong.Bounded Move.isOracle A qH M n →
  let A' : Strong.Lister F (Moves F) := (sieve F C).run A; let S := Strong.Dealt.solvers F C n
  forgeByPoints F C (Strong.Dealt.onCiphertexts F) A ≤
    S.terms A' (advantage generator) (World.rom.nma65 true) (S.outer C A') (bound (calls (qH + 11 * n) M) ε)
/-- The bound of Strong.Dealt.QuantumUnforgeable. -/
def QuantumByPoints : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (C : Finset (Seat L)) (ε : ℝ)
  (B : Strong.QuantumLister F (Moves F)) (q d h M n : ℕ), Fits C → 0 ≤ ε → E.Correct ε →
  Strong.QuantumBounded Move.isOracle B q d h M n →
  let A' : Strong.Lister F (Moves F) := (B.inside (sieve F C)).shadow; let S := Strong.Dealt.solvers F C n
  forgeByPoints F C (Strong.Dealt.onCiphertexts F) B.shadow ≤ S.terms A' (advantage generator) (World.rom.nma65 true) (S.outer C A')
    (quantumBound (d * q + calls (q + (h + 11 * n)) M) ε)
/-- The chances themselves. At both moments, at a true release on ciphertexts and in the clear, and by points under each of
the three rules, the stricter chance of each adversary is the chance of the adversary behind the sieve in the game as it
stands, which keeps its counts. So each further bound on these chances (from standard problems, from IND-CCA of one
capsule, in the clear) carries over in the same way. For a quantum adversary this rests on Common.Threshold.Refused.Counts.
At both moments and at a release on ciphertexts, the stricter chance is at least the chance in the game as it stands. This
is not stated for the other counts. -/
def Transfers : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (C : Finset (Seat L)),
  (∀ A : Adversary F, (∀ moment, forge F C moment A = Reshare.forge F moment C ((sieve F C).run A) ∧
      Reshare.forge F moment C A ≤ forge F C moment A) ∧
    (forgeAtRelease F C A = Release.forge F C ((sieve F C).run A) ∧ Release.forge F C A ≤ forgeAtRelease F C A) ∧
    forgeInClear F C A = Release.forgeWith F C ((sieve F C).run A) (Release.clearEntries F) ∧
    ∀ qH M, Bounded F A qH M → Bounded F ((sieve F C).run A) qH M) ∧
  ∀ A : Strong.Lister F (Moves F),
    (∀ e ∈ [Strong.Dealt.onCiphertexts F, Strong.Dealt.inClear F, Strong.Dealt.answered F],
      forgeByPoints F C e A = Strong.Dealt.forge F C e ((sieve F C).run A)) ∧
    ∀ qH M n, Strong.Bounded Move.isOracle A qH M n → Strong.Bounded Move.isOracle ((sieve F C).run A) qH M n
end Graupel.Reshare.Refused
