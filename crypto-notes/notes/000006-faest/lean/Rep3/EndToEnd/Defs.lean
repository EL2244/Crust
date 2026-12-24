import Rep3.Spec.Composition
import Potluck.Threshold.Exec
import Faest.Proof.ProbSim
/-! The hybrid worlds of `thm:e2e`, and the steps of the proof as propositions. -/
namespace Faest.Rep3.E2E
open Prog hiding pure bind
open List (range)

theorem withHash_eq {m α} (H : Query → BitVec m) (p : Prog (RO m) α) : withHash H p = Thr.val H p := by
  induction p <;> simp [withHash, Thr.val, *]

@[simp] theorem update_same {α} (f : Job → α) (j a) : update f j a j = a := ite_eq_left rfl
theorem update_other {α} (f : Job → α) {j j'} (a) (h : j' ≠ j) : update f j a j' = f j' := ite_eq_right h

/-- The calls of `forger` in the game with the ideal box. It computes the hash for itself. -/
def Scenario.budget (D : Scenario) (qr qs : Nat) : Static.Budget := ⟨fun _ => 0, if D.dealt then qs else 0, D.qp, D.qp, qr, qr⟩

abbrev Boxed (C : Ctx) := Job → Instance C × Option Output
abbrev KeyFn (C : Ctx) := Static.KeyName (trio C) → (trio C).Seed

namespace Scenario
variable (D : Scenario) (M : Simulation D.C)

def runProgram (job : Job) (pk : PK D.C.P) (input : Party → Bits) : Prog Sig.empty Output :=
  (bits _).bind fun coins => .pure ((D.program job pk).run (fun i => ofBits _ (input i)) coins)

/-- The same, with the output of key generation fixed. -/
def runWith (kg : Output) (job : Job) (pk : PK D.C.P) (input : Party → Bits) : Prog Sig.empty Output :=
  if job = .keyGen then .pure kg else D.runProgram job pk input

/-- Every instance is the box, which calls `run`, with its simulator. -/
def idealBoxes (run : Job → PK D.C.P → (Party → Bits) → Prog Sig.empty Output) : Handler (Boxes D.C) Sig.empty (Boxed D.C) := fun m s =>
  (D.record M bits m (s m.job).1).bind fun I =>
  (match (s m.job).2, (D.simulatorOf M m.job I).bind (·.supply (I.history.map Action.hide)) with
    | none, some x =>
      (run m.job (I.pk (D.setting I).hidden) fun i => if D.corrupt = some i then x else ((joined I.history i).getD ([], [])).2).bind
        fun o => .pure (some o)
    | out, _ => .pure out : Prog Sig.empty (Option Output)).bind fun out =>
  .pure ((D.simulatorOf M m.job I).elim (D.setUpView I) fun sim =>
    released (sim.view (I.history.map Action.hide) (out.map (·.leak D.corrupt))) fun i => out.map (·.to i), update s m.job (I, out))

/-- All honest parties have joined an instance to which `Realised` does not apply. -/
def Clash (s : Boxed D.C) : Prop := ∃ job, (s job).1.stream.isSome = true ∧
  (¬ job.Proper ∨ ∃ i, D.corrupt ≠ some i ∧ (s job).1.pk i ≠ (s job).1.pk (D.setting (s job).1).hidden)

noncomputable def idealWins (strong : Bool) (A : Adversary D.C) : Rat :=
  ((D.experiment strong A).simulate (D.idealBoxes M D.runProgram) fun _ => ({}, none)).expect fun r => ind (r.1 = true ∨ D.Clash r.2)

def CtrStep : Prop := (∀ job pk, job.Proper → (D.protocol job pk).Reads (M.length job)) → ∀ strong A,
  D.advantage strong A = ((D.distinguisher M strong A).lift (S := Streams) (ctrStreams D.counter)).prob

def HybridStep : Prop := ∀ ε, 0 ≤ ε → D.Realised M ε → ∀ strong A,
  ((D.distinguisher M strong A).lift (S := Streams) bits).prob ≤ D.idealWins M strong A + ((D.qp + 1 : Nat) : Rat) * ε

/-- Follows from `FixedStep`. -/
def StaticStep : Prop := ∀ strong A, D.idealWins M strong A ≤ probWith D.H (Static.game D.setup D.prf strong (D.forger M A))

/-! ## With all keys fixed -/
variable (κ : KeyFn D.C) (o : Owner D.C)

def fixKeys : (q : Need D.C) → Prog (Boxes D.C) ((Needs D.C).R q)
  | .box m => ask (S := Boxes D.C) m
  | .key name => .pure (κ name)

def fixPrf : (q : Static.PrfQ (trio D.C)) → Prog Sig.empty ((Static.PrfSig (trio D.C)).R q)
  | .ro q => .pure (D.H q)
  | .coins key x => .pure (D.prf.coins (κ key) x)
  | .mask key x => .pure (D.prf.mask (κ key) x)

def owned : Option (Owner D.C) := if D.dealt then some o else none

def fixedParties : Handler (Api D.C) (Boxes D.C) (Memory D.C) := fun q s => (D.parties (D.owned o) q s).lift (S := Needs D.C) (D.fixKeys κ)

def fixedOracles : Handler D.Ideal Sig.empty (Static.State (trio D.C)) := fun q t =>
  (Static.oracles D.setup o.k o.pk (withHash D.H (D.C.label o.pk)) o.share q t).lift (S := Static.PrfSig (trio D.C)) (D.fixPrf κ)

def staticWins (strong : Bool) (out : Bits × List Bits) (t : Static.State (trio D.C)) : Bool :=
  let s : (trio D.C).State := { corrupt := D.corrupt.toList, sessions := t.sessions, votes := t.votes, signed := t.signed }
  (trio D.C).singleUse s && (out.2.all fun σ => withHash D.H (D.C.verifyBits' o.pk out.1 σ)) && decide out.2.Nodup &&
    decide ((trio D.C).timesSigned s out.1 < out.2.length) && (strong || (trio D.C).timesSigned s out.1 == 0)

/-- Follows from `BatchStep`. If the key is dealt, key generation never runs, so `kg` and `leak` are arbitrary. -/
def FixedStep : Prop := ∀ κ (o : Owner D.C) (kg : Output) (leak : Result),
  (D.dealt = false → leak = kg.leak D.corrupt ∧ ∀ i h, readKey D.C (kg.to i) = some h →
    h.1 = o.pk ∧ (D.helper ≠ some i → h.2 = o.share i)) →
  ∀ strong (X : Prog (Api D.C) (Bits × List Bits)),
  ((X.simulate (D.fixedParties κ o) {}).simulate (D.idealBoxes M (D.runWith kg)) fun _ => ({}, none)).expect
      (fun r => ind (D.wins (D.owned o) strong r.1.1 r.1.2 = true ∨ D.Clash r.2)) ≤
    ((X.simulate (D.simulatedParties M o.pk leak) {}).simulate (D.fixedOracles κ o) {}).expect
      fun r => ind (D.staticWins o strong r.1.1 r.2 = true)

def coinsOf (ses : Session) (i : Party) : (trio D.C).Coins :=
  D.prf.coins (κ (D.seedLabel (ses.sid D.C), [i])) (withHash D.H (D.C.label o.pk), ses.sid D.C, i)

def honestInput (b : Batch) (nonce : Bits) (i : Party) : Bits :=
  signerInput b i (o.share i) ((if i ∈ b.signers then range b.size else []).map fun j => D.coinsOf κ o ⟨b, nonce, j⟩ i)

/-- The static game holds the sessions of a batch that opened these bits. -/
def Stored (b : Batch) (nonce opened : Bits) (t : Static.State (trio D.C)) : Prop :=
  ∀ j pub, j < b.size → readPub D.C D.H o.pk b.size opened j = some pub →
    ∃ pre coins, t.sessions.lookup (Session.sid ⟨b, nonce, j⟩ D.C) = some (pre, coins) ∧ pre.pub.ch2 = pub.ch2 ∧
      ∀ i ∈ b.signers, D.corrupt ≠ some i → coins[i] = D.coinsOf κ o ⟨b, nonce, j⟩ i

structure AfterBatch (b : Batch) (nonce opened : Bits) (t t' : Static.State (trio D.C)) : Prop where
  checks : t'.checks.length = t.checks.length + 1
  votes : t'.votes = t.votes
  signed : t'.signed = t.signed
  nodup : (t.sessions.map (·.1)).Nodup → (t'.sessions.map (·.1)).Nodup
  others : ∀ sid, (∀ j, sid ≠ Session.sid ⟨b, nonce, j⟩ D.C) → t'.sessions.lookup sid = t.sessions.lookup sid
  stored : D.Stored κ o b nonce opened t'

def BatchStep : Prop := ∀ κ (o : Owner D.C) b nonce x (t : Static.State (trio D.C)),
  (∀ j, t.sessions.lookup (Session.sid ⟨b, nonce, j⟩ D.C) = none) →
  SimLe (fun (out : Output) r => out = ⟨r.1, fun _ => []⟩ ∧ D.AfterBatch κ o b nonce r.1 t r.2) (fun _ => False)
    (D.runProgram (.presign b nonce) o.pk fun i => if D.corrupt = some i then x else D.honestInput κ o b nonce i)
    ((D.runBatch o.pk t.checks.length b nonce x).simulate (D.fixedOracles κ o) t)

end Scenario

theorem unary_inj : ∀ {a b : Nat} {x y : Bits}, List.replicate a true ++ false :: x = List.replicate b true ++ false :: y → a = b ∧ x = y
  | 0, 0, _, _, h => ⟨rfl, (List.cons.inj h).2⟩
  | 0, _ + 1, _, _, h | _ + 1, 0, _, _, h => by simp [List.replicate_succ] at h
  | a + 1, b + 1, _, _, h => have := unary_inj (a := a) (b := b) (List.cons.inj h).2; ⟨congrArg _ this.1, this.2⟩

theorem Session.sid_inj {C : Ctx} {s t : Session} (h : s.sid C = t.sid C) : s = t := by
  obtain ⟨⟨a, _, _, _, _⟩, _, _⟩ := s
  obtain ⟨⟨a', _, _, _, _⟩, _, _⟩ := t
  simp only [Session.sid, Group.Sid.mk.injEq, List.cons.injEq, Batch.signers] at h
  obtain ⟨⟨rfl, rfl, rfl, h⟩, -, e⟩ := h
  obtain ⟨rfl, h2⟩ := unary_inj h
  obtain ⟨rfl, rfl⟩ := unary_inj h2
  have : a = a' := Option.ext fun i => Decidable.not_iff_not.1 (by simpa using congrArg (i ∈ ·) e)
  rw [this]

end Faest.Rep3.E2E
