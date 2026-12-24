import Shamir.Spec.Composition
import Rep3.EndToEnd.Defs
/-! The steps of the proof of Composes, as propositions. -/
namespace Faest.Shamir.E2E
open Rep3 (K Output withHash)
open Rep3.E2E (readPub)
open Prog hiding pure bind
open List (range)
variable {G : Group}

@[simp] theorem update_same {α} (f : Job G → α) (j a) : update f j a j = a := ite_eq_left rfl
theorem update_other {α} (f : Job G → α) {j j'} (a) (h : j' ≠ j) : update f j a j' = f j' := ite_eq_right h

def Scenario.budget (D : Scenario) (qr qs : Nat) : Static.Budget := ⟨fun _ => 0, if D.dealt then qs else 0, D.qp, D.qp, qr, qr⟩

abbrev KeyFn (G : Group) := Static.KeyName G → G.Seed

namespace Scenario
variable (D : Scenario) (M : Simulation D.G)

/-- The same as runProgram, with the output of key generation fixed. -/
def runWith (kg : Output) (job : Job D.G) (pk : PK D.C.P) (input : D.G.Party → Input) : Prog Sig.empty Output :=
  if job = .keyGen then .pure kg else D.runProgram job pk input

/-- All honest members have joined an instance to which Realised does not apply. -/
def Clash (s : Boxed D.G) : Prop := ∃ job, (s job).1.streams.isSome = true ∧
  (¬ job.Proper ∨ ∃ i, i ∉ D.corrupt ∧ (s job).1.pk i ≠ (s job).1.pk D.lead)

noncomputable def idealWins (strong : Bool) (A : Adversary D.G) : Rat :=
  ((D.experiment strong A).simulate (D.idealBoxes M D.runProgram) fun _ => ({}, none)).expect fun r => ind (r.1 = true ∨ D.Clash r.2)

def CtrStep : Prop := D.Standard → (∀ job pk, job.Proper → (D.protocol job pk).Reads D.ids (D.length job)) → ∀ strong A,
  D.advantage strong A = ((D.distinguisher strong A).lift (S := Rep3.E2E.Streams) (Rep3.E2E.ctrStreams D.counter)).prob

def HybridStep : Prop := D.Standard → ∀ ε, 0 ≤ ε → D.Realised M ε → ∀ strong A,
  ((D.distinguisher strong A).lift (S := Rep3.E2E.Streams) bits).prob ≤
    D.idealWins M strong A + D.advHash M strong A + ((D.qp + 1 : Nat) : Rat) * ε

/-- Follows from FixedStep. -/
def StaticStep : Prop := ∀ strong A, D.idealWins M strong A ≤ probWith D.H (Static.game D.setup D.prf strong (D.forger M A))

def CountStep : Prop := D.Standard → ∀ (A : Adversary D.G) qr qs, A.Bounded qr qs →
  Static.Bounded (D.forger M A) (D.budget qr qs) ∧
  ∀ strong, (D.distinguisher strong A).AtMost (fun _ => true) ((D.qp + 1) * D.ids.countP (hidden D.corrupted))

/-! ## With all keys fixed -/
variable (κ : KeyFn D.G) (o : Owner D.G)

def fixKeys : (q : Need D.G) → Prog (Boxes D.G) ((Needs D.G).R q)
  | .box m => ask (S := Boxes D.G) m
  | .key name => .pure (κ name)

def fixPrf : (q : Static.PrfQ D.G) → Prog Sig.empty ((Static.PrfSig D.G).R q)
  | .ro q => .pure (D.H q)
  | .coins key x => .pure (D.prf.coins (κ key) x)
  | .mask key x => .pure (D.prf.mask (κ key) x)

def owned : Option (Owner D.G) := if D.dealt then some o else none

def fixedParties : Handler (Api D.G) (Boxes D.G) (Memory D.G) := fun q s => (D.parties (D.owned o) q s).lift (S := Needs D.G) (D.fixKeys κ)

def fixedOracles : Handler D.Ideal Sig.empty (Static.State D.G) := fun q t =>
  (Static.oracles D.setup o.k o.pk (withHash D.H (D.C.label o.pk)) o.share q t).lift (S := Static.PrfSig D.G) (D.fixPrf κ)

def staticWins (strong : Bool) (out : Bits × List Bits) (t : Static.State D.G) : Bool :=
  let s : D.G.State := { corrupt := D.corrupt, sessions := t.sessions, votes := t.votes, signed := t.signed }
  D.G.singleUse s && (out.2.all fun σ => withHash D.H (D.C.verifyBits' o.pk out.1 σ)) && decide out.2.Nodup &&
    decide (D.G.timesSigned s out.1 < out.2.length) && (strong || D.G.timesSigned s out.1 == 0)

/-- Follows from BatchStep. If the key is dealt, key generation never runs, so kg and leak are arbitrary. -/
def FixedStep : Prop := ∀ κ (o : Owner D.G) (kg leak : Output),
  (D.dealt = false → leak = (D.roles .keyGen).only D.corrupted kg ∧
    ∀ i h, readKey i ((D.roles .keyGen).only (· = i) kg) = some h → h = (o.pk, o.share i)) →
  ∀ strong (X : Prog (Api D.G) (Bits × List Bits)),
  ((X.simulate (D.fixedParties κ o) {}).simulate (D.idealBoxes M (D.runWith kg)) fun _ => ({}, none)).expect
      (fun r => ind (D.wins (D.owned o) strong r.1.1 r.1.2 = true ∨ D.Clash r.2)) ≤
    ((X.simulate (D.simulatedParties M o.pk leak) {}).simulate (D.fixedOracles κ o) {}).expect
      fun r => ind (D.staticWins o strong r.1.1 r.2 = true)

def coinsOf (ses : Session D.G) (i : D.G.Party) : D.G.Coins :=
  D.prf.coins (κ (D.seedLabel ses.sid, [i])) (withHash D.H (D.C.label o.pk), ses.sid, i)

def honestInput (b : Batch D.G) (nonce : Bits) (i : D.G.Party) : Input :=
  signerInput b i (o.share i) ((if i ∈ b.signers then range b.size else []).map fun j => D.coinsOf κ o ⟨b, nonce, j⟩ i)

def Stored (b : Batch D.G) (nonce opened : Bits) (t : Static.State D.G) : Prop :=
  ∀ j pub, j < b.size → readPub D.C D.H o.pk b.size opened j = some pub →
    ∃ pre coins, t.sessions.lookup (Session.sid ⟨b, nonce, j⟩) = some (pre, coins) ∧ pre.pub.ch2 = pub.ch2 ∧
      ∀ i ∈ b.signers, i ∉ D.corrupt → coins[i] = D.coinsOf κ o ⟨b, nonce, j⟩ i

structure AfterBatch (b : Batch D.G) (nonce opened : Bits) (t t' : Static.State D.G) : Prop where
  checks : t'.checks.length = t.checks.length + 1
  votes : t'.votes = t.votes
  signed : t'.signed = t.signed
  nodup : (t.sessions.map (·.1)).Nodup → (t'.sessions.map (·.1)).Nodup
  others : ∀ sid, (∀ j, sid ≠ Session.sid ⟨b, nonce, j⟩) → t'.sessions.lookup sid = t.sessions.lookup sid
  stored : D.Stored κ o b nonce opened t'

def BatchStep : Prop := ∀ κ (o : Owner D.G) (b : Batch D.G) nonce (x : Input) (t : Static.State D.G), b.proper = true →
  (∀ j, t.sessions.lookup (Session.sid ⟨b, nonce, j⟩) = none) →
  SimLe (fun (out : Output) r => out = ⟨r.1, fun _ => []⟩ ∧ D.AfterBatch κ o b nonce r.1 t r.2) (fun _ => False)
    (D.runProgram (.presign b nonce) o.pk fun i => if i ∈ D.corrupt then x else D.honestInput κ o b nonce i)
    ((D.runBatch o.pk t.checks.length b nonce x).simulate (D.fixedOracles κ o) t)

end Scenario

theorem Session.sid_inj {s t : Session G} (h : s.sid = t.sid) : s = t := by
  obtain ⟨⟨_, _, _, _, _, _⟩, _, _⟩ := s
  obtain ⟨⟨_, _, _, _, _, _⟩, _, _⟩ := t
  simp only [Session.sid, Group.Sid.mk.injEq, List.cons.injEq] at h
  obtain ⟨⟨rfl, rfl, rfl, h⟩, rfl, rfl⟩ := h
  obtain ⟨rfl, h2⟩ := Rep3.E2E.unary_inj h
  obtain ⟨rfl, rfl⟩ := Rep3.E2E.unary_inj h2
  rfl

end Faest.Shamir.E2E
