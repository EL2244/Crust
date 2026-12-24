import Rep3.Spec.FromOrdinary
import Rep3.Spec.AdaptiveSanity
/-!
# Single use in the end-to-end games (`prop:single` and `cor:rules`)

The signers of `RealGame.lean` keep no record. Here their callers do, as in `app:single`. Behind callers that follow rule (b) or (c) no
adversary violates single use, so the bounds of `EndToEnd.lean` and `FromOrdinary.lean` hold for every forgery. A caller never loses its
record. The proofs are in `Rep3/EndToEnd/Callers.lean`.
-/
namespace Faest.Rep3.E2E
open Prog hiding pure bind
open Group (Sid Vote)
open BlackBox (isRandom)

/-! ## The three rules -/

/-- The answers of session `sid` (a) have one digest; or each signer answers for one digest, and the answers (b) name one quorum, or
(c) name quorums of at least `(|S| + 2) / 2` signers. -/
def Coordinated {C : Ctx} (votes : List (Vote (trio C))) (sid : Sid (trio C)) : Prop :=
  let votes := votes.filter (·.req.sid = sid)
  (∀ v ∈ votes, ∀ w ∈ votes, v.req.mu = w.req.mu) ∨
  (∀ v ∈ votes, ∀ w ∈ votes, v.party = w.party → v.req.mu = w.req.mu) ∧ ((∀ v ∈ votes, ∀ w ∈ votes, v.req.Q = w.req.Q) ∨
    ∀ v ∈ votes, sid.signers.length + 2 ≤ 2 * ((trio C).members v.req.Q).length)

def RulesHold {C : Ctx} (corrupt : Option Party) (votes : List (Vote (trio C))) : Prop :=
  let s := (trio C).honestPart { corrupt := corrupt.toList, votes }
  (∀ sid, Coordinated s.votes sid) → (trio C).singleUse s = true

/-- On every run, whatever the instances, the keys and the oracles answer. -/
def RulesGiveSingleUse : Prop := ∀ (D : Scenario) owner,
  (∀ A : Prog (Api D.C) (Bits × List Bits), (A.simulate (D.parties owner) {}).Always fun r => RulesHold D.corrupt r.2.votes) ∧
  (∀ d (A : QProg (Api D.C) D.C.P.M d (Bits × List Bits)),
    (A.against (D.parties owner) {}).Always fun r => RulesHold D.corrupt r.2.votes) ∧
  (∀ A : Prog (AndHash (Api D.C) D.C.P.M) (Bits × List Bits),
    (A.simulate (D.oracleParties owner) {}).Always fun r => RulesHold D.corrupt r.2.votes) ∧
  let h := Adaptive.oracles D (Adaptive.realBox D) owner
  (∀ A : Prog (Adaptive.Requests D.C) (Bits × List Bits), (A.simulate h {}).Always fun r => RulesHold r.2.corrupt r.2.memory.votes) ∧
  ∀ d (A : QProg (Adaptive.Requests D.C) D.C.P.M d (Bits × List Bits)),
    (A.against h {}).Always fun r => RulesHold r.2.corrupt r.2.memory.votes

/-! ## Callers with records -/

abbrev Records (C : Ctx) := List ((Sid (trio C) × Party) × C.Mu)

/-- A signer's caller approves a request if `ok` does and it has approved no other digest for the session. It writes the record in the
same step. With `early` it records every request that it approves, as in the paper, and otherwise only those that the signer answers, as in
the code. Its `pk` is the dealt one or the signer's output of key generation, which the first call only fetches. -/
def oracleCallers {C : Ctx} (ok : Sid (trio C) → (trio C).Quorum → Bool) (early : Bool) (dealt : Option (PK C.P)) :
    (q : (AndHash (Api C) C.P.M).Q) → Records C → Prog (AndHash (Api C) C.P.M) ((AndHash (Api C) C.P.M).R q × Records C)
  | .inl (.round1 ses i Q msg key), log => .query (.inl (.deliver .keyGen 0 0)) fun v =>
    (dealt.or (((outputs v i).bind fun o => readKey C (o, [])).map (·.1))).elim (pure (none, log)) fun pk => do
      let mu ← hashing (C.digest pk msg)
      if ok (ses.sid C) Q ∧ (log.lookup (ses.sid C, i)).all (· = mu) then
        .query (.inl (.round1 ses i Q msg key)) fun y => pure (y, if early || y.isSome then ((ses.sid C, i), mu) :: log else log)
      else pure (none, log)
  | q, log => .query q fun r => pure (r, log)

variable (D : Scenario) (ok : Sid (trio D.C) → (trio D.C).Quorum → Bool) (early : Bool)

/-- The same with the fixed hash. -/
def callers (dealt : Option (PK D.C.P)) (q : Call D.C) (log : Records D.C) : Prog (Api D.C) ((Api D.C).R q × Records D.C) :=
  fixing D.H (oracleCallers ok early dealt (.inl q) log)

/-- A request that `ok` approves reaches the signer if the record is empty or has its digest. -/
def CallersPass : Prop := ∀ (D : Scenario) ok early pk ses i Q msg key log,
  let mu := withHash D.H (D.C.digest pk msg)
  ok (ses.sid D.C) Q = true → (∀ e ∈ log, e.1 = (ses.sid D.C, i) → e.2 = mu) →
  callers D ok early (some pk) (.round1 ses i Q msg key) log = .query (.deliver .keyGen 0 0) fun _ =>
    .query (.round1 ses i Q msg key) fun y => .pure (y, if early || y.isSome then ((ses.sid D.C, i), mu) :: log else log)

/-- `wins` without the test of single use. -/
def forged (owner : Option (Owner D.C)) (strong : Bool) (out : Bits × List Bits) (s : Memory D.C) : Bool :=
  ((List.finRange 3).any fun i => (D.holding owner s i).any fun h => out.2.all fun σ => withHash D.H (D.C.verifyBits' h.1 out.1 σ)) &&
  decide out.2.Nodup && decide (D.timesSigned s out.1 < out.2.length) && (strong || D.timesSigned s out.1 == 0)

/-! ## Static corruption -/

def behind (A : Adversary D.C) : Adversary D.C := fun start =>
  ((A start).simulate (callers D ok early (start.map (·.1))) []).bind (.pure ·.1)

def forges (strong : Bool) (A : Adversary D.C) : Rat := ((Sanity.play D A).bind fun r => .pure (forged D r.1 strong r.2.1 r.2.2)).prob

/-- `cor:rules`: every forgery is a win, and the callers add no request. The last part ties `forges` to `Group.wins`. -/
def CallersSuffice : Prop := ∀ (D : Scenario) ok early (A : Adversary D.C),
  ((trio D.C).Policy ok → ∀ strong, forges D strong (behind D ok early A) = D.advantage strong (behind D ok early A)) ∧
  (∀ qr qs, A.Bounded qr qs → (behind D ok early A).Bounded qr qs) ∧
  ∀ strong pre, forges D strong A =
    ((Sanity.play D A).bind fun (owner, out, s) => .pure (Sanity.groupWins D owner s true strong (Sanity.ledger D s pre) out)).prob

/-- `thm:e2e` with no condition of single use. -/
def UnforgeableBehindCallers : Prop := ForAllDeployments fun D M => ∀ ok early, (trio D.C).Policy ok →
  ∀ (A : Adversary D.C) qr qs, A.Bounded qr qs → ∀ strong η, 0 ≤ η →
    forges D strong (behind D ok early A) ≤ D.bound M strong (behind D ok early A) qr η

def quantumBehind (A : QuantumAdversary D.C) : QuantumAdversary D.C := ⟨A.d, fun start =>
  ((A.run start).against (callers D ok early (start.map (·.1))) []).bind (.pure ·.1)⟩

/-- As `quantumAdvantage`. -/
def quantumForges (strong : Bool) (A : QuantumAdversary D.C) : Rat :=
  quantumProb D.H <| (QProg.ofProg D.drawOwner).bind fun owner =>
    ((((A.run (D.told owner)).against (D.parties owner) {}).against (keys D.C) []).against (realBoxes D) fun _ => {}).bind fun r =>
      .pure (forged D owner strong r.1.1.1 r.1.1.2)

def QuantumCallersSuffice : Prop := ∀ (D : Scenario) ok early,
  (∀ A : QuantumAdversary D.C, (trio D.C).Policy ok →
    (∀ strong, quantumForges D strong (quantumBehind D ok early A) = D.quantumAdvantage strong (quantumBehind D ok early A)) ∧
    ∀ qh qr qs, A.Bounded qh qr qs → (quantumBehind D ok early A).Bounded qh qr qs) ∧
  ∀ A : Adversary D.C, quantumBehind D ok early ⟨1, fun start => .ofProg (A start)⟩ = ⟨1, fun start => .ofProg (behind D ok early A start)⟩ ∧
    ∀ strong, quantumForges D strong ⟨1, fun start => .ofProg (A start)⟩ = forges D strong A

def oracleBehind (A : OracleAdversary D.C) : OracleAdversary D.C := fun start =>
  ((A start).simulate (oracleCallers ok early (start.map (·.1))) []).bind (.pure ·.1)

/-- The advantage is the mean of the probability of a forgery. Each request costs one more query to `H₂⁰`. -/
def OracleCallersSuffice : Prop := ∀ (D : Scenario) ok early (A : OracleAdversary D.C), (trio D.C).Policy ok →
  (∀ strong, Averages D.H (fun H => forges { D with H } strong (behind { D with H } ok early fun start => fixing H (A start)))
    (D.oracleAdvantage strong (oracleBehind D ok early A))) ∧
  ∀ qh qr qs, A.Bounded qh qr qs → (oracleBehind D ok early A).Bounded (fun t => qh t + if t = .H20 then qr else 0) qr qs

/-! ## Adaptive corruption -/
namespace Adaptive

def callers (dealt : Option (PK D.C.P)) : (q : Request D.C) → Records D.C → Prog (Requests D.C) ((Requests D.C).R q × Records D.C)
  | .call q, log => (E2E.callers D ok early dealt q log).lift (S := Api D.C) fun q => ask (S := Requests D.C) (.call q)
  | q, log => .query q fun r => pure (r, log)

def forged (owner : Option (Owner D.C)) (strong : Bool) (out : Bits × List Bits) (s : Game D.C) : Bool :=
  E2E.forged (D.corrupting s.corrupt) owner strong out { s.memory with votes := s.memory.votes.filter (s.corrupt ≠ some ·.party) }

def behind (A : Attacker D.C) : Attacker D.C := fun pk => ((A pk).simulate (callers D ok early pk) []).bind (.pure ·.1)

def forges (strong : Bool) (A : Attacker D.C) : Rat := ((play D A).bind fun r => .pure (forged D r.1 strong r.2.1 r.2.2)).prob

/-- The last two parts tie `forges` to `Group.wins`, and the callers to the static ones. -/
def CallersSuffice : Prop := ∀ (D : Scenario) ok early,
  (∀ A : Attacker D.C, (trio D.C).Policy ok → (∀ strong, forges D strong (behind D ok early A) = advantage D strong (behind D ok early A)) ∧
    ∀ qr qs, A.Bounded qr qs → (behind D ok early A).Bounded qr qs) ∧
  (∀ strong A (pre : D.C.Presig × Vector (Group.Coins (trio D.C)) 3), forges D strong A = ((play D A).bind fun (owner, out, s) => let D' := D.corrupting s.corrupt
    .pure (Sanity.groupWins D' owner s.memory true strong ((trio D.C).honestPart (Sanity.ledger D' s.memory pre)) out)).prob) ∧
  ∀ A : Adversary D.C, behind D ok early (atOnce none A) = atOnce none fun start => E2E.behind D ok early A start

def quantumBehind (A : QuantumAttacker D.C) : QuantumAttacker D.C :=
  ⟨A.d, fun pk => ((A.run pk).against (callers D ok early pk) []).bind (.pure ·.1)⟩

/-- As `quantumAdvantage`. -/
def quantumForges (strong : Bool) (A : QuantumAttacker D.C) : Rat :=
  quantumProb D.H <| (QProg.ofProg D.drawOwner).bind fun owner =>
    (((A.run (owner.map (·.pk))).against (oracles D (realBox D) owner) {}).against (drawKeys D.C _) []).bind fun r =>
      .pure (forged D owner strong r.1.1 r.1.2)

def QuantumCallersSuffice : Prop := ∀ (D : Scenario) ok early,
  (∀ A : QuantumAttacker D.C, (trio D.C).Policy ok →
    (∀ strong, quantumForges D strong (quantumBehind D ok early A) = quantumAdvantage D strong (quantumBehind D ok early A)) ∧
    ∀ qh qr qs, A.Bounded qh qr qs → (quantumBehind D ok early A).Bounded qh qr qs) ∧
  ∀ A : Attacker D.C, quantumBehind D ok early ⟨1, fun pk => .ofProg (A pk)⟩ = ⟨1, fun pk => .ofProg (behind D ok early A pk)⟩ ∧
    ∀ strong, quantumForges D strong ⟨1, fun pk => .ofProg (A pk)⟩ = forges D strong A

end Adaptive
end Faest.Rep3.E2E
