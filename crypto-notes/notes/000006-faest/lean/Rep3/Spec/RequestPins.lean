import Rep3.Spec.AdaptiveSanity
/-!
# Requests and their price in the games for three parties

Each statement fails if a definition gives the adversary less of the network, makes honest parties refuse more, or makes the bound larger.
The proofs are in `Rep3/EndToEnd/RequestPins.lean`.
-/
namespace Faest.Rep3.E2E.Pins
open Prog hiding pure bind

/-- The adversary names the identifier, the messages of the corrupt party and the order of delivery, and sees what the instance shows. -/
def MovesPassOn : Prop := ∀ (D : Scenario) owner (s : Memory D.C) job,
  let pass (m : Move D.C) (s : Memory D.C) {α} (f : View Bits → α) : Prog (Needs D.C) (α × Memory D.C) :=
    .query (.box m) fun v => .pure (f (shown v), { s with output := update s.output m.job (outputs v) })
  (∀ v : View Result, (shown v).messages = v.messages ∧ ∀ i, outputs (shown v) i = (outputs v i).map (·.1) ∧
    (((shown v).status i matches .stopped) = (v.status i matches .stopped))) ∧
  (∀ j m, D.parties owner (.send job j m) s = pass { job, action := .send j m } s id) ∧
  (∀ i j, D.parties owner (.deliver job i j) s = pass { job, action := .deliver i j } s id) ∧
  (∀ i ident, D.corrupt ≠ some i → D.parties none (.join .keyGen i ident) s = pass { job := .keyGen, action := .join i ident [] } s some) ∧
  ∀ b nonce i ident pk share started, D.holding owner s i = some (pk, share) → D.starting s.started b nonce i = some started →
    D.parties owner (.join (.presign b nonce) i ident) s =
      (mapList (fun j => D.expand pk ⟨b, nonce, j⟩ i) (if i ∈ b.signers then List.range b.size else [])).bind fun sessions =>
        pass ⟨.presign b nonce, .join i ident (signerInput b i share sessions), pk⟩ { s with started } some

/-- An instance is the network of `Network.lean`, with streams in counter mode, and shows all messages to the corrupt party. -/
def InstancesAreReal : Prop := ∀ (D : Scenario) m nets, (realBoxes D m nets).Always fun r => ∃ fresh,
  let N := match m.action with
    | .join i ident input => (nets m.job).join D.corrupt i ((D.protocol m.job m.pk).start (fun _ => ctrStream D.counter) fresh i ident input)
    | .send j x => (nets m.job).send D.corrupt j x
    | .deliver i j => (nets m.job).deliver i j
  r = (N.view D.corrupt, fun job => if job = m.job then N else nets job)

/-- Any batch within the budget starts, with any options, unless the helper is to sign. With any options, a signer whose batch has finished
answers Round 1 for any quorum, with one vote, and Round 2 for a correct MAC. -/
def SignersAnswer : Prop := ∀ (D : Scenario) owner (s : Memory D.C) (ses : Session) i pk share r pub msg,
  (1 ≤ ses.batch.size → ses.batch.size ≤ D.qp → (∀ h, D.helper = some h → h ∉ ses.batch.signers) → (D.starting [] ses.batch ses.nonce i).isSome) ∧
  (i ∈ ses.batch.signers → ses.index < ses.batch.size → D.holding owner s i = some (pk, share) → s.output ses.job i = some r →
  readPub D.C D.H pk ses.batch.size r.1 ses.index = some pub →
  let mu := withHash D.H (D.C.digest pk msg)
  (∀ Q key, i ∈ (trio D.C).members Q → (trio D.C).isQuorum (ses.sid D.C) Q → (D.parties owner (.round1 ses i Q msg key) s).Always fun x =>
    x.1.isSome ∧ x.2 = { s with votes := ⟨⟨ses.sid D.C, Q, mu⟩, i, msg⟩ :: s.votes }) ∧
  ∀ a m, D.parties owner (.round2 ses i msg a m) s = (D.expand pk ses i).bind fun coins => .pure (
    if m ≠ (trio D.C).mac coins a mu then .badMac else
    (withHash D.H (D.C.challenge pub.ch2 a mu)).elim .noCounter fun c => .pads c ((ses.batch.code D.C).release c.1 coins.pad), s))

/-- A request costs `2^-128`, and the adaptive bounds add one term for each of four guesses. -/
def RequestsArePriced : Prop :=
  (∀ (D : Scenario) M strong A qr η, D.bound M strong A qr η = D.bound M strong A 0 η + (1 + η) * ((qr : Rat) / 2 ^ 128)) ∧
  ∀ x : Rat, Adaptive.overGuesses (fun _ => x) = 4 * x

end Faest.Rep3.E2E.Pins
