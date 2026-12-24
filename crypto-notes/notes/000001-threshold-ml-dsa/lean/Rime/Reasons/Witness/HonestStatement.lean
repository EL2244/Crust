import Rime.Reasons.Model.Game
import Rime.Witness.HonestStatement
/-! # Rime with reasons: an honest run names no party

An honest coordinator plays the game with reasons by moves alone, in a world with no corrupt party. It names the
group, runs key generation and Recover for all parties, and then one session of a signer set. It carries each message
unchanged, and it stops after a turn in which some party refused. Stops says where it can stop and which reasons it
then hears, at each table of the typed oracles and on each draw, so it needs no luck. No reason names a party or the
coordinator. Ends shows, in toy worlds, a run with no stop, a stop at Sign with the reason refused, and at rows with
stock pieces a stop at reply 4 with the reason keyCheck.

*Limits.* The primitives never fail (Kind: a signature is always returned and verifies, and a KEM key is valid and
opens its own ciphertexts). ML-KEM-1024 and ML-DSA-87 need not meet this, and after a failed decapsulation an honest
run names the sender at reply 3. The identity keys differ. No claim bounds the chance of a stop. One key generation
and one session run, with no other traffic beside them. A run in which a corrupt party or the network changes a value
is not covered, and there an honest party can be named. Each part of Ends has its own world and table. In the first
two the pieces and the nonces are 0, and in the second the hash gives no challenge that Sign admits. In the third each
coefficient of each piece is 4, so all parties fail the key check, whatever their secrets. No stop at reply 2 or at
Commit is shown, none with the reason nobody at reply 4, and none at the key check at a Gaussian row. -/
open Rime.Model Rime.Witness.Controls Rime.Witness.Honest
noncomputable section
namespace Rime.Reasons.Witness
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {ρ : Row} {W : World ρ.n} {β : Type}

/-- The turns of a run: the starts, the four replies of key generation, Recover and the four steps of a session. -/
inductive Turn | start | one | two | three | four | recover | offer | commit | reveal | sign
/-- A program of moves, which may stop with a turn and the reason of each party. -/
abbrev Carrier (ρ : Row) (W : World ρ.n) := ExceptT (Turn × (Fin ρ.n → Option Why)) (Prog (Move ρ W) (Told (Option Why)))
/-- It makes the move y, and gives the part of the reply that read takes, with the reason beside it. -/
def hear (y : Move ρ W) (read : y.Reply → Option β) : Prog (Move ρ W) (Told (Option Why)) (Option β × Option Why) :=
  (fun r => (read r.1, r.2)) <$> call y
/-- All parties take their moves in order. The program goes on if each party answered, and else it stops with all reasons. -/
def together (t : Turn) (ask : Fin ρ.n → Prog (Move ρ W) (Told (Option Why)) (Option β × Option Why)) :
    Carrier ρ W (Fin ρ.n → β) := do
  let r ← ExceptT.lift (each ρ.n ask)
  if h : ∀ i, (r i).1.isSome then pure fun i => (r i).1.get (h i) else throw (t, fun i => (r i).2)
/-- The members of S alone get a request, each at its own process. The other places hold a default value that no step
reads. -/
def signers [Inhabited β] (t : Turn) (S : SignerSet (setting ρ W)) (y : Fin ρ.n → Masked.Req ρ W) (read : ∀ i, Option (y i).Rep → Option β) :
    Carrier ρ W (Fin ρ.n → β) :=
  together t fun i => if i ∈ S.1 then hear (.request i (y i)) (read i) else pure (some default, none)
/-- The honest coordinator. Run i and process i are those of party i. The recovery data hold the view and the public
values that the party h sent, and each party's certification. -/
def carrier (p : Description (setting ρ W)) (S : SignerSet (setting ρ W)) (ctx msg : Bytes) (salt : Fin ρ.n → Key) : Carrier ρ W Unit := do
  let _ ← ExceptT.lift (call (Move.name p))
  let e₁ ← together .start fun i => hear (.start i) fun | some (.one e) => some e | _ => none
  let e₂ ← together .one fun i => hear (.deliver i (.one e₁)) fun | some (.two e) => some e | _ => none
  let e₃ ← together .two fun i => hear (.deliver i (.two e₂)) fun | some (.three e l) => some (e, l) | _ => none
  let e₄ ← together .three fun i => hear (.deliver i (.three (fun j => (e₃ j).1) fun j =>
    (e₃ j).2[(above (G := setting ρ W) j).idxOf i]?.getD ((W.kem.enc (e₂ j).1.ek 0).1, []))) fun | some (.four e) => some e | _ => none
  let e₅ ← together .four fun i => hear (.deliver i (.four e₄)) fun | some (.certification vw pub s) => some (vw, pub, s) | _ => none
  let _ ← together .recover fun i => hear (.recover i ⟨(e₅ W.h).1, (e₅ W.h).2.1, fun j => (e₅ j).2.2⟩)
    fun b => if b then some () else none
  let hd ← signers .offer S (fun _ => .offer) fun _ => id
  let c ← signers .commit S (fun i => .commit (hd i) (salt i)) fun _ => id
  let sd ← signers .reveal S (fun i => .reveal (hd i) S (fun j => (c j).1) (∑ j ∈ S.1, (c j).2.1) ctx msg) fun _ => id
  let _ ← signers .sign S (fun i => .sign (hd i) sd) fun _ => id
/-- The reasons that a turn of an honest run can show: nobody at reply 2 and at Commit, nobody or the key check at reply
4, and refused at Sign. -/
def Turn.Shows : Turn → Why → Prop
  | .two, w | .commit, w => w = .nobody
  | .four, w => w = .nobody ∨ w = .keyCheck
  | .sign, w => w = .refused
  | _, _ => False
/-- The description p lists the keys of the setup, and at the table g the run can end with o. -/
def CanEnd (g : (z : Ora (signer ρ W)) → z.Ans) (x : Tests) (p : Description (setting ρ W)) (S : SignerSet (setting ρ W)) (ctx msg : Bytes)
    (salt : Fin ρ.n → Key) (o : Except (Turn × (Fin ρ.n → Option Why)) Unit) : Prop :=
  ∃ vk s s', (vk, s) ∈ (fixed g setup).support ∧ (∀ i, vk i = some (p.keys i)) ∧
    (o, s') ∈ (fixed g ((carrier p S ctx msg salt).run.serve (answer (reasons W) x) s)).support
/-- At a stop some party gives a reason, and each reason is one that the turn can show. If the pieces always pass their
checks (Passes) and the tests for zero outputs of the hash are off, no stop comes before Commit. -/
def Stops : Prop := ∀ ρ ∈ allowed, ∀ W : World ρ.n, W.C = ∅ → Kind W → ∀ g x p S ctx msg salt t w,
  p.name.length < 256 → Injective p.keys → List.length ctx < 256 → CanEnd (W := W) g x p S ctx msg salt (.error (t, w)) →
  (∃ i, (w i).isSome) ∧ (∀ i, ∀ v ∈ w i, t.Shows v) ∧ (Passes W → ¬ x.zeros → t = .commit ∨ t = .sign)
/-- Some world with no corrupt party, some table in the range of the oracles and some description meet the premises of
Stops, and P holds of them. -/
def InToy (ρ : Row) (P : ∀ W : World ρ.n, ((z : Ora (signer ρ W)) → z.Ans) → Description (setting ρ W) → Prop) : Prop :=
  ∃ W g p, W.C = ∅ ∧ Kind W ∧ (∀ z, g z ∈ z.law.support) ∧ p.name.length < 256 ∧ Injective p.keys ∧ P W g p
/-- At each row, for each setting of the tests and each signer set, the run can end with no stop, and it can stop at Sign,
where each signer refuses, each in a world whose pieces always pass their checks. At a row with stock pieces it can
stop at reply 4, where each party fails the key check. -/
def Ends : Prop := ∀ ρ ∈ liveRows, (InToy ρ fun W g p => Passes W ∧ ∀ x S, CanEnd g x p S [] [] 0 (.ok ())) ∧
  (InToy ρ fun W g p => Passes W ∧ ∀ x S, CanEnd g x p S [] [] 0 (.error (.sign, fun i => if i ∈ S.1 then some .refused else none))) ∧
  (ρ.dist = .uniform → InToy ρ fun _ g p => ∀ x S, CanEnd g x p S [] [] 0 (.error (.four, fun _ => some .keyCheck)))
/-- An honest run names no party, and three of its ends are reached. -/
def Honest : Prop := Stops ∧ Ends
end Rime.Reasons.Witness
