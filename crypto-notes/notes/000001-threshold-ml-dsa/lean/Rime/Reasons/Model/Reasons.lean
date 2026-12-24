import Rime.Model.Game
/-! # Rime: why a step refuses

A step of Rime.Model.Game returns nothing at its first failed check. The code of a party also says why. This module is
a model of that reason, in the order in which the code runs its checks. The specification defines no reasons.
Rime.Tie.withReasons (ties/Refine/Rime/Reasons.lean) ties the model to the Rust code, which shows less: it keeps a name
only at reply 2, where the entry that fails is signed (V4). The order among the other names is the model's own. The checks are those of the
specification, so the digests of empty deals are tested whatever the switches of the game say. A reason may name a
party. Reply r is the list of entries of round r, with the private messages to the party at reply 3. The party checks
it before its next step. At reply 3 (V6) and at Load (V8, V9), which runs at reply 4 and at Recover, the checks read
secrets of the party, and so does the mac at Recover. So the reason depends on them. These secrets enter in two places
alone: roundKeys, and the box that Recover opens. A name is no evidence for a third party, since the network can alter
any unsigned message.

*Left out.* Reasons that the game cannot meet, all of which follow from public values: bytes that do not decode, a
message that was not approved, data of another description, and a state of another handle, owner or form. The game
does meet a request whose handle finds no state, and gives it no reason. After a malformed Reveal the game keeps the
state, so a repeat gets the same reason. The option of bound sessions (Rime/BoundSessions), which adds tags under the
pair keys, is left out too. There Sign refuses on a tag under a pair key, so its reason depends on a secret.
The rows of ML-DSA-87, suites 7 and 11, repair and the open form have games of their own, and none of these shows
reasons. Other orders of the checks and finer reasons are in Rime.Reasons.Statement.AnyReason. -/
open Common Rime.Model
noncomputable section
namespace Rime.Reasons
open Classical Finset Function Shared.Games Common
variable {ρ : Row} {W : World ρ.n} {α : Type}

/-- The reasons: recovery data or a Reveal request of the wrong shape, a reply or request that the coordinator got wrong,
a party's value that fails a check, a failure that names nobody, a request that cannot be served, and a share that
fails the key check. -/
inductive Why
  /-- The recovery data have wrong lengths, or a Reveal request has a signer set without the party or a context of 256
  bytes or more. -/
  | malformed
  /-- The reply has wrong lengths, is for another round or changes the party's own entry, or a session request changes the
  party's own commitment or its opening. -/
  | coordinator
  /-- A value of the party with the number j fails a check. Numbers start at 1. -/
  | party (j : ℕ)
  /-- A draw of the party's own pieces or nonces fails, the identity signer gives up, a check on a zero output fails, a
  signature fails at reply 2, a certification or the mac fails at Recover, or Load fails on the party's own key identifier, on the identifier of its
  pair key with a party above it, or on a piece that it dealt itself. -/
  | nobody
  /-- Sign finds no attempt with a pick, or, with accept bits first, Respond names more than four attempts. -/
  | refused
  /-- The party's share fails the key check (V9) at Load. -/
  | keyCheck
/-- The value of c, or none if c fails. -/
def attempt (c : Y (signer ρ W) α) : Y (signer ρ W) (Option α) := OptionT.lift c.run
/-- The first party of the list whose check fails. -/
def failing (check : Party (setting ρ W) → Y (signer ρ W) Unit) : List (Party (setting ρ W)) → Y (signer ρ W) (Option (Party (setting ρ W)))
  | [] => pure none
  | j :: l => do if (← attempt (check j)).isSome then failing check l else pure (some j)
/-- The reason w, if the check fails. -/
def orSay (w : Why) (check : Y (signer ρ W) Unit) : Y (signer ρ W) (Option Why) := do
  pure (if (← attempt check).isSome then none else some w)
/-- The first party of l whose check fails, by its number. -/
def naming (l : List (Party (setting ρ W))) (check : Party (setting ρ W) → Y (signer ρ W) Unit) : Y (signer ρ W) (Option Why) := do
  pure ((← failing check l).map fun j => .party (number j))
/-- The same with no name. -/
def unnamed (l : List (Party (setting ρ W))) (check : Party (setting ρ W) → Y (signer ρ W) Unit) : Y (signer ρ W) (Option Why) := do
  pure ((← failing check l).map fun _ => .nobody)
/-- The name over all parties, for the checks of Load, which name only a party below i. -/
def namingBelow (i : Party (setting ρ W)) (check : Party (setting ρ W) → Y (signer ρ W) Unit) : Y (signer ρ W) (Option Why) := do
  pure ((← failing check (parties _)).map fun j => if j < i then .party (number j) else .nobody)
/-- The first reason that the checks give, and else that of last. -/
def firstOf : List (Y (signer ρ W) (Option Why)) → (last : Y (signer ρ W) Why) → Y (signer ρ W) Why
  | [], last => last
  | c :: l, last => do (← c).elim (firstOf l last) pure

section
variable (p : Description (setting ρ W)) (i : Party (setting ρ W))
/-- Why Load refuses the keys secret: the party's own key identifier, the identifiers of the pair keys, the draws of the
pieces, their images, and the key check. -/
def loadWhy (P : Public (setting ρ W)) (secret : List Key) : Y (signer ρ W) Why := do
  let drawn ← (held i).mapM fun C => attempt (piece (secret.getD (ρ.n + (held i).idxOf C) 0) P.sid C)
  let E (C : PieceSet (setting ρ W)) : Option Pair := drawn[(held i).idxOf C]?.join.map (·.2)
  let A ← expandA P.rho
  firstOf [
    orSay .nobody do test ((← keyId (← H (.rootKey (secret.getD 0 0))).1 P.sid i i) = (P.ids i).1),
    namingBelow i fun j => if j = i then pure () else do
      test ((P.ids (min i j)).2.1[(above (min i j)).idxOf (max i j)]? =
        some (← keyId (secret.getD (1 + (others i).idxOf j) 0) P.sid i j)),
    namingBelow i fun j => test (∀ C ∈ held i, dealer C = some j → (E C).isSome),
    namingBelow i fun j => test (∀ C ∈ held i, dealer C = some j → ∀ x ∈ E C, Common.image A x = P.img C),
    orSay .keyCheck (test (∀ S : SignerSet (setting ρ W), i ∈ S.1 → (setting ρ W).check i S.1 (shareOf (fun C => (E C).getD 0) i S)))]
    (pure .nobody)
/-- The secrets that the checks of a reply read: at reply 3 the decapsulated keys of the private messages, and at reply 4
what goes in the box and Load reads, which are the root, the pair keys and the seeds of the held pieces. -/
def roundKeys : Run (setting ρ W) → Reply (setting ρ W) → Y (signer ρ W) (List Key)
  | .three run _ vw₁ .., .three _ parcel => do
    let dk := (W.kem.gen (← H (.draw run vw₁ .kem))).2; pure ((below i).map fun j => W.kem.dec dk (parcel j).1)
  | .four _ rs _ _ _ _ _ ps got _, .four _ => do
    let κ ← (others i).mapM fun j => H (.pairKey (ps j))
    let sp ← (held i).mapM fun C => (dealer C).elim (pure 0) fun j =>
      if j = i then H (.dealDraw rs (.seed C)) else pure ((got j).getD ((sent j i).idxOf C) 0)
    pure ((← H (.dealDraw rs .root)) :: κ ++ sp)
  | _, _ => pure []
/-- Why party i refuses a reply, if its checks read the secrets sec. Of the run it reads public values alone. A reply for
another round, with wrong lengths or with a changed own entry names the coordinator. At reply 3 all tags are checked
before all deals, while the step of the game goes sender by sender. At reply 4 Load follows the checks on public
values. -/
def roundWhy (sec : List Key) : Run (setting ρ W) → Reply (setting ρ W) → Y (signer ρ W) Why
  | .one _ _ mine, .one e => firstOf [
    orSay .coordinator (test (e i = mine ∧ ∀ j, (e j).deals.length = (above j).length)),
    naming (parties _) fun j => all ((above j).filter (sent j · = [])) fun k => do
      test ((e j).deal j k = some (← H (.dealDigest (← H (.description p)) j k [])))] (pure .nobody)
  | .two _ _ vw₁ e₁ mine, .two e => firstOf [
    orSay .coordinator (test (e i = mine)),
    unnamed (parties _) fun j => do
      test (W.identity.verify (p.keys j) (context "round") (← H (.round vw₁ 2 (number j) (← H (.entry (.two (e j).1))))).bytes (e j).2),
    naming (parties _) fun j => test (W.kem.valid (e j).1.ek),
    naming (parties _) fun j => do test ((← H (.coin (← H (.description p)) j (e j).1.coin)) = (e₁ j).coin)] (pure .nobody)
  | .three _ _ _ vw₂ e₁ _ _ _ mine, .three e parcel =>
    let ps (j : Party (setting ρ W)) : Y (signer ρ W) Dig := H (.pair (sec.getD ((below i).idxOf j) 0) vw₂ (number j) (number i) (parcel j).1)
    firstOf [
      orSay .coordinator (test (e i = mine ∧ (∀ j ∈ below i, (parcel j).2.length = (sent j i).length) ∧
        ∀ j, (e j).tags.length = (above j).length ∧ Listed j (e j).pairIds (e j).sessionKey ∧
          (e j).images.map (·.2.length) = if dealtBy j = [] then none else some (dealtBy j).length)),
      naming (below i) fun j => do test ((e j).tags[(above j).idxOf i]? = some (← H (.tag (← ps j) (parcel j).2))),
      naming (below i) fun j => do
        test ((e₁ j).deal j i = some (← H (.dealDigest (← H (.description p)) j i (hide (parcel j).2 (← H (.pad (← ps j)))))))]
      (pure .nobody)
  | .four _ _ vw₂ _ rho sid e₃ _ _ mine, .four e => do
    let pads ← (parties _).mapM fun j => (e j).elim (pure []) fun op => do pure (List.ofFn (← H (.image vw₂ j op)).2)
    let im (C : PieceSet (setting ρ W)) : Option (Vec 6 Fq) := do
      let j ← dealer C; let k := (dealtBy j).idxOf C
      Wide.read (Wide.xor (← (← (e₃ j).images).2[k]?) (← (← pads[j.val]?)[k]?))
    firstOf [
      orSay .coordinator (test (e i = mine ∧ ∀ j, (e j).isSome ↔ dealtBy j ≠ [])),
      naming (parties _) fun j => (e j).elim (pure ()) fun op => do
        test ((e₃ j).images.map (·.1) = some (← H (.image vw₂ j op)).1),
      naming (parties _) fun j => test (∀ C ∈ dealtBy j, (im C).isSome)]
      (loadWhy i ⟨rho, sid, fun j => ((e₃ j).rootId, (e₃ j).pairIds, (e₃ j).sessionKey), fun C => (im C).getD 0⟩ sec)
  | _, _ => pure .coordinator
/-- Why Recover refuses the data r. box holds the opened bytes, if Check and the mac pass. -/
def recoverWhy (r : RecoveryData (setting ρ W)) (box : Option Bytes) : Y (signer ρ W) Why := firstOf [
  orSay .malformed (test (∀ j, Listed j (r.publicValues.ids j).2.1 (r.publicValues.ids j).2.2 ∧ (r.certifications j).1.1.length = 32 * secretLength j))]
  (box.elim (pure .nobody) fun b => loadWhy i r.publicValues (keys b))
/-- Why a session step refuses. A request that finds no state has no reason, since no step runs. Sign names the first
signer whose seed does not open its commitment, or the coordinator if this is the party itself. If all seeds open, no
attempt has a pick and the reason is refused. -/
def sessionWhy (gid : Dig) : Masked.Req ρ W → Store ρ W → Y (signer ρ W) Why
  | .offer, _ => failure
  | .commit hd _, s => do test (s.offered hd); pure .nobody
  | .reveal hd S _ _ ctx _, s => do
    test (s.committed hd).isSome; pure (if i ∈ S.1 ∧ ctx.length < 256 then .coordinator else .malformed)
  | .sign hd sd, s => do
    let c := (← need (s.revealed hd)).2
    let j ← failing (fun j => do test ((← OptionT.lift (call (Ora.s (T := signer ρ W) (Masked.Point.commit gid j (sd j))))).1 = c.commits j))
      ((parties _).filter (· ∈ c.S.1))
    pure (j.elim .refused fun j => if j = i then .coordinator else .party (number j))
end

/-- Why a move fails at the state s, for the corrupt set C. It fails itself if no step of an honest party runs. keysOf and
boxOf read the secrets. -/
def whyWith (C : Finset (Fin ρ.n)) (keysOf : Party (setting ρ W) → Run (setting ρ W) → Reply (setting ρ W) → Y (signer ρ W) (List Key))
    (boxOf : Description (setting ρ W) → Party (setting ρ W) → RecoveryData (setting ρ W) → Y (signer ρ W) Bytes) : Move ρ W → Model.State ρ W → Y (signer ρ W) Why
  | .name _, _ => failure
  | .start j, s => do test (s.description.isSome ∧ j ∉ C); pure .nobody
  | .deliver m r, s => do
    let p ← need s.description; let (j, a) ← need s.runs[m]?; let a ← need a
    test (j ∉ C); roundWhy p j (← keysOf j a r) a r
  | .recover j r, s => do let p ← need s.description; test (j ∉ C); recoverWhy j r (← attempt (boxOf p j r))
  | .ack j _, _ => do test (j ∉ C); pure .nobody
  | .request m y, s => do let (g, a) ← need s.processes[m]?; test (a.i ∉ C); sessionWhy a.i g.gid y (s.kept m)
/-- The reason as the party computes it, from its own secrets. -/
def why (C : Finset (Fin ρ.n)) (y : Move ρ W) (s : Model.State ρ W) : Y (signer ρ W) Why :=
  whyWith C roundKeys (fun p j => unboxed p (s.seed j) j) y s
end Rime.Reasons
