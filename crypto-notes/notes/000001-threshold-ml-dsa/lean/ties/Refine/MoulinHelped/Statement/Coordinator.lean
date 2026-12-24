import Refine.MoulinHelped.Statement.CoordinatorRounds
import Refine.MoulinHelped.Statement.Findings
import Refine.MoulinHelped.Statement.Sessions
import Refine.MoulinHelped.Statement.Values
import Rust.MoulinHelped.Funs
open Common MoulinMajority MoulinHelped
/-! # The calls of the coordinator

Each call of the coordinator's code computes one of its rounds on every list of messages that comes in: the bytes of the
reply, the findings, the request to disclose, the ready batch and the signatures. Three events lie outside the game. The starts of phases in this file refuse a
message that starts with 255. If the
draw of the audit finds no byte, the code asks for disclosures. A replay compares digests, so its findings are those of
the game up to a collision (Clash). -/
noncomputable section
namespace Refine.Helped.Coordinator
open Rust hiding le
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP moulin_core moulin_majority
open Refine.Helped
variable {G : Setup} {σ β : Type} (X : Tables)

abbrev Messages := Slice (Option (alloc.vec.Vec U8))
/-- The messages stand by place, and w gives them by party. A missing place is silence. -/
def Hears (t : MoulinHelped.Task G) (ms : Messages) (w : Words G) : Prop :=
  ∀ j ∈ t.partyList ++ t.receiverList, w j = (ms.val[(t.partyList ++ t.receiverList).idxOf j]?).join.map (bytes ·.val)
def ReplyIs (t : MoulinHelped.Task G) (out : wire.Reply) (v : ByteBlame.View G) : Prop :=
  bytes out.common.val = v.common ∧ out.private.val.map (bytes ·.val) = (t.partyList ++ t.receiverList).map v.own
/-- The findings f are y, where at names the party at each index and a misfit lies on the parties of t. -/
def FindingsAre (at' : ℕ → Party G) (t : MoulinHelped.Task G) (f : select.Findings) (y : Finding G) : Prop :=
  ∃ S, nats S = t.partyList.map G.point ∧ Plan.Stands t.committee at' #(G.members t.committee) S f y

/-! ## A batch -/
/-- Where the coordinator stands: before the commit point, after it, before disclosures, or at the end. -/
inductive Stand (G : Setup)
  | early (k : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)) (l : Link G) (h : ByteBlame.RoundLog G) (r : Broadcast G)
  | late (s : Outgoing G OutputShares) (k : Broadcast G → (Party G → Vals) → PostCommit G ReadyBatch) (l : Link G) (due : Option Vals) (pub : ℕ → Vec 5 Fq)
  | discloses (l : Link G) (h : ByteBlame.RoundLog G) | ended
section
variable (at' : ℕ → Party G) (key : KeyInfo) (z : ℕ → Bytes) (At : σ → Stand G → Prop) (Collects : β → Link G → ReadyBatch → (ℕ → Vec 5 Fq) → Prop)
abbrev Turned (σ τ : Type) := core.result.Result (coordinator.Turn τ) coordinator.Failure × σ
def Finds {τ S : Type} (At : σ → S → Prop) (ended : S) (t : MoulinHelped.Task G) (y : Finding G) (r : Turned σ τ) : Prop :=
  ∃ f, r.1 = .Err (.Found f) ∧ FindingsAre at' t f y ∧ At r.2 ended
def Replies {τ S : Type} (At : σ → S → Prop) (t : MoulinHelped.Task G) (v : ByteBlame.View G) (s : S) (r : Turned σ τ) : Prop :=
  ∃ out, r.1 = .Ok (.Reply out) ∧ ReplyIs t out v ∧ At r.2 s
/-- The reply v to the parties of t has been formed, and the steps after the commit point go on as p on the link l. -/
def GoesLate (t : MoulinHelped.Task G) (v : ByteBlame.View G) (p : PostCommit G ReadyBatch) (l : Link G) (due : Option Vals) (pub : ℕ → Vec 5 Fq)
    (r : Turned σ β) : Prop := match (settled X l p {}).1 with
  | .send s k => Replies At t v (.late s k l due pub) r
  | .done pool => ∃ b out, r.1 = .Ok (.Done b out) ∧ ReplyIs t out v ∧ Collects b l pool pub ∧ At r.2 .ended
  | _ => False
/-- One round of a batch on the words w. z gives the strings of rounds 2 and 3, and S the parties of the batch. -/
def BatchRound (S : List (Party G)) (w : Words G) (r : Turned σ β) : Stand G → Prop
  | .early k l h c => if (formal l w).Nonempty then Finds at' At .ended l.task (formal l w) r else
    match earlyRound X key l h c (z l.n) (cutAll l w) with
    | .found y => Finds at' At .ended l.task y r
    | .disclose l h => r.1 = .Err .Disclose ∧ At r.2 (.discloses l h)
    | .reply v l' h c a => if l.n = 2 ∧ ¬ Served a l.task.audits l.task.candidates 0 then r.1 = .Err .Disclose ∧ At r.2 (.discloses l' h) else
      match k c c.list with
      | .send _ k => Replies At l.task v (.early k l' h c) r
      | .done κ => GoesLate X At Collects l.task v (openMaskedKey l.task.afterCommit l.party key (h[if l.task.slots = 0 then 3 else 6]?.elim 0 (·.2.2.2.word)) κ.revealed)
          (if l.task.slots = 0 then l' else { l' with task := l.task.afterCommit, n := 17 }) none (known l.task h κ) r
      | _ => r.1 = .Err .Disclose ∧ At r.2 (.discloses l' h)
  | .late s k l due pub => if (formal l w S).Nonempty then Finds at' At .ended l.task (formal l w S) r else
    match lateRound X l s due (cutAll l w) with
    | .found y => Finds at' At .ended l.task y r
    | .reply v l' c lst _ due => GoesLate X At Collects l.task v (k c lst) l' due pub r
    | .opened _ => False
  | s => r.1 = .Err (.Abort .OutOfTurn) ∧ At r.2 s
def Stand.task : Stand G → Option (MoulinHelped.Task G) | .early _ l .. | .late _ _ l .. | .discloses l _ => l.task | .ended => none
end

/-! ## An online phase -/
inductive Phase (G : Setup)
  | waits (s : Outgoing G OutputShares) (k : Broadcast G → (Party G → Vals) → PostCommit G Unit) (l : Link G) (due : Option Vals) (seen : Seen) (accept : Vals)
  | ended
/-- One round of the phase on the attempts ts and the message m. It ends with signatures, or with none if no attempt is left. -/
def PhaseRound (at' : ℕ → Party G) (At : σ → Phase G → Prop) (S : List (Party G)) (p : ReadyBatch) (pub : ℕ → Vec 5 Fq) (ts : List ℕ) (m : Bytes)
    (w : Words G) (r : Turned σ (alloc.vec.Vec (alloc.vec.Vec U8))) : Phase G → Prop
  | .waits s k l due seen accept => if (formal l w S).Nonempty then Finds at' At .ended l.task (formal l w S) r else
    match lateRound X l s due (cutAll l w) with
    | .found y => Finds at' At .ended l.task y r
    | .opened z => ∃ v out, r.1 = .Ok (.Done v out) ∧ owned v.val = signatures (G := G) X p pub ts m seen accept z ∧
        out.common.val = [] ∧ out.private.val = [] ∧ At r.2 .ended
    | .reply v l' c lst z due => match settled X l' (k c lst) seen with
      | (.send s k, seen) => Replies At l.task v (.waits s k (lively l' s) due seen z) r
      | _ => ∃ none' out, r.1 = .Ok (.Done none' out) ∧ none'.val = [] ∧ ReplyIs l.task out v ∧ At r.2 .ended
  | .ended => r.1 = .Err (.Abort .OutOfTurn) ∧ At r.2 .ended
/-- The values of the sums in party j's message. -/
def sumsOf (l : Link G) (w : Words G) (j : Party G) : Vals := (cutAll l w j).values fun | .sum _ f => some f | _ => none
/-- The coordinator's own share in a round of a four-round phase: the round's sum on the helpers' terms alone, as its follower holds
them after collect. -/
def ownShare (s : Outgoing G OutputShares) (terms : Vals) : Vals := (s.body (Function.update 0 .part terms)).sum
/-- One round of a four-round phase on the attempts ts and the message m, among the signers. The reply holds the sum of the
signers' messages and the coordinator's own share. The game lets the attacker name that sum, so it is defined here. The phase
ends with the signatures of its attempts after the fourth round, or with none if no attempt has a challenge. -/
def ShortRound (at' : ℕ → Party G) (At : σ → Phase G → Prop) (S : List (Party G)) (p : ReadyBatch) (pub : ℕ → Vec 5 Fq) (ts : List ℕ)
    (m : Bytes) (terms : Vals) (w : Words G) (r : Turned σ (alloc.vec.Vec (alloc.vec.Vec U8))) : Phase G → Prop
  | .waits s k l _ seen _ => let l := lively l s; let u := { l with task := l.task.among l.task.signers }
    let y := ByteBlame.sortMessages u w (fun j d => (ByteBlame.parts l j d).isSome) S
    let sum := ((l.task.signers.sort (· ≤ ·)).map (sumsOf l w)).sum + ownShare s terms
    if y.Nonempty then Finds at' At .ended l.task y r
    else if s.step matches .release _ then ∃ v out, r.1 = .Ok (.Done v out) ∧
      owned v.val = signatures (G := G) X p pub ts m seen (fun _ => (1, 0)) (fun n => (0, ((sum n).1.val : Fq))) ∧
      out.common.val = [] ∧ out.private.val = [] ∧ At r.2 .ended
    else let v : ByteBlame.View G := { common := briefCommon l sum }; ∃ out, ReplyIs l.task out v ∧ let x := val X (ByteBlame.taking l v) (l, {}, ⟨[], []⟩)
      match settled X x.1 (k x.2.1 0) seen with
      | (.send s k, seen) => r.1 = .Ok (.Reply out) ∧ At r.2 (.waits s k x.1 none seen 0)
      | _ => ∃ v, r.1 = .Ok (.Done v out) ∧ v.val = [] ∧ At r.2 .ended
  | .ended => r.1 = .Err (.Abort .OutOfTurn) ∧ At r.2 .ended
/-- The terms that the helpers deposited, in the messages w of the batch's last round. -/
def termsOf (l : Link G) (w : Words G) : Vals := ((l.task.partyList.filter (· ∉ l.task.signers)).map (sumsOf l w)).sum
/-- The coordinator's batch after the last reply, with its task on the set S. collect reads the helpers' terms and
any complaints. Its ready batch holds the sum of the terms and serves the online phases. -/
def Collecting (X : Tables) (at' : ℕ → Party G) (S : List (Party G))
    (Collects : moulin_helped.coordinator.Prepared → Link G → ReadyBatch → (ℕ → Vec 5 Fq) → Prop)
    (Ready : moulin_helped.deposit.Ready → Link G → ReadyBatch → (ℕ → Vec 5 Fq) → Vals → Prop) : Prop := letI := X.ext
  ∀ b l p pub ms w, Collects b l p pub → Hears l.task ms w →
    moulin_helped.coordinator.Prepared.collect b ms ⦃ r => let y := collected l w S
      if y.Nonempty then ∃ f, r = .Err (.Found f) ∧ FindingsAre at' l.task f y else ∃ b', r = .Ok b' ∧ Ready b' l p pub (termsOf l w) ⦄
/-- The list names distinct members of the committee, and each holder of the batch among them. -/
def Listed (l : Link G) (S : List (Party G)) : Prop := (∀ j ∈ S, j ∈ G.members l.task.committee) ∧ S.Nodup ∧ l.task.partyList ⊆ S
/-- The online phases on the coordinator's ready batches, whose tasks had the parties S. A phase starts on S alone, as in the model. -/
structure Phases (at' : ℕ → Party G) (S : List (Party G)) (Ready : moulin_helped.deposit.Ready → Link G → ReadyBatch → (ℕ → Vec 5 Fq) → Vals → Prop) : Prop where
  left : letI := X.ext; ∀ b l p pub terms, Ready b l p pub terms →
    sign.Batch.left b.batch ⦃ r => nats r.val = (List.range l.task.attempts).filter (p.image · ≠ none) ⦄
  listed : ∀ b l p pub terms, Ready b l p pub terms → Listed l S
  long : letI := X.ext; ∀ b l p pub terms (set ts m : Slice U8), Ready b l p pub terms → nats set.val = S.map G.point →
    ts.val.length < 256 → m.val.length < 2 ^ 59 → let ns := nats ts.val
    let l' := { l with digest := List.ofFn (X.hashOf "sign" [l.digest, counted ns, bytes m.val, [2]]), start := l.n, attempts := ns.length }
    if (bytes m.val).take 1 ≠ [255] ∧ ns ≠ [] ∧ ns.Pairwise (· < ·) ∧ ∀ τ ∈ ns, p.image τ ≠ none then ∃ At : coordinator.Online → Phase G → Prop,
      moulin_helped.coordinator.long b set ts m ⦃ r => ∃ s request, r.1 = .Ok (s, request) ∧
        bytes request.val = encode [l.sid, counted ns, bytes m.val, [2]] ∧
        Ready r.2 l { p with image := fun τ => if τ ∈ ns then none else p.image τ } pub terms ∧
        ∃ c k, (settled X l' (signing l.task l.party p ns (bytes m.val)) {}).1 = .send c k ∧ At s (.waits c k l' none {} 0) ⦄ ∧
      (∀ s x b' p' ms w, At s x → Ready b' l p' pub terms → p'.key = p.key → p'.A = p.A → p'.maskedKey = p.maskedKey → Hears l.task ms w →
        coordinator.Online.round s b'.batch ms ⦃ r => PhaseRound X at' At S p pub ns (bytes m.val) w r x ⦄) ∧
      ∀ s x b' l₂ p' pub' terms' ms, At s x → Ready b' l₂ p' pub' terms' → l₂.sid ≠ l.sid →
        coordinator.Online.round s b'.batch ms ⦃ r => r.1 = .Err (.Abort .OutOfTurn) ∧ r.2 = s ⦄
    else moulin_helped.coordinator.long b set ts m ⦃ r => r.1 = .Err .Task ∧ r.2 = b ⦄
  short : letI := X.ext; ∀ b l p pub terms (set ts m : Slice U8), Ready b l p pub terms → nats set.val = S.map G.point →
    ts.val.length < 256 → m.val.length < 2 ^ 59 → let ns := nats ts.val
    let l' := { l with digest := List.ofFn (X.hashOf "sign" [l.digest, counted ns, bytes m.val, [1]]), start := l.n, attempts := ns.length, fast := true }
    if (bytes m.val).take 1 ≠ [255] ∧ ns ≠ [] ∧ ns.Pairwise (· < ·) ∧ ∀ τ ∈ ns, p.image τ ≠ none then ∃ At : moulin_helped.coordinator.FourRounds → Phase G → Prop,
      moulin_helped.coordinator.FourRounds.start b set ts m ⦃ r => ∃ s request, r.1 = .Ok (s, request) ∧
        bytes request.val = encode [l.sid, counted ns, bytes m.val, [1]] ∧
        Ready r.2 l { p with image := fun τ => if τ ∈ ns then none else p.image τ } pub terms ∧
        ∃ c k, (settled X l' (fastSigning l.task l.party p ns (bytes m.val)) {}).1 = .send c k ∧ At s (.waits c k l' none {} 0) ⦄ ∧
      (∀ s x b' p' ms w, At s x → Ready b' l p' pub terms → p'.key = p.key → p'.A = p.A → p'.maskedKey = p.maskedKey → Hears l.task ms w →
        moulin_helped.coordinator.FourRounds.round s b' ms ⦃ r => ShortRound X at' At S p pub ns (bytes m.val) terms w r x ⦄) ∧
      ∀ s x b' l₂ p' pub' terms' ms, At s x → Ready b' l₂ p' pub' terms' → l₂.sid ≠ l.sid →
        moulin_helped.coordinator.FourRounds.round s b' ms ⦃ r => r.1 = .Err (.Abort .OutOfTurn) ∧ r.2 = s ⦄
    else moulin_helped.coordinator.FourRounds.start b set ts m ⦃ r => r.1 = .Err .Task ∧ r.2 = b ⦄
  /-- The complaints among the answers to a last reply, on the set S that the batch keeps. The public call of moulin-majority below it takes a set that it
  does not test, and another set than S has no claim: on a longer list a complaint against a member outside the task gives a dispute pair, which the bound on failed sets does not cover. -/
  complaints : letI := X.ext; ∀ b l p pub terms (set : Slice U8) ms w, Ready b l p pub terms → Hears l.task ms w →
    let Found (f : select.Findings) := FindingsAre at' l.task f { disputes := (ByteBlame.sortMessages l w (fun _ _ => True) S).disputes }
    moulin_helped.coordinator.Ready.complaints b ms ⦃ Found ⦄ ∧ (nats set.val = S.map G.point → coordinator.complaints b.batch.ch.group set ms ⦃ Found ⦄)
  /-- Another list than that of the task starts no phase. These batches have 2 f + 1 holders or more. On f + 1 holders the test passes each set. -/
  led : letI := X.ext; ∀ b l p pub terms (set ts m : Slice U8), Ready b l p pub terms → nats set.val ≠ S.map G.point →
    moulin_helped.coordinator.long b set ts m ⦃ r => r = (.Err .Task, b) ⦄ ∧ moulin_helped.coordinator.FourRounds.start b set ts m ⦃ r => r = (.Err .Task, b) ⦄
  /-- sign_long, help_long and sign_short refuse the coordinator's batch. -/
  unowned : letI := X.ext; ∀ b l p pub terms (x m : Slice U8), Ready b l p pub terms →
    moulin_helped.deposit.Ready.sign_long b x m ⦃ r => r = (.Err .Task, b) ⦄ ∧
    moulin_helped.deposit.Ready.help_long b x m ⦃ r => r = (.Err .Task, b) ⦄ ∧ moulin_helped.deposit.Ready.sign_short b x m ⦃ r => r = (.Err .Task, b) ⦄

/-- A batch on the public part of a sharing, whose task names its signers: the caller forms the task with committee.batch
and starts the coordinator on it. The start reads the task again from its parts, whatever its other fields hold, and keeps it for collect. The coordinator follows the steps of i, the least holder.
The start refuses a task of at most 16 parts of up to 2^20 bytes that are not those of a batch on this sharing. -/
def PreparingClaim (G : Setup) : Prop := letI := X.ext
  ∀ on view key y at' (set signers : Slice U8) (attempts slots width : Usize) (strings : Array (Array U8 64#usize) 2#usize),
  SharedIs (G := G) X on view key y → Plan.Committee G key.committee #(G.members key.committee) (G.minBatch key.committee) at' → slots.val < 2 ^ 31 →
  let z (n : ℕ) : Bytes := (strings.val[n - 1]?.map (bytes ·.val)).getD []
  let Asks (t : MoulinHelped.Task G) := ∃ K : Size, t = .batch t.parties key K ∧ t.Ok ∧ nats set.val = t.partyList.map G.point ∧
    nats signers.val = K.signers.sort (· ≤ ·) ∧ attempts.val = K.attempts ∧ slots.val = K.slots ∧ (K.slots ≠ 0 → width.val = K.holderCount)
  let batch := moulin_helped.committee.batch on set signers attempts slots width
  (∀ t i, Asks t → (t.holders.sort (· ≤ ·)).head? = some i → let parts := taskParts X y [] view t
    ∃ (At : moulin_helped.coordinator.Batching → Stand G → Prop) (Collects : _) (Ready : _), Collecting X at' t.partyList Collects Ready ∧
      Phases X at' t.partyList Ready ∧
    batch ⦃ o => ∃ task ∈ o, owned task.parts.val = parts ∧ bytes (task.parts.val.getD 6 default).val = counted (nats signers.val) ∧
      nats task.group.old.val = t.partyList.map G.point ⦄ ∧
    (∀ task : committee.Task, owned task.parts.val = parts → moulin_helped.coordinator.Batching.start on task strings ⦃ o => ∃ r ∈ o, bytes r.2.val = encode parts ∧
      ∃ k, t.plan.party t i = .send {} k ∧ At r.1 (.early k (Here.begin i t parts).l [] {}) ⦄) ∧
    (∀ s x ms w, At s x → (∀ t ∈ x.task, Hears t ms w) → moulin_helped.coordinator.Batching.round s ms ⦃ r =>
      BatchRound X at' key z At Collects t.partyList w r x ⦄) ∧
    (∀ s l h ms w, At s (.discloses l h) → Hears t ms w → moulin_helped.coordinator.Batching.identify s ms ⦃ f =>
      FindingsAre at' t f (identified X l h w) ∨ Clash X l h w ⦄) ∧
    ∀ s x ms, At s x → moulin_helped.coordinator.Batching.identify s ms ⦃ _ => True ⦄) ∧
  ((∀ t, ¬ Asks t) → batch ⦃ r => r = none ⦄) ∧
  ∀ task : committee.Task, task.parts.val.length ≤ 16 → (∀ p ∈ owned task.parts.val, p.length ≤ 2 ^ 20) →
    (∀ S K, ¬ ((Task.batch S key K : MoulinHelped.Task G).Ok ∧ encode (owned task.parts.val) = encode (taskParts X y [] view (.batch S key K : MoulinHelped.Task G)))) →
    moulin_helped.coordinator.Batching.start on task strings ⦃ r => r = none ⦄

/-! ## Key generation and resharing -/
/-- The relay follows the steps of a party that stores: before the commit point, after it, and in the round that ends it. -/
inductive Relay (G : Setup)
  | early (k : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)) (l : Link G) | late (k : Broadcast G → (Party G → Vals) → PostCommit G Unit) (l : Link G)
  | stored (l : Link G) (key : KeyInfo) | ended
/-- One round. rest gives the steps after the commit point, and y the bytes of the committee that will hold the key. -/
def RelayRound (At : σ → Relay G → Prop) (rest : Link G → PostCommit G Unit) (y : Bytes) (w : Words G)
    (r : core.result.Result (coordinator.Turn committee.Shared) Abort × σ) (x : Relay G) : Prop :=
  let stops (a : Abort) := r.1 = .Err a ∧ At r.2 .ended
  let fails (l : Link G) (c : Broadcast G) := ∃ a, Names a (.failed ({ l := l, past := [c] } : Here G).why) { host := ⟨0, 0, 0⟩ } ∧ stops a
  let sends (l : Link G) (v : ByteBlame.View G) (x : Relay G) := ∃ out, r.1 = .Ok (.Reply out) ∧ ReplyIs l.task out v ∧ At r.2 x
  let late (l : Link G) (v : ByteBlame.View G) (c : Broadcast G) (p : PostCommit G Unit) := match settled X l p {} with
    | (.send _ k, seen) => sends l v (seen.key.elim (.late k l) (.stored l)) | _ => fails l c
  let on (l : Link G) (go : ByteBlame.View G → Link G → Broadcast G → (Party G → Vals) → Prop) := match relayRound X l w with
    | .missing => stops .Missing | .misfit => stops .Inconsistent | .reply v l c lst => go v l c lst
  match x with
  | .early k l => on l fun v l c lst => match k c lst with
    | .send _ k => sends l v (.early k l) | .done _ => late l v c (rest l) | _ => fails l c
  | .late k l => on l fun v l c lst => late l v c (k c lst)
  | .stored l key => on l fun v _ _ _ => ∃ s out, r.1 = .Ok (.Done s out) ∧ ReplyIs l.task out v ∧ SharedIs (G := G) X s l.digest key y ∧ At r.2 .ended
  | .ended => stops .OutOfTurn
def Relay.task : Relay G → Option (MoulinHelped.Task G) | .early _ l | .late _ l | .stored l _ => l.task | .ended => none
/-- The relay of the task t, which follows party i from the state s on. -/
def Relays (t : MoulinHelped.Task G) (i : Party G) (parts : List Bytes) (rest : Link G → PostCommit G Unit) (y : Bytes) (s : moulin_helped.coordinator.Keying) : Prop := letI := X.ext
  ∃ (At : moulin_helped.coordinator.Keying → Relay G → Prop) (k : _), t.plan.party t i = .send {} k ∧ At s (.early k (Here.begin i t parts).l) ∧
    ∀ s x ms w, At s x → Hears t ms w → moulin_helped.coordinator.Keying.round s ms ⦃ r => RelayRound X At rest y w r x ⦄
def KeyingClaim (G : Setup) : Prop := letI := X.ext
  ∀ c ρ y, CommitteeIs (G := G) c ρ y →
  (∀ i ∈ G.members ρ, let t : MoulinHelped.Task G := .keygen ρ; let parts := taskParts X y [] [] t
    moulin_helped.coordinator.Keying.keygen c ⦃ r => ∃ s task, r = some (s, task) ∧ bytes task.val = encode parts ∧
      Relays X t i parts (fun l => keygenFinish t i (fix 64 l.sid) 0 0) y s ⦄) ∧
  ∀ on view key old (set : Slice U8), SharedIs (G := G) X on view key old → key.committee ≠ ρ →
    let Asks (S) := (Task.reshare S key ρ : MoulinHelped.Task G).Ok ∧ X.hashOf "cohort" [old] ≠ X.hashOf "cohort" [y] ∧
      nats set.val = (S.sort (· ≤ ·)).map G.point
    (∀ S, Asks S → ∀ i ∈ G.members ρ, let t : MoulinHelped.Task G := .reshare S key ρ; let parts := taskParts X old y view t
      moulin_helped.coordinator.Keying.reshare on set c ⦃ r => ∃ s task, r = some (s, task) ∧ bytes task.val = encode parts ∧
        Relays X t i parts (fun _ => resharing t i key ρ 0) y s ⦄) ∧
    ((∀ S, ¬ Asks S) → moulin_helped.coordinator.Keying.reshare on set c ⦃ r => r = none ⦄)

/-- Committees of another protocol are refused. -/
def KeyingRefuses : Prop := letI := X.ext; (∀ c, ¬ Ours c → moulin_helped.coordinator.Keying.keygen c ⦃ r => r = none ⦄) ∧
  ∀ (on : committee.Shared) set c, ¬ (Ours on.committee ∧ Ours c) → moulin_helped.coordinator.Keying.reshare on set c ⦃ r => r = none ⦄
/-- No batch is formed on a committee of another protocol. -/
def TaskRefuses : Prop := letI := X.ext; ∀ (on : committee.Shared) set signers attempts slots width, ¬ Ours on.committee →
  moulin_helped.committee.batch on set signers attempts slots width ⦃ r => r = none ⦄
/-- The bytes for a party read back as the two parts of the reply. -/
def Frames : Prop :=
  ∀ (out : wire.Reply) (j : Usize) (h : j.val < out.private.val.length), out.common.val.length < 2 ^ 32 → out.private.val[j.val].val.length < 2 ^ 60 →
    wire.Reply.to out j ⦃ r => unframe (bytes r.val) = (bytes out.common.val, bytes out.private.val[j.val].val) ⦄

def CoordinatorClaim : Prop := System.Platform.numBits = 64 → ∀ (G : Setup) (X : Tables), Laid G →
  Unfolds X G ∧ PreparingClaim X G ∧ KeyingClaim X G ∧ KeyingRefuses X ∧ TaskRefuses X ∧ Frames
end Refine.Helped.Coordinator
