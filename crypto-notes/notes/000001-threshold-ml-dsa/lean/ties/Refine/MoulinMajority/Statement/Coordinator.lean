import Refine.MoulinCore.Statement.Readings.Fields
import Refine.MoulinMajority.Statement.CoordinatorRounds
import Refine.MoulinMajority.Statement.Findings
import Refine.MoulinMajority.Statement.Sessions
import Refine.MoulinMajority.Statement.Values
import Rust.MoulinMajority.Funs
open Common MoulinMajority
/-! # The calls of the coordinator

Each call of the coordinator's code computes one of its rounds on every list of messages that comes in: the bytes of the
reply, the findings, the request to disclose, the ready batch and the signatures. Three events lie outside the game. The starts of phases in this file refuse a
message that starts with 255. If the
draw of the audit finds no byte, the code asks for disclosures. A replay compares digests, so its findings are those of
the game up to a collision (Clash). -/
noncomputable section
namespace Refine.Moulin.Coordinator
open Rust hiding le
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP moulin_core moulin_majority
open Refine.Moulin
variable {G : Setup} {σ : Type} (X : Tables)

abbrev Messages := Slice (Option (alloc.vec.Vec U8))
/-- The messages stand by place, and w gives them by party. A missing place is silence. -/
def Hears (t : MoulinMajority.Task G) (ms : Messages) (w : Words G) : Prop :=
  ∀ j ∈ t.partyList ++ t.receiverList, w j = (ms.val[(t.partyList ++ t.receiverList).idxOf j]?).join.map (bytes ·.val)
def ReplyIs (t : MoulinMajority.Task G) (out : wire.Reply) (v : ByteBlame.View G) : Prop :=
  bytes out.common.val = v.common ∧ out.private.val.map (bytes ·.val) = (t.partyList ++ t.receiverList).map v.own
/-- The findings f are y, where at names the party at each index and a misfit lies on the parties of t. -/
def FindingsAre (at' : ℕ → Party G) (t : MoulinMajority.Task G) (f : select.Findings) (y : Finding G) : Prop :=
  ∃ S, nats S = t.partyList.map G.point ∧ Plan.Stands t.committee at' #(G.members t.committee) S f y

/-! ## A batch -/
/-- Where the coordinator stands: before the commit point, after it, before disclosures, or at the end. -/
inductive Stand (G : Setup)
  | early (k : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)) (l : Link G) (h : ByteBlame.RoundLog G) (r : Broadcast G)
  | late (s : Outgoing G OutputShares) (k : Broadcast G → (Party G → Vals) → PostCommit G ReadyBatch) (l : Link G) (due : Option Vals) (pub : ℕ → Vec 5 Fq)
  | discloses (l : Link G) (h : ByteBlame.RoundLog G) | ended
section
variable (at' : ℕ → Party G) (key : KeyInfo) (z : ℕ → Bytes) (At : σ → Stand G → Prop) (Ready : sign.Batch → Link G → ReadyBatch → (ℕ → Vec 5 Fq) → Prop)
abbrev Turned (σ τ : Type) := core.result.Result (coordinator.Turn τ) coordinator.Failure × σ
def Finds {τ S : Type} (At : σ → S → Prop) (ended : S) (t : MoulinMajority.Task G) (y : Finding G) (r : Turned σ τ) : Prop :=
  ∃ f, r.1 = .Err (.Found f) ∧ FindingsAre at' t f y ∧ At r.2 ended
def Replies {τ S : Type} (At : σ → S → Prop) (t : MoulinMajority.Task G) (v : ByteBlame.View G) (s : S) (r : Turned σ τ) : Prop :=
  ∃ out, r.1 = .Ok (.Reply out) ∧ ReplyIs t out v ∧ At r.2 s
/-- The reply v to the parties of t has been formed, and the steps after the commit point go on as p on the link l. -/
def GoesLate (t : MoulinMajority.Task G) (v : ByteBlame.View G) (p : PostCommit G ReadyBatch) (l : Link G) (due : Option Vals) (pub : ℕ → Vec 5 Fq)
    (r : Turned σ sign.Batch) : Prop := match (settled X l p {}).1 with
  | .send s k => Replies At t v (.late s k l due pub) r
  | .done pool => ∃ b out, r.1 = .Ok (.Done b out) ∧ ReplyIs t out v ∧ Ready b l pool pub ∧ At r.2 .ended
  | _ => False
/-- One round of a batch on the words w. z gives the strings of rounds 2 and 3, and S the parties of the batch. -/
def BatchRound (S : List (Party G)) (w : Words G) (r : Turned σ sign.Batch) : Stand G → Prop
  | .early k l h c => if (formal l w).Nonempty then Finds at' At .ended l.task (formal l w) r else
    match earlyRound X key l h c (z l.n) (cutAll l w) with
    | .found y => Finds at' At .ended l.task y r
    | .disclose l h => r.1 = .Err .Disclose ∧ At r.2 (.discloses l h)
    | .reply v l' h c a => if l.n = 2 ∧ ¬ Served a l.task.audits l.task.candidates 0 then r.1 = .Err .Disclose ∧ At r.2 (.discloses l' h) else
      match k c c.list with
      | .send _ k => Replies At l.task v (.early k l' h c) r
      | .done κ => GoesLate X At Ready l.task v (openMaskedKey l.task.afterCommit l.party key (h[if l.task.slots = 0 then 3 else 6]?.elim 0 (·.2.2.2.word)) κ.revealed)
          (if l.task.slots = 0 then l' else { l' with task := l.task.afterCommit, n := 17 }) none (known l.task h κ) r
      | _ => r.1 = .Err .Disclose ∧ At r.2 (.discloses l' h)
  | .late s k l due pub => if (formal l w S).Nonempty then Finds at' At .ended l.task (formal l w S) r else
    match lateRound X l s due (cutAll l w) with
    | .found y => Finds at' At .ended l.task y r
    | .reply v l' c lst _ due => GoesLate X At Ready l.task v (k c lst) l' due pub r
    | .opened _ => False
  | s => r.1 = .Err (.Abort .OutOfTurn) ∧ At r.2 s
def Stand.task : Stand G → Option (MoulinMajority.Task G) | .early _ l .. | .late _ _ l .. | .discloses l _ => l.task | .ended => none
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
/-- The online phases on the coordinator's ready batches, whose tasks had the parties S. The caller gives S as the set, and no claim covers another set. -/
structure Phases (at' : ℕ → Party G) (S : List (Party G)) (Ready : sign.Batch → Link G → ReadyBatch → (ℕ → Vec 5 Fq) → Prop) : Prop where
  left : letI := X.ext; ∀ b l p pub, Ready b l p pub → sign.Batch.left b ⦃ r => nats r.val = (List.range l.task.attempts).filter (p.image · ≠ none) ⦄
  phase : letI := X.ext; ∀ b l p pub (set ts m : Slice U8), Ready b l p pub → nats set.val = S.map G.point → ts.val.length < 256 →
    m.val.length < 2 ^ 59 → let ns := nats ts.val
    let l' := { l with digest := List.ofFn (X.hashOf "sign" [l.digest, counted ns, bytes m.val]), start := l.n, attempts := ns.length }
    if (bytes m.val).take 1 ≠ [255] ∧ ns ≠ [] ∧ ns.Pairwise (· < ·) ∧ ∀ τ ∈ ns, p.image τ ≠ none then ∃ At : coordinator.Online → Phase G → Prop,
      coordinator.Online.start b set ts m ⦃ r => ∃ s request, r.1 = .Ok (s, request) ∧ bytes request.val = encode [l.sid, counted ns, bytes m.val] ∧
        Ready r.2 l { p with image := fun τ => if τ ∈ ns then none else p.image τ } pub ∧
        ∃ c k, (settled X l' (signing l.task l.party p ns (bytes m.val)) {}).1 = .send c k ∧ At s (.waits c k l' none {} 0) ⦄ ∧
      (∀ s x b' p' ms w, At s x → Ready b' l p' pub → p'.key = p.key → p'.A = p.A → p'.maskedKey = p.maskedKey → Hears l.task ms w →
        coordinator.Online.round s b' ms ⦃ r => PhaseRound X at' At S p pub ns (bytes m.val) w r x ⦄) ∧
      ∀ s x b' l' p' pub' ms, At s x → Ready b' l' p' pub' → l'.sid ≠ l.sid →
        coordinator.Online.round s b' ms ⦃ r => r = (.Err (.Abort .OutOfTurn), s) ⦄
    else coordinator.Online.start b set ts m ⦃ r => r = (.Err .Task, b) ⦄
  /-- The complaints among the answers to a last reply. -/
  complaints : letI := X.ext; ∀ b l p pub (set : Slice U8) ms w, Ready b l p pub → nats set.val = S.map G.point → Hears l.task ms w →
    coordinator.complaints b.ch.group set ms ⦃ f => FindingsAre at' l.task f { disputes := (ByteBlame.sortMessages l w (fun _ _ => True) S).disputes } ⦄

/-- A batch on the public part of a sharing. The coordinator follows the steps of i, the least party of the set. -/
def PreparingClaim (G : Setup) : Prop := letI := X.ext
  ∀ on view key y at' (set : Slice U8) (size : Array Usize 3#usize) (strings : Array (Array U8 64#usize) 2#usize),
  SharedIs (G := G) X on view key y → Plan.Committee G key.committee #(G.members key.committee) (G.threshold key.committee) at' → (nats size.val).getD 1 0 < 2 ^ 31 →
  let z (n : ℕ) : Bytes := (strings.val[n - 1]?.map (bytes ·.val)).getD []
  let Asks (t : MoulinMajority.Task G) := ∃ K : Size, t = .batch t.parties key K ∧ t.Ok ∧ nats set.val = t.partyList.map G.point ∧
    (nats size.val = [K.attempts, K.slots, K.signerCount] ∨ K.slots = 0 ∧ (nats size.val).take 2 = [K.attempts, 0])
  (∀ t i, Asks t → t.partyList.head? = some i → let parts := taskParts X y [] view t
    ∃ (At : coordinator.Preparing prepare.Either → Stand G → Prop) (Ready : _), Phases X at' t.partyList Ready ∧
    coordinator.PreparingEither.start on set size strings ⦃ r => ∃ s task k, r = some (s, task) ∧ bytes task.val = encode parts ∧
      t.plan.party t i = .send {} k ∧ At s (.early k (Here.begin i t parts).l [] {}) ⦄ ∧
    (∀ s x ms w, At s x → (∀ t ∈ x.task, Hears t ms w) → coordinator.Preparing.round prepare.Either.Insts.Moulin_majorityPrepareProgram s ms ⦃ r =>
      BatchRound X at' key z At Ready t.partyList w r x ⦄) ∧
    (∀ s l h ms w, At s (.discloses l h) → Hears t ms w → identify.Preparing.identify prepare.Either.Insts.Moulin_majorityPrepareProgram s ms ⦃ f =>
      FindingsAre at' t f (identified X l h w) ∨ Clash X l h w ⦄) ∧
    ∀ s x ms, At s x → identify.Preparing.identify prepare.Either.Insts.Moulin_majorityPrepareProgram s ms ⦃ _ => True ⦄) ∧
  ((∀ t, ¬ Asks t) → coordinator.PreparingEither.start on set size strings ⦃ r => r = none ⦄)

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
def Relay.task : Relay G → Option (MoulinMajority.Task G) | .early _ l | .late _ l | .stored l _ => l.task | .ended => none
/-- The relay of the task t, which follows party i from the state s on. -/
def Relays (t : MoulinMajority.Task G) (i : Party G) (parts : List Bytes) (rest : Link G → PostCommit G Unit) (y : Bytes) (s : coordinator.Keying) : Prop := letI := X.ext
  ∃ (At : coordinator.Keying → Relay G → Prop) (k : _), t.plan.party t i = .send {} k ∧ At s (.early k (Here.begin i t parts).l) ∧
    ∀ s x ms w, At s x → Hears t ms w → coordinator.Keying.round s ms ⦃ r => RelayRound X At rest y w r x ⦄
def KeyingClaim (G : Setup) : Prop := letI := X.ext
  ∀ c ρ y, CommitteeIs (G := G) c ρ y →
  (∀ i ∈ G.members ρ, let t : MoulinMajority.Task G := .keygen ρ; let parts := taskParts X y [] [] t
    coordinator.Keying.keygen c ⦃ r => bytes r.2.val = encode parts ∧ Relays X t i parts (fun l => keygenFinish t i (fix 64 l.sid) 0 0) y r.1 ⦄) ∧
  ∀ on view key old (set : Slice U8), SharedIs (G := G) X on view key old → key.committee ≠ ρ →
    let Asks (S) := (Task.reshare S key ρ : MoulinMajority.Task G).Ok ∧ X.hashOf "cohort" [old] ≠ X.hashOf "cohort" [y] ∧
      nats set.val = (S.sort (· ≤ ·)).map G.point
    (∀ S, Asks S → ∀ i ∈ G.members ρ, let t : MoulinMajority.Task G := .reshare S key ρ; let parts := taskParts X old y view t
      coordinator.Keying.reshare on set c ⦃ r => ∃ s task, r = some (s, task) ∧ bytes task.val = encode parts ∧
        Relays X t i parts (fun _ => resharing t i key ρ 0) y s ⦄) ∧
    ((∀ S, ¬ Asks S) → coordinator.Keying.reshare on set c ⦃ r => r = none ⦄)

/-- The bytes for a party read back as the two parts of the reply. -/
def Frames : Prop :=
  ∀ (out : wire.Reply) (j : Usize) (h : j.val < out.private.val.length), out.common.val.length < 2 ^ 32 → out.private.val[j.val].val.length < 2 ^ 60 →
    wire.Reply.to out j ⦃ r => unframe (bytes r.val) = (bytes out.common.val, bytes out.private.val[j.val].val) ⦄

def CoordinatorClaim : Prop := System.Platform.numBits = 64 → ∀ (G : Setup) (X : Tables), Laid G →
  Unfolds X G ∧ PreparingClaim X G ∧ KeyingClaim X G ∧ Frames
end Refine.Moulin.Coordinator
