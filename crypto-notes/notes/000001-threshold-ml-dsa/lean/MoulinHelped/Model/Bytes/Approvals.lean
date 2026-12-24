import MoulinHelped.Model.Bytes.Game
import MoulinHelped.Model.Claims
/-! # Approvals, disks and certificates, in front of the game on bytes

This layer holds what a host's process and disk hold: approvals of key generations, resharings and messages, and the
public report of each stored share. A host has one process, which the adversary may restart. Approvals and runs then
drop, and the disk stays. The adversary gives each approval on behalf of the operators. The layer passes a move on
only if the approvals and the disk allow it.

What gives the adversary more: tests on typed values are absent, and approvals have no
cap, so each solver writes a list of the length that the adversary names. What restricts it: a party approves a message,
or a resharing as an old party, only with a valid key file of its share (the specification asks this of new parties
alone), each write is confirmed and stays, a host runs no second process or copy, a resharing from or to a committee
outside the game does not start, and the descriptions of its two committees end in the same 64 bytes. Left out: who gives
an approval, shares of foreign origin, and running time. A withdrawal removes an approval from the list and ends no online
phase that is under way, so a message counts as approved once each honest signer was asked to open a phase on it under an
approval. The mark on a stored share, erasure and order numbers are not modelled, and no claim here supports an erasure.
In the bounds ML-KEM enters as a sum over ciphertexts and hosts, and no figure is printed. -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Approvals
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Common (Layer Nothing Gains Sends)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α β : Type}

/-- The public report of a stored share: the committee's hash, the share's name, the public key and the name of the share
that it came from. -/
structure Report where (committee name : Bytes) (rho : Shared.Gauss.Key) (t : Vec 6 Fq) (origin : Bytes)
/-- The report as bytes. -/
def Report.write (r : Report) : Bytes :=
  encode [r.committee, r.name, List.ofFn r.rho, pack [(true, 1536)] (ofQ (nth r.t)), text "moulin-h-1", r.origin]
/-- The hashes in the report have their lengths. -/
def Report.Reads (r : Report) : Prop := r.committee.length = 64 ∧ r.name.length = 64 ∧ (r.origin = [] ∨ r.origin.length = 64)
/-- One approved run at a host, toward the committee with the hash new. -/
structure Grant (G : Setup) where (host : Party G) (joins : Bool) (r : Report) (new : Bytes) (apart : Prop)
/-- A run or session as the layer follows it. -/
structure Trace (G : Setup) where
  (party : Party G) (parts : List Bytes) (r : Report) (new : Bytes) (makes joins : Bool) (n : ℕ := 0) (digest : Bytes := []) (live : Bool := true)
/-- The state of all hosts, with a log of spent approvals, approved requests and vouched reports. -/
structure Hosts (G : Setup) where
  (pk : Party G → Bytes) (committees : List (ℕ × Bytes) := []) (grants : List (Grant G) := []) (approved : List (Party G × Bytes × Bytes) := [])
  (disk : List (Party G × Report) := []) (traces : List (Trace G) := []) (spent : List (Party G × Grant G) := [])
  (opened : List (Party G × Bytes) := []) (vouched : List (Party G × Report) := []) (seen : List Bytes := [])
/-- The code of the layer: it keeps the state of the hosts, calls the game on bytes and may refuse. -/
abbrev D (G : Setup) := OptionT (StateT (Hosts G) (Prog (ByteMove G) ByteMove.Reply))
/-- Passes a move on, and refuses if f finds nothing in the reply. -/
def pass (x : ByteMove G) (f : x.Reply → Option β) : D G β := fun s => .ask x fun y => .ret (f y, s)
/-- A call of an oracle. -/
def ora (z : Ora) : D G z.Ans := pass (.ora z) some
/-- The hash under the label w. The layer notes the input. -/
def hashed (w : String) (parts : List Bytes) : D G Bytes := fun s => let x := encode (label w :: parts)
  .ask (.fn (.hash x)) fun y => .ret (some (List.ofFn y), { s with seen := x :: s.seen })
/-- The hash that names the report's key. -/
def Report.keyHash (r : Report) : D G Bytes := do
  let A ← ora (.a r.rho); let T := ofQ (nth r.t)
  hashed "key" [List.ofFn r.rho, pack [(true, 1536)] T, ← hashed "image" [pack [(true, 1536)] (ofQ (nth (A.app fun n => (T n).2)))]]
/-- The reserved message by which a key certifies a report. -/
def holding (r : Report) : D G Bytes := (255 :: ·) <$> hashed "holds" [r.write]
/-- A report with a signature on it. -/
abbrev File := Report × Sig
/-- A report with a valid signature of its own key on it. -/
def certified (f : File) : D G Bool := do
  let m ← holding f.1; let A ← ora (.a f.1.rho)
  let ok ← verify (fun y => ora (.h y)) ⟨f.1.rho, A, high f.1.t⟩ m f.2
  pure (decide (f.1.Reads ∧ ok))
/-- Refuses unless p holds. -/
def need (p : Prop) : D G Unit := if p then pure () else failure
variable (k : Kit G)
/-- The stored share under a committee's hash on the disk of host h, with its party. -/
def Hosts.read (s : Hosts G) (h : Party G) (committee : Bytes) : Option (Party G × Report) :=
  s.disk.find? fun e => k.host e.1 = h ∧ e.2.committee = committee
/-- The host's own stored share, if the report r matches it. -/
def ownRecord (h : Party G) (r : Report) : D G (Party G × Report) := do
  let some e := (← get).read k h r.committee | failure
  need (r.Reads ∧ e.2.name = r.name ∧ e.2.origin = r.origin ∧ (← e.2.keyHash) = (← r.keyHash)); pure e

/-- The operators' calls: approve a key generation, a message, a certificate or a resharing, withdraw the approval of a message or a certificate, or
restart a host. -/
inductive OperatorCall (G : Setup)
  | key (h : Party G) (committee : Bytes) | approve (h : Party G) (f : File) (m : Bytes) | vouch (h : Party G) (r : Report)
  | withdraw (h : Party G) (m : Bytes) | reshare (h : Party G) (joins : Bool) (f : File) (old new : Bytes) (runs : ℕ) | restart (h : Party G)
/-- The 32 bytes that label a committee. -/
def labelOf (d : Bytes) : Bytes := (d.drop (d.length - 96)).take 32
/-- The last 64 bytes of a committee's description. -/
def titleOf (d : Bytes) : Bytes := d.drop (d.length - 64)
/-- What each call of the operators does. An approval of a resharing is for a receiver if joins is set, and else for a
holder. -/
def OperatorCall.answer : OperatorCall G → D G Unit
  | .key h committee => do
    let y ← hashed "cohort" [committee]; need ((← get).read k h y = none)
    modify fun s => let kept := s.grants.filter fun g => ¬ (g.host = h ∧ g.r.name = [] ∧ g.new ≠ y)
      { s with grants := ⟨h, true, ⟨[], [], 0, 0, []⟩, y, True⟩ :: kept }
  | .approve h f m => do
    need (m.take 1 ≠ [255] ∧ (← certified f)); let e ← ownRecord k h f.1
    modify fun s => { s with approved := (h, e.2.name, m) :: s.approved }
  | .vouch h r => do
    let e ← ownRecord k h r; let m ← holding r
    modify fun s => { s with approved := (h, e.2.name, m) :: s.approved, vouched := (e.1, r) :: s.vouched }
  | .withdraw h m => modify fun s =>
      { s with approved := s.approved.filter fun x => ¬ (x.1 = h ∧ (x.2.2 = m ∨ m = [255] ∧ x.2.2.take 1 = m)) }
  | .reshare h joins f old new runs => do
    let y ← hashed "cohort" [new]
    need ((← certified f) ∧ f.1.committee = (← hashed "cohort" [old]) ∧ titleOf old = titleOf new)
    let r ← if joins then do
        let s ← get; need (s.read k h y = none)
        if let some g := s.grants.find? fun g => g.host = h ∧ g.joins ∧ g.r.name = f.1.name ∧ g.new = y then
          need (g.r.committee = f.1.committee ∧ (← g.r.keyHash) = (← f.1.keyHash))
        pure f.1
      else (·.2) <$> ownRecord k h f.1
    modify fun s => { s with grants := .replicate runs ⟨h, joins, r, y, labelOf old ≠ labelOf new⟩ ++ s.grants }
  | .restart h => modify fun s => { s with
      grants := s.grants.filter (·.host ≠ h), approved := s.approved.filter (·.1 ≠ h)
      traces := s.traces.map fun τ => { τ with live := τ.live && k.host τ.party ≠ h } }

/-- A start needs an approval, or a stored share for a batch. -/
def starting (j : Party G) (data : Bytes) : D G Bytes := do
  let s ← get; let h := k.host j
  let some parts@(_ :: [kind] :: _ :: committee :: _ :: name :: more) := decodeParts data | failure
  let new := if kind = 3 then more.headD [] else committee
  let batch := kind = 2 ∨ kind = 4
  let joins := decide (¬ batch ∧ (G.committee j, new) ∈ s.committees)
  let g := if batch then none else s.grants.find? fun g => g.host = h ∧ g.joins = joins ∧ g.r.name = name ∧ g.new = new
  need (batch ∨ ∃ x ∈ g, x.apart)
  let some r := if joins then g.map (·.r) else ((s.read k h committee).filter (·.1 = j)).map (·.2) | failure
  if kind ≠ 1 then need (r.committee = committee ∧ r.name = name ∧ more.getLast? = some (← r.keyHash))
  let y ← pass (.start j data) id
  modify fun s => { s with
    grants := g.elim s.grants s.grants.erase, spent := g.toList.map (j, ·) ++ s.spent
    traces := s.traces ++ [{ party := j, parts := parts, r := r, new := new, makes := kind = 1, joins := joins }] }
  pure y
/-- The coefficients that the list in a reply of a key generation gives. -/
def Trace.fitted (τ : Trace G) (common private' : Bytes) : ℕ → Vals := let t : Task G := .keygen (G.committee τ.party)
  let l : Link G := { party := τ.party, task := t, parts := [], runBelow := .inl 0, first := 0, keys := 0, n := τ.n }
  ((l.cut common private').bind fun x => fit G.point t.parties t.f (l.common x { pk := fun _ => [] } 0 common).list).getD 0
/-- A reply. A host stores at most one share for each committee. -/
def respond (c : ℕ) (common private' : Bytes) : D G Bytes := do
  let s ← get
  let some τ := s.traces[c]? | failure
  need τ.live
  let stores := τ.joins ∧ τ.n = if τ.makes then 30 else 7
  if stores ∧ s.read k (k.host τ.party) τ.new ≠ none then
    set { s with traces := s.traces.set c { τ with live := false } }; failure
  let d ← if τ.n = 0 then hashed "rid" (τ.parts ++ pieces (.replicate (common.length / 64) 64) common) else pure τ.digest
  let dg ← hashed "view" [d, common]
  let x := τ.fitted common private'; let w := G.f (G.committee τ.party) + 1
  let r := if τ.makes ∧ τ.n = 24 then { τ.r with rho := rhoOf fun l => (x 0 l).1 }
    else if τ.makes ∧ τ.n = 26 then { τ.r with t := Moulin.Proof.reduced fun c => (x (c % w) (c / w)).1 } else τ.r
  modify fun s => { s with traces := s.traces.set c { τ with r := r, n := τ.n + 1, digest := dg } }
  let y ← pass (.reply c common private') id
  if stores ∧ 1 < y.length then
    let _ ← r.keyHash
    modify fun s => { s with disk := (τ.party, ⟨τ.new, dg, r.rho, r.t, r.name⟩) :: s.disk }
  pure y
/-- The tests on approvals and on the disk for each move, and what the layer then notes. -/
def act : ByteMove G → D G Bytes
  | .committee ρ data => do
    let y ← pass (.committee ρ data) id; let x ← hashed "cohort" [data]
    modify fun s => { s with committees := (ρ, x) :: s.committees }; pure y
  | .start j data => starting k j data
  | .reply c common private' => respond k c common private'
  | .abort c => do need (∃ τ ∈ (← get).traces[c]?, τ.live); pass (.abort c) id
  | .sign c data => do
    let s ← get
    let (some τ, some [_, _, m, _]) := (s.traces[c]?, decodeParts data) | failure
    let keeps := .ofNat 256 (G.point τ.party) ∈ (τ.parts.getD 6 []).tail
    need (τ.live ∧ ¬ τ.joins ∧ (keeps → (k.host τ.party, τ.r.name, m) ∈ s.approved))
    if keeps then set { s with opened := (τ.party, m) :: s.opened }
    let y ← pass (.sign c data) id
    modify fun s => { s with traces := s.traces ++ [τ] }; pure y
  | _ => failure
/-- A call of the operators, or a move on bytes. -/
abbrev Call (G : Setup) := OperatorCall G ⊕ ByteMove G
/-- Consent or refusal, or the reply to the move. -/
abbrev Reply : Call G → Type := Two (fun _ => Option Unit) ByteMove.Reply
/-- The layer's answer to each call. Moves that need no approval are passed on. -/
def answer : (x : Call G) → Hosts G → Prog (ByteMove G) ByteMove.Reply (Reply x × Hosts G)
  | .inl w, s => w.answer k s
  | .inr x@(.committee ..), s | .inr x@(.start ..), s | .inr x@(.reply ..), s | .inr x@(.abort _), s | .inr x@(.sign ..), s => act k x s
  | .inr x, s => (·, s) <$> call x
/-- The adversary's output, the outcome of a user's test on it, the win that goes to the solvers, and the layer's state. -/
abbrev LayerOutput (G : Setup) (α : Type) := α × (Bool × Win) × Hosts G
/-- The layer of approvals. -/
def approvalLayer (out : α → D G (Bool × Win)) :
    Layer (Party G → Bytes) (Reply (G := G)) α (Party G → Bytes) (ByteMove.Reply (G := G)) (LayerOutput G α) where
  σ := Hosts G
  Z := Empty
  V := Nothing
  ν e := e.elim
  first pk := pure (pk, { pk := pk })
  host x s := (answer k x s).via fun y => .ask (.inl y) .ret
  last a s := ((fun r => (a, r.1.getD (false, .shareModQ 0 0), r.2)) <$> out a s).via fun y => .ask (.inl y) .ret

/-- The oracle calls. -/
def isOra : Call G → Bool := Sum.elim (fun _ => false) ByteMove.isOra
/-- The event has a probability near x, plus one search for a collision of the hash, in the sense of Close, which adds the terms of ML-KEM and of the hashes. This holds for stated gains, for
programs with n calls and for quantum adversaries. The term x reads the gains, the messages and the win of the
adversary behind the layer. -/
def Rare (out : α → D G (Bool × Win)) (last : LayerOutput G α → State G → X Bool) (x : Gains → ℕ → ByteAdversary G Win → ℝ) : Prop :=
  let claim (v : Gains) (M : ℕ) (A : (Party G → Bytes) → Prog (Call G) Reply α) :=
    let B := (approvalLayer k out).run A; let w := v.under id (2 ^ 5 * (M + 2))
    Close (k := k) last w (M + 2) B (x w (M + 2) (fun i => (·.2.1.2) <$> B i) + w.collide 2 (calls (M + 2)) (1 / 2 ^ 512))
  (∀ A v M, v.Bounds isOra A → Sends isOra A M → claim v M A) ∧
  (∀ A n M, (∀ i, Law.Calls isOra (A i) n) → Sends isOra A M → claim (Gains.counted n) M A) ∧
  ∀ (A : Quantum.Attacker (Party G → Bytes) (Call G) Reply α) n d h M,
    A.Caps isOra 1 n d h → Sends isOra A.shadow M → claim (Gains.quantum n d h) M A.shadow
/-- The bound on a forgery for a message that was not signed. -/
def forging (a : ℝ) (v : Gains) (M : ℕ) (A : ByteAdversary G Win) : ℝ :=
  let u := ((v.under (2 * ·) (2 ^ 3 * (M + 2))).under id 0).under (max · 1) 0; let N := 2 ^ 30 * (M + 2) + 2
  checkError G + samplerFactor G * Reduction.bound G.caps Chain.law21 a (u.under id (1024 * N)) (32 * N) ((simulator G).run (reduced (k := k) A)) +
    u.collide 1 (1024 * N) (1 / 2 ^ 512)
/-- An event on the last state, as a verdict. -/
def event (p : LayerOutput G α → State G → Prop) (o : LayerOutput G α) (s : State G) : X Bool := pure (decide (p o s))
/-- Party j stored a share of key number of, which stands on its disk with the report r. -/
def OnDisk (d : Hosts G) (s : State G) (j : Party G) (of : ℕ) (r : Report) : Prop := (j, r) ∈ d.disk ∧ (G.committee j, r.committee) ∈ d.committees ∧
  ∃ y ∈ s.stored, y.1 = j ∧ y.2.1.keyNo = of ∧ y.2.1.rho = r.rho ∧ y.2.1.t = r.t
/-- A party stores at most one share, and the disks hold reports of the stored shares and no others. A report is matched
here by its committee and public key; the folder Approvals adds which reports share a name, and that the origin
names the share read. -/
def OneShareEach : Prop := ∀ (G : Setup) (k : Kit G), k.Ok → Rare k (fun _ : Unit => pure (true, .shareModQ 0 0)) (event fun o s => let d := o.2.2
  ¬ ((s.stored.map (·.1)).Nodup ∧ d.disk.map (·.1) = s.stored.map (·.1) ∧ ∀ e ∈ d.disk, ∃ of, OnDisk d s e.1 of e.2)) fun _ _ _ => 0
/-- A valid signature on a message that some honest signer of each session on it did not approve. -/
def unapproved (o : LayerOutput G (ℕ × Bytes × Sig)) (s : State G) : X Bool := s.stored[o.1.1]?.elim (pure false) fun (_, key, _) => do
  let ok ← verify hash (key.pk (← call (Ora.a key.rho))) o.1.2.1 o.1.2.2
  pure (decide (ok ∧ ∀ y ∈ s.sessions, y.1 = key.keyNo → y.2.2.1 = o.1.2.1 → ∃ j ∈ y.2.1.task.signers \ G.corrupt, (j, o.1.2.1) ∉ o.2.2.opened))
/-- The event is bounded by forging in the sense of Close, which adds the terms of ML-KEM and of the hashes, for all setups and all orders up to 2^16. -/
def Bounded (out : (G : Setup) → α → D G (Bool × Win)) (last : (G : Setup) → LayerOutput G α → State G → X Bool) : Prop :=
  ∀ (G : Setup) (k : Kit G) (a : ℝ), k.Ok → 1 < a → a ≤ 2 ^ 16 → Rare k (out G) (last G) (forging k a)
/-- Unforgeability against approvals. -/
def Approved : Prop := Bounded (fun _ o => pure (true, .forged o.1 o.2.1 o.2.2)) fun _ => unapproved
/-- No honest party commits in a key generation or resharing unless each honest party of the run has spent an approval
toward that committee, in a resharing under one common name. This claim does not count approvals against runs; the
folder Approvals does, in Statement/Given. -/
def Granted : Prop := ∀ (G : Setup) (k : Kit G), k.Ok → Rare k (fun _ : Unit => pure (true, .shareModQ 0 0)) (event fun o s => let d := o.2.2
  ∃ a ∈ s.runs, match a.transcript.task with
    | .keygen ρ => ∃ j ∈ G.members ρ \ G.corrupt, ∀ g ∈ d.spent, ¬ (g.1 = j ∧ g.2.r.name = [] ∧ (ρ, g.2.new) ∈ d.committees)
    | .reshare S key ρ => ∀ name, ∃ j ∈ (S ∪ G.members ρ) \ G.corrupt, ∀ g ∈ d.spent, ¬ (g.1 = j ∧ g.2.r.name = name ∧ (g.2.joins ↔ j ∉ S) ∧
        (ρ, g.2.new) ∈ d.committees ∧ (key.committee, g.2.r.committee) ∈ d.committees ∧ g.2.r.rho = key.rho ∧ g.2.r.t = key.t)
    | _ => False) fun _ _ _ => 0
/-- A certified report under an honest key was vouched for by one holder of that key. -/
def Certified : Prop := Bounded (fun _ (o : ℕ × File) => do pure (← certified o.2, .forged o.1 (← holding o.2.1) o.2.2)) fun _ =>
  event fun o s => let r := o.1.2.1; o.2.1.1 ∧ ∃ y ∈ s.stored[o.1.1]?, y.2.1.rho = r.rho ∧ high y.2.1.t = high r.t ∧
    ∀ e ∈ o.2.2.vouched, ¬ (e.2 = r ∧ OnDisk o.2.2 s e.1 y.2.1.keyNo r)
/-- A certified report that names an honest party's share as its origin and has its key stands on the disk of some party
that stored a share of that key. -/
def Trusted : Prop := Bounded (fun _ (o : ℕ × Report × File) => do
    let ok := (← certified o.2.2) ∧ o.2.2.1.origin = o.2.1.name ∧ (← o.2.2.1.keyHash) = (← o.2.1.keyHash)
    pure (decide ok, .forged o.1 (← holding o.2.2.1) o.2.2.2)) fun _ =>
  event fun o s => o.2.1.1 ∧ ∃ y ∈ s.stored[o.1.1]?, OnDisk o.2.2 s y.1 y.2.1.keyNo o.1.2.1 ∧ ∀ j, ¬ OnDisk o.2.2 s j y.2.1.keyNo o.1.2.2.1
/-- The five claims on approvals, disks and certificates. -/
def Claims : Prop := OneShareEach ∧ Approved ∧ Granted ∧ Certified ∧ Trusted
end MoulinHelped.Approvals
