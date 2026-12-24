import ExactSeeds.Statement.Schedule
/-! # The parties over the ideal engine

`N` holders share a key of ML-DSA-65. The adversary corrupts a set `C` of at most `f` of them at the start, and runs the coordinator and
the network. The engine is ideal. One functionality makes batches: it draws parts of nonces, slots and gates once all honest
preparers have joined, tells each of them pass or fail, and shows all that a batch makes if the adversary spoils it before
the first pass. A second functionality runs the steps after the message on values. A place runs when its honest senders
have sent on one request and one view. The adversary names an error at Fetch and the reply to each place that opens, also
before it has run. A check passes only if all honest online parties have sent their Verdict on one view and the rows under
it hold no error and no false reply. Shares, pads and seeds lie inside the engine and do not appear here.

Each honest party keeps the state of its items, and applies the rules of the design: one run for an attempt, a kept part spent
as Fetch and Shift start on it, a gate spent with the Verdict before Low, and carried parts locked as it joins a batch.

**Where the model gives the adversary more than the design does.** Top shows whole once its attempt is settled, and Low, Band
and Release show whole once one honest party has sent them, which covers panels and packed places. Only under the late mark of
gates does Low show place by place, as its senders allow. Errors at Fetch enter
Shift in all schedules, and every long run may stop between its last Mark and its Verdict. Parts may be made ahead under
every profile. An attempt with a mark on its low part frees its kept part at once. A party keeps a round of approval that it has
passed until it restarts. The adversary may make a party close a run or a ready
attempt, drop a free item, fail a batch or restart. This covers timeouts, parts and attempts that give no output, and a kept
part whose attempt a party closes as it joins.

**Where it fixes an order.** The adversary reads the places of an attempt in their order, and reads the places under a check
before it lets the check pass. It reads no place of an attempt after a later batch that carries its kept part has gone on.
All places that ever run have run by then. Fetch and Shift count as one step of a party, since Fetch shows nothing.

**Further ideal steps.** The round of approval is ideal: a test passes only if all honest approvers have started this request. A
request holds the message itself, so helpers that see only `μ` and a digest are covered up to a collision of the digest. The
adversary names its values for a batch as it goes on, and may wait with this until the first pass or the spoil, since nothing
shows before. Replies and errors must be 0 beyond the slots for a check to pass. Under a fixed online set with no round of approval a message counts as
signed once all honest approvers have started one request for it that names an attempt not yet settled, also if a design lets all online parties send Top.

**What is ideal, with no error.** A check never passes on a false row, and its levels and opening show nothing. Messages on two
requests or views show nothing. Join, Verdict and the round of approval read the state of all honest parties. Memory is never
copied or rolled back. The terms that pay for these steps are outside the claims: the error of the engine, the terms for pair
keys and seeds (ML-KEM and a PRF), `2^-256` for each tested sum of approvals, and the terms for streams from AES. By `proofs/yedoma.md` these are larger than
the terms of the claims: about `2^-121` for the engine at `2^128` calls of its oracle, and `2^-36` to `2^-33` for streams
from AES at `2^64` signatures.

**Finite replies.** Replies, errors and named summands are functions on the natural numbers here, and the host tests them
whole. A real run reads them on finitely many attempts, gates, slots and entries, and they are 0 elsewhere. A test over all
numbers carries no cost in this model, so a reading of the reductions as cheap is for forgers that send such finite tables.

`Statement.Completes` is about honest runs, and `Statement.Approvals` ties signed messages to approvals. The game is for one key with the standard's distribution, which all honest holders have stored. `Statement.Keys` treats many
runs of key generation. -/
noncomputable section
namespace ExactSeeds.Protocol
open Classical Finset Function Common

variable {N : ℕ}
/-- The state of an item at a party. An item that is spent, dropped or was never held is `gone`. A gate is `locked` to the
index of a run, and a part to the index of a batch. -/
inductive Hold | gone | free | locked (n : ℕ) | bound (a : Name)
/-- The three kinds of item. -/
inductive Item | kept | fresh | gate
  deriving DecidableEq
/-- A run at a party: the request, whether it has passed on to Top, its view, and whether it goes on. -/
structure Run (N : ℕ) where (req : RunReq N) (sent : Bool) (view : List Reply) (live : Bool)
/-- The memory of an honest party: the messages that its application approves, the rounds of approval that it has passed,
its items and ready attempts, the batches that it has joined (`true` while it waits for the verdict), and its runs. The record of
joined batches outlives a restart. It stands for the fresh salt that a party brings to each Join, which keeps it from passing one
batch twice. -/
structure Local (N : ℕ) where
  (approves : List Bytes) (tokens : List (Bytes × Finset (Fin N) × Finset (Fin N))) (hold : Item → Name → Hold)
  (ready : Name → Bool) (joined : ℕ → Option Bool) (runs : List (Run N))
structure Batch (N : ℕ) where (req : BatchReq N) (going spoiled passed : Bool)
/-- A value that a place has shown. -/
inductive Val | shifts (v : PerSlot Fp) | marks (φ : PerSlot (ZMod 2)) | residues (x : Vec 6 Fq)
/-- The state of the game: batches, the count of attempts of batches that went on, the newest such attempt on each kept part, the parties, the message on which each
attempt settled first, the errors named at Fetch, what places have shown (by request, view and position), the signed
messages, the signatures for which an honest party has sent Release, and the state behind the values. -/
structure State (N : ℕ) (τ : Type) where
  (batches : List (Batch N)) (count : ℕ) (owner : Name → Option Name) (party : Fin N → Local N) (settled : Name → Option Bytes)
  (errors : Name → Bool → Option (PerSlot (ℕ → Fp))) (seen : List (RunReq N × List Reply × ℕ × Val))
  (signed : List Bytes) (given : List (Bytes × Sig)) (values : τ)
def State.start {τ : Type} (x : τ) : State N τ :=
  ⟨[], 0, fun _ => none, fun _ => ⟨[], [], fun _ _ => .gone, fun _ => false, fun _ => none, []⟩, fun _ => none, fun _ _ => none, [], [], [], x⟩

/-- What the adversary asks. Batches are counted from 0 in the order of their names, and runs for each party. -/
inductive Ask (N : ℕ) (ρ : Rule)
  | approve (i : Fin N) (msg : Bytes)
  | name (r : BatchReq N)
  | join (i : Fin N) (b : ℕ)
  | go (b : ℕ) (z : ρ.Z) (named : ℕ → Vec 6 ℤ)
  | spoil (b : ℕ)
  | verdict (i : Fin N) (b : ℕ) (pass : Bool)
  | start (i : Fin N) (r : RunReq N)
  | approved (i : Fin N) (n : ℕ)
  | top (a : Name)
  | look (r : RunReq N) (v : List Reply) (a : ℕ) (errors : PerSlot (ℕ → Fp))
  | reply (i : Fin N) (n : ℕ) (x : Reply)
  | closeRun (i : Fin N) (n : ℕ)
  | closeAttempt (i : Fin N) (a : Name)
  | drop (i : Fin N) (k : Item) (x : Name)
  | restart (i : Fin N)
/-- What an ask shows. -/
inductive Answer (ρ : Rule)
  | refused | done | spoils (x : Option ρ.Spoils) | tops (w1 : Tops) | value (x : Val) | response (z : Vec 5 Fq)

/-! ## The rules of a party -/

section Rules
variable (Γ : Profile) {τ : Type}
/-- The parts of one kind that the attempts of a batch name. -/
def partsOf (r : BatchReq N) : Item → List Name
  | .kept => r.attempts.map Prod.fst | .fresh => r.attempts.map Prod.snd | .gate => []
/-- The number of new items of a kind. -/
def newOf (r : BatchReq N) : Item → ℕ | .kept => r.kept | .fresh => r.fresh | .gate => r.gates
/-- The batch that made `x` has these preparers and this online set. -/
def State.From (st : State N τ) (x : Name) (prep : Finset (Fin N)) (online : Option (Finset (Fin N))) : Prop :=
  ∃ B ∈ st.batches[x.1]?, B.req.prep = prep ∧ B.req.online = online
/-- Party `i` joins batch `b` on the request `r` only if it fits the profile, names each part once, and carries only parts that the
party holds as free, from batches with the same preparers and online set. -/
def MayJoin (st : State Γ.N τ) (i : Fin Γ.N) (b : ℕ) (r : BatchReq Γ.N) : Prop :=
  i ∈ r.prep ∧ #r.prep = Γ.M ∧ (st.party i).joined b = none ∧
  (if Γ.fixed then ∃ O ∈ r.online, O ⊆ r.prep ∧ #O = Γ.T else r.online = none) ∧
  ∀ k, (partsOf r k).Nodup ∧ ∀ x ∈ partsOf r k,
    if x.1 = b then x.2 < newOf r k else (st.party i).hold k x = .free ∧ st.From x r.prep r.online
/-- The pass of batch `b` binds each part to its attempt, makes the attempts ready, and frees new gates and parts made ahead.
A failure drops the parts that are locked to it. -/
def Local.verdict (p : Local N) (b : ℕ) (r : BatchReq N) (pass : Bool) : Local N :=
  { p with
    joined := update p.joined b (some false)
    ready := fun a => if pass ∧ a.1 = b ∧ a.2 < r.attempts.length then true else p.ready a
    hold := fun k x =>
      if k ≠ .gate ∧ p.hold k x = .locked b ∨ (x.1 = b ∧ x.2 < newOf r k) then
        if !pass then .gone else if x ∈ partsOf r k then .bound (b, (partsOf r k).idxOf x) else .free
      else p.hold k x }
/-- To close attempts is to erase their fresh parts, and to free their kept parts if these are still bound to them and the
profile carries them. -/
def Local.close (p : Local N) (as : List Name) : Local N :=
  { p with
    ready := fun a => if a ∈ as then false else p.ready a
    hold := fun k x => if ∃ a ∈ as, p.hold k x = .bound a then (if k = .kept ∧ Γ.carry then .free else .gone) else p.hold k x }
/-- To close a run is to close all its attempts and to free the gates that it still locks. -/
def Local.closeRun (p : Local N) (n : ℕ) (x : Run N) : Local N :=
  let p := p.close Γ x.req.attempts
  { p with
    runs := p.runs.set n { x with live := false }
    hold := fun k y => if k = .gate ∧ p.hold k y = .locked n then .free else p.hold k y }
/-- Party `i` starts a run only on ready attempts and free gates, from batches with the same preparers, under an online set
that the profile admits, and as an approver only if its application approves the message. It takes an earlier round of approval
only if it has passed that test itself. -/
def MayStart (st : State Γ.N τ) (i : Fin Γ.N) (r : RunReq Γ.N) : Prop :=
  let p := st.party i
  i ∈ r.O ∧ #r.O = Γ.T ∧ r.S ⊆ r.O ∧ #r.S = Γ.approvers ∧ r.attempts ≠ [] ∧ r.attempts.Nodup ∧ r.gates ≠ [] ∧ r.gates.Nodup ∧
  (∀ a ∈ r.attempts, p.ready a = true) ∧ (∀ g ∈ r.gates, p.hold .gate g = .free) ∧
  (∃ prep, r.O ⊆ prep ∧ ∀ x ∈ r.attempts ++ r.gates, st.From x prep (if Γ.fixed then some r.O else none)) ∧
  (i ∈ r.S → r.msg ∈ p.approves) ∧ (r.again = true → Γ.approval = true ∧ (r.msg, r.O, r.S) ∈ p.tokens)
/-- What a party marks in the act in which it sends the step `s` of run `n`, whose view is now that of `x`. -/
def Local.act (p : Local N) (n : ℕ) (x : Run N) (s : Step) : Local N :=
  let p := { p with runs := p.runs.set n x }
  let spendGate (g : ℕ) : Local N := { p with hold := fun k y => if k = .gate ∧ x.req.gates[g]? = some y then .gone else p.hold k y }
  match s, x.view with
  | .shift true, [_, _, .marks φ] =>
    let next := (unmarked x.req [φ]).filterMap (x.req.attempts[·]?)
    Local.close Γ { p with hold := fun k y => if k = .kept ∧ ∃ a ∈ next, p.hold k y = .bound a then .gone else p.hold k y }
      (x.req.attempts.filter (· ∉ next))
  | .mark true, _ => if Γ.short x.req ∧ !Γ.late then spendGate 0 else p
  | .verdict .first _ g, _ => if Γ.late then p else spendGate g
  | .low _ g, _ => if Γ.late then spendGate g else p
  | .release _, _ => p.closeRun Γ n x
  | .stop, _ => p.closeRun Γ n x
  | _, _ => p

/-! ## The rules of the functionality for runs -/

variable (C : Finset (Fin Γ.N))
/-- All honest parties of `P` have started a run on the request `r`. -/
def Started (st : State Γ.N τ) (P : Finset (Fin Γ.N)) (r : RunReq Γ.N) : Prop :=
  ∀ j ∈ P, j ∉ C → ∃ x ∈ (st.party j).runs, x.req = r
/-- All honest online parties have sent their step at the view `v` of the request `r`. -/
def Sent (st : State Γ.N τ) (r : RunReq Γ.N) (v : List Reply) : Prop :=
  ∀ j ∈ r.O, j ∉ C → ∃ x ∈ (st.party j).runs, x.req = r ∧ x.sent = true ∧ v <+: x.view
/-- Place `k` of Low shows at the view `v`. Under the late mark this needs a set of senders that opens it, among the corrupt parties
and the honest ones that have sent. -/
def Shows (st : State Γ.N τ) (r : RunReq Γ.N) (v : List Reply) (k : Fin (6 * 256)) : Prop := Γ.late = true →
  Γ.Opens r.O k {j ∈ r.O | j ∈ C ∨ ∃ x ∈ (st.party j).runs, x.req = r ∧ x.sent = true ∧ v <+: x.view}
/-- The check `k` on the attempt at position `a` may pass for a party with the view `v`, where `w1` is the true value of Top. -/
def MayPass (st : State Γ.N τ) (r : RunReq Γ.N) (v : List Reply) (k : Check) (a : ℕ) (w1 : Tops) : Prop :=
  match v with
  | .tops w1' :: .shifts s :: .marks φ :: .shifts s' :: .marks φ' :: _ =>
    let x := r.attempts.getD a default
    let shown (n : ℕ) (y : Val) := (r, v.take n, a, y) ∈ st.seen
    let lowRows := w1' a = w1 ∧ st.errors x false = some 0 ∧ shown 1 (.shifts (s a)) ∧ shown 2 (.marks (φ a))
    let nonceRows := st.errors x true = some 0 ∧ shown 3 (.shifts (s' a)) ∧ shown 4 (.marks (φ' a))
    let lastRow := ∃ y, (v.getLast? = some (.low y) ∨ v.getLast? = some (.band y)) ∧ shown (v.length - 1) (.residues y)
    match k with
    | .first => Sent Γ C st r v ∧ lowRows ∧ nonceRows
    | .early => Sent Γ C st r (v.take 4) ∧ lowRows ∧ ∃ y, shown 4 (.marks y)
    | .second => Sent Γ C st r v ∧ lastRow ∧ (Γ.short r = true → nonceRows)
    | .third => Sent Γ C st r v ∧ lastRow
  | _ => False
end Rules

/-! ## The host -/

section Host
variable {Q₀ Q τ : Type} {R₀ : Q₀ → Type} {R : Q → Type} (Γ : Profile) (ρ : Rule) (C : Finset (Fin Γ.N)) (cap : ℕ)
  (up : (y : Q₀) → Prog Q R (R₀ y)) (hash : Bytes → Prog Q R Out) (pk : Online.Key) (val : Values Q R Γ.N ρ τ)
/-- `c~` and `c` for each attempt of a request, from the reply to Top in the view `v`. -/
def challenges (r : RunReq Γ.N) : List Reply → Prog Q R (ℕ → Bytes × Chal)
  | .tops w1 :: _ => do
    let mu ← digest hash (.of pk.1 pk.2) r.msg
    (fun c a => if h : a < r.attempts.length then c ⟨a, h⟩ else ([], 0)) <$>
      each r.attempts.length fun a => challengeOf hash mu (w1 a)
  | _ => pure fun _ => ([], 0)
/-- The reply to Top for the attempt at position `a`. -/
def topsIn (v : List Reply) (a : ℕ) : Tops := match v with | .tops w1 :: _ => w1 a | _ => 0
/-- The attempts of `r` that are not yet settled settle on its message, which is then signed. -/
def settle (r : RunReq Γ.N) (st : State Γ.N τ) : Prog Q R (State Γ.N τ) :=
  r.attempts.foldlM (fun st a => if st.settled a = none then do
    pure { st with
      settled := update st.settled a (some r.msg), signed := r.msg :: st.signed, values := ← val.settle a r.msg st.values }
    else pure st) st
/-- The functionalities and the honest parties. At most `cap` attempts go on. -/
def host : (x : Q₀ ⊕ Ask Γ.N ρ) → State Γ.N τ → Prog Q R (Two R₀ (fun _ => Answer ρ) x × State Γ.N τ)
  | .inl y, st => (·, st) <$> up y
  | .inr ask, st =>
    let put (i : Fin Γ.N) (p : Local Γ.N) : State Γ.N τ := { st with party := update st.party i p }
    let no : Prog Q R (Answer ρ × State Γ.N τ) := pure (.refused, st)
    match ask with
    | .approve i msg => pure (.done, put i { st.party i with approves := msg :: (st.party i).approves })
    | .name r => pure (.done, { st with batches := st.batches ++ [⟨r, false, false, false⟩] })
    | .join i b => match st.batches[b]? with
      | some B => if i ∉ C ∧ MayJoin Γ st i b B.req then
          pure (.done, put i { st.party i with
            joined := update (st.party i).joined b (some true)
            hold := fun k x => if x ∈ partsOf B.req k ∧ x.1 ≠ b then .locked b else (st.party i).hold k x })
        else no
      | none => no
    | .go b z named => match st.batches[b]? with
      | some B => if B.going = false ∧ #B.req.prep = Γ.M ∧ (∀ j ∈ B.req.prep, j ∉ C → (st.party j).joined b ≠ none) ∧
            st.count + B.req.attempts.length ≤ cap ∧ ∀ g k, 0 ≤ named g k ∧ named g k ≤ Γ.f * 1023 then do
          pure (.done, { st with
            batches := st.batches.set b { B with going := true }, count := st.count + B.req.attempts.length
            owner := fun x => if x ∈ partsOf B.req .kept then some (b, (partsOf B.req .kept).idxOf x) else st.owner x
            values := ← val.go b B.req z named st.values })
        else no
      | none => no
    | .spoil b => match st.batches[b]? with
      | some ⟨r, true, false, false⟩ => do
        let (x, y) ← val.spoil b r st.values
        pure (.spoils x, { st with batches := st.batches.set b ⟨r, true, true, false⟩, values := y })
      | _ => no
    | .verdict i b pass => match st.batches[b]? with
      | some B => if i ∉ C ∧ (st.party i).joined b = some true ∧ (pass → B.going ∧ !B.spoiled) then
          pure (.done, { put i ((st.party i).verdict b B.req pass) with
            batches := st.batches.set b { B with passed := B.passed || pass } })
        else no
      | none => no
    | .start i r => if i ∉ C ∧ MayStart Γ st i r then
        let p := st.party i
        let st := put i { p with
          ready := fun a => if a ∈ r.attempts then false else p.ready a
          hold := fun k x => if k = .gate ∧ x ∈ r.gates then .locked p.runs.length else p.hold k x
          runs := p.runs ++ [⟨r, !Γ.approval || r.again, [], true⟩] }
        if (if Γ.approval then r.again = true else Started Γ C st (if Γ.fixed then r.S else r.O) r) then
          (.done, ·) <$> settle Γ ρ val r st
        else pure (.done, st)
      else no
    | .approved i n => match (st.party i).runs[n]? with
      | some ⟨r, false, v, true⟩ => if i ∉ C ∧ Started Γ C st r.S r then
          (.done, ·) <$> settle Γ ρ val r (put i { st.party i with
            runs := (st.party i).runs.set n ⟨r, true, v, true⟩, tokens := (r.msg, r.O, r.S) :: (st.party i).tokens })
        else no
      | _ => no
    | .top a => if st.settled a ≠ none then pure (.tops (val.top a st.values), st) else no
    | .look r v a named => if #r.O = Γ.T ∧ Sent Γ C st r v ∧ a < r.attempts.length ∧
          (∃ y, st.owner y = r.attempts[a]?) then do
        let x := r.attempts.getD a default
        let c := (← challenges Γ hash pk r v) a
        let shows (y : Val) (z : τ) (st : State Γ.N τ) : Answer ρ × State Γ.N τ :=
          (.value y, { st with seen := (r, v, a, y) :: st.seen, values := z })
        let shift (side : Bool) := do
          let δ := (st.errors x side).getD named
          let (y, z) ← val.shift x side c.2 δ st.values
          pure (shows (.shifts y) z { st with errors := update st.errors x (update (st.errors x) side (some δ)) })
        let mark (side : Bool) (s : PerSlot Fp) := if st.errors x side ≠ none then do
            let (y, z) ← val.mark x side (topsIn v a) c.2 s st.values
            pure (shows (.marks y) z st)
          else no
        match v with
        | [.tops _] => shift false
        | [.tops _, .shifts s] => mark false (s a)
        | [.tops _, .shifts _, .marks φ] =>
          if φ a = 0 ∧ ∃ y, (r, v.take 2, a, .marks y) ∈ st.seen then shift true else no
        | [.tops _, .shifts _, .marks φ, .shifts s] => if φ a = 0 then mark true (s a) else no
        | _ => no
      else no
    | .reply i n x => match (st.party i).runs[n]? with
      | some ⟨r, true, v, true⟩ => if i ∈ C then no else do
          let v' := v ++ [x]
          let c ← challenges Γ hash pk r v'
          let e' (a : ℕ) : Vec 6 ℤ := scale (c a).2 (low pk.2)
          let name (a : ℕ) := r.attempts.getD a default
          let allowed : Prop := match step Γ r e' v with
            | .verdict k a _ => x = .pass → MayPass Γ C st r v k a (val.top (name a) st.values)
            | _ => True
          if allowed then
            let s := step Γ r e' v'
            let st := put i ((st.party i).act Γ n ⟨r, true, v', true⟩ s)
            match s with
            | .low a g => do
              let (y, z) ← val.low (name a) (r.gates.getD g default) (topsIn v a) (c a).2 st.values
              pure (.value (.residues fun k => if Shows Γ C st r v' k then y k else 0), { st with
                seen := (if ∀ k, Shows Γ C st r v' k then [(r, v', a, .residues y)] else []) ++ st.seen, values := z })
            | .band a g D =>
              let y := val.band (name a) (r.gates.getD g default) D st.values
              pure (.value (.residues y), { st with seen := (r, v', a, .residues y) :: st.seen })
            | .release a => do
              let (y, z) ← val.release (name a) (c a).2 st.values
              pure (.response y, { st with
                given := (r.msg, assemble pk.1.2 pk.2 (topsIn v a) (c a).1 (c a).2 y) :: st.given, values := z })
            | _ => pure (.done, st)
          else no
      | _ => no
    | .closeRun i n => match (st.party i).runs[n]? with
      | some x => if x.live then pure (.done, put i ((st.party i).closeRun Γ n x)) else no
      | none => no
    | .closeAttempt i a => if (st.party i).ready a then pure (.done, put i ((st.party i).close Γ [a])) else no
    | .drop i k x => if (st.party i).hold k x = .free then
        pure (.done, put i { st.party i with hold := update (st.party i).hold k (update ((st.party i).hold k) x .gone) })
      else no
    | .restart i => pure (.done, put i { st.party i with
        tokens := [], hold := fun _ _ => .gone, ready := fun _ => false
        joined := fun b => ((st.party i).joined b).map fun _ => false
        runs := (st.party i).runs.map fun x => { x with live := false } })
end Host

/-! ## The game -/

section Game
variable (W : World) (Γ : Profile) (ρ : Rule)
/-- A forger calls the oracles, or acts as the coordinator, the network and the corrupt parties. -/
abbrev Forger := Online.Key → Prog (W.Q ⊕ Ask Γ.N ρ) (Two W.R fun _ => Answer ρ) (Bytes × Sig)
/-- The forger wins with a signature that the stock verifier accepts, on a message that is not signed (ordinary game), or
with a pair for which no honest party has sent Release (strong game). -/
def game (C : Finset (Fin Γ.N)) (cap : ℕ) (strong : Bool) (B : Forger W Γ ρ) : W.Prog Prop := do
  let a ← W.matrix; let s ← sample Stock.key
  let pk : Online.Key := (a, image a.2 s)
  let ((m, σ), st) ← (B pk).serve (host Γ ρ C cap (fun y => call y) W.hash pk (trueValues Γ.N ρ Γ.σ a.2 s))
    (State.start (Held.empty ρ))
  pure ((← accepts W.hash 55 (.of a (image a.2 s)) m σ) ∧ if strong then (m, σ) ∉ st.given else m ∉ st.signed)
end Game
end ExactSeeds.Protocol
