import ExactSeeds.Robust.Statement.Schedule
/-! # The robust form: the parties over the ideal engine

`N = 3f + 1` holders share a key of ML-DSA-65. The adversary corrupts a set `C` of at most `f` of them at the start, and runs the
coordinator and the network. The engine is ideal, as in `ExactSeeds/Statement/Protocol`, with the changes of section 4 of
`proofs/exact-robust.md`.

**Batches.** A batch has any `2f + 1` or more preparers. It goes on once all honest ones have joined. A preparer then becomes *ready*
or fails, as the adversary says. While nobody is ready, the adversary may spoil the batch and see all that it makes. This stands for a
batch that is opened or that nobody can pass. A batch carries a part only under the list of preparers that made it.

**Runs.** The online set `O` has `2f + 1` or more members. It lies in the list of preparers of each attempt and each gate of the
request, and these lists may differ. Each honest member starts only on a message that its application approves. Top runs once
`2f + 1 - |C ∩ O|` honest members have started on one request. The attempts are then *settled*, and the message is *signed*. Shift and
Mark run once all honest members have sent them on one view. Low, Band and Release run once one honest member has entered their
round. A check passes only if all honest members have entered the round of its reveal on one view, and the rows under it hold no
error and no false reply. A kept part is spent as Shift starts on it, and a gate at the reveal of check 1.

**Audits.** An attempt that closes at a mark, at the count or at Band may be audited once, in a list of at most five under one online
set. Once all honest members have accepted one list, the adversary learns whether its errors and replies on these attempts were true.
This answer is defined from values that have shown. A row whose place the adversary has not read counts as false.

**Where the model gives the adversary more than the design does.** Top shows whole. Errors at Fetch may enter Shift in all schedules. A
preparer becomes ready with no locks of the others. A pass that is refused does not close the party. Lists of five attempts are audited
among `3f + 1` too. The
request names the slot of each attempt and gate, and no party compares it with the slot in which the item was made. Parts may be made
ahead under every profile. An attempt with a mark on its low part frees its kept part at once. No timer ends the wait for an audit. The
adversary may make a party close a run or a ready attempt, drop a free item, fail a batch or restart. This covers timeouts, failed
tallies, the closes before accounts, and parts and attempts that give no output.

**Where it fixes an order.** The adversary reads the places of an attempt in their order, and those under a check before it lets the
check pass. It reads no place of an attempt after a later batch that carries its kept part has gone on. All places that ever run have
run by then. Fetch and Shift count as one step of a party, since Fetch shows nothing. A party closes the attempt of a kept part before
it joins a batch that carries this part. With `3f + 1` online parties the design fixes the error at Fetch after Shift has shown, and it enters
no place. Here the adversary names 0 and withholds the pass, and it knows this part of what an audit tells.

**What is ideal, with no error.** A check never passes on a false row. Levels, openings and accounts show nothing, so accounts, disputes
and names do not appear here. A tally shows only whether the rows of each ring are true, which the adversary computes from what it has
read, its replies and its errors. Shares, points, words and seeds lie inside the engine. So the points of `C⁺` on lasting and carried
wires, which the functionalities of `proofs/exact-robust.md` and `proofs/seed-engine.md` give away and a bare place shows, are left out. Corrupt holders hold no share here,
so secrecy against `f` shares is not claimed by the statements on this game. It is the part of `Robust/Statement/Simulation`. Messages on two
requests or views show nothing. Memory is never copied or rolled back. The terms that pay for these steps are outside the claims of this
file and of `Robust/Statement/Simulator`. The adversary names its values for a batch as it goes on. It may wait with this until the first
party is ready or it spoils, since nothing shows before. The rule for these values (`Rule`) is free, and none is written out for the batch of
the robust form. Replies and errors must be 0 beyond the test slots for a check to pass. Replies, errors, named
summands and the slots of a request are functions on the natural numbers, which the host tests whole, so a reading of the reductions
as cheap is for forgers that send finite tables. The game is for one key with the standard's distribution, which all honest holders
have stored. `Robust/Statement/Keys` treats many keys. -/
noncomputable section
namespace ExactSeeds.Robust
open Classical Finset Function Common
open Protocol (Hold Item Batch Val partsOf newOf topsIn)

/-- A run at a party: the request, its view, and whether it goes on. A party sends Top as it starts. -/
structure Run (Γ : Profile) where (req : Request Γ) (view : List Reply) (live : Bool)
/-- An attempt that closed for an audit: the request of its run, the view on which it closed, and its position. -/
structure Refusal (Γ : Profile) where (req : Request Γ) (view : List Reply) (a : ℕ)
/-- The memory of an honest party: the messages that its application approves, its items and ready attempts, the batches that it has
joined (`true` until it is ready or fails), its runs, the attempts that it has closed for an audit, and the lists that it has audited.
Approvals and the records of joined batches, runs and audits outlive a restart. A new Join takes a new salt, and a restart drops all
points, so no batch, run or audit is taken twice. -/
structure Local (Γ : Profile) where
  (approves : List Bytes) (hold : Item → Name → Hold) (ready : Name → Bool) (joined : ℕ → Option Bool) (runs : List (Run Γ))
  (refused : List (Refusal Γ)) (audits : List (List (Refusal Γ)))
/-- The state of the game: batches (`passed` once a preparer is ready), the count of attempts of batches that went on, the newest such
attempt on each kept part, the parties, the message on which each attempt settled, the errors named at Fetch, what places have shown
(by request, view and position), the signed messages, the signatures for which an honest party has entered the round of Release, and
the state behind the values. -/
structure State (Γ : Profile) (τ : Type) where
  (batches : List (Batch Γ.N)) (count : ℕ) (owner : Name → Option Name) (party : Fin Γ.N → Local Γ) (settled : Name → Option Bytes)
  (errors : Name → Bool → Option (PerSlot (ℕ → Fp))) (seen : List (Request Γ × List Reply × ℕ × Val))
  (signed : List Bytes) (given : List (Bytes × Sig)) (values : τ)
variable {Γ : Profile} {τ : Type}
def State.start (x : τ) : State Γ τ :=
  ⟨[], 0, fun _ => none, fun _ => ⟨[], fun _ _ => .gone, fun _ => false, fun _ => none, [], [], []⟩, fun _ => none, fun _ _ => none,
    [], [], [], x⟩
/-- The attempt at a position of a request. -/
def Request.name (r : Request Γ) (a : ℕ) : Name := r.attempts.getD a default
def Refusal.name (y : Refusal Γ) : Name := y.req.name y.a

/-- What the adversary asks. Batches are counted from 0 in the order of their names, and runs for each party. The field `online` of
the request of a batch plays no part. `go` lets a batch go on, `top` reads Top, `look` reads Shift or Mark on a view and names the errors at
Fetch, `reply` gives a party its next reply, and `audited` reads what an audit tells. -/
inductive Ask (Γ : Profile) (ρ : Rule)
  | approve (i : Fin Γ.N) (msg : Bytes)
  | name (r : BatchReq Γ.N)
  | join (i : Fin Γ.N) (b : ℕ)
  | go (b : ℕ) (z : ρ.Z) (named : ℕ → Vec 6 ℤ)
  | spoil (b : ℕ)
  | verdict (i : Fin Γ.N) (b : ℕ) (ready : Bool)
  | start (i : Fin Γ.N) (r : Request Γ)
  | top (a : Name)
  | look (r : Request Γ) (v : List Reply) (a : ℕ) (errors : PerSlot (ℕ → Fp))
  | reply (i : Fin Γ.N) (n : ℕ) (x : Reply)
  | audit (i : Fin Γ.N) (l : List (Refusal Γ))
  | audited (O : Finset (Fin Γ.N)) (l : List (Refusal Γ))
  | closeRun (i : Fin Γ.N) (n : ℕ)
  | closeAttempt (i : Fin Γ.N) (a : Name)
  | drop (i : Fin Γ.N) (k : Item) (x : Name)
  | restart (i : Fin Γ.N)
/-- What an ask shows. -/
inductive Answer (ρ : Rule)
  | refused | done | spoils (x : Option ρ.Spoils) | tops (w1 : Tops) | value (x : Val) | response (z : Vec 5 Fq) | truth (p : Prop)

/-! ## The rules of a party -/

/-- The preparers of the batch that made `x`. -/
def State.preparers (st : State Γ τ) (x : Name) : Option (Finset (Fin Γ.N)) := (st.batches[x.1]?).map (·.req.prep)
/-- Party `i` joins batch `b` on the request `r` only if it has `2f + 1` or more preparers, names each part once, and carries only parts
that the party holds as free, from batches with the same preparers. -/
def MayJoin (st : State Γ τ) (i : Fin Γ.N) (b : ℕ) (r : BatchReq Γ.N) : Prop :=
  i ∈ r.prep ∧ 2 * Γ.f + 1 ≤ #r.prep ∧ (st.party i).joined b = none ∧
  ∀ k, (partsOf r k).Nodup ∧ ∀ x ∈ partsOf r k,
    if x.1 = b then x.2 < newOf r k else (st.party i).hold k x = .free ∧ st.preparers x = some r.prep
/-- As a party becomes ready on batch `b`, it binds each part to its attempt, makes the attempts ready, and frees new gates and parts
made ahead. A failure drops the parts that are locked to this batch. -/
def Local.verdict (p : Local Γ) (b : ℕ) (r : BatchReq Γ.N) (ready : Bool) : Local Γ :=
  { p with
    joined := update p.joined b (some false)
    ready := fun a => if ready ∧ a.1 = b ∧ a.2 < r.attempts.length then true else p.ready a
    hold := fun k x =>
      if k ≠ .gate ∧ p.hold k x = .locked b ∨ (x.1 = b ∧ x.2 < newOf r k) then
        if !ready then .gone else if x ∈ partsOf r k then .bound (b, (partsOf r k).idxOf x) else .free
      else p.hold k x }
/-- To close attempts is to erase their fresh parts, and to free their kept parts if these are still bound to them and the profile
carries them. -/
def Local.close (p : Local Γ) (as : List Name) : Local Γ :=
  { p with
    ready := fun a => if a ∈ as then false else p.ready a
    hold := fun k x => if ∃ a ∈ as, p.hold k x = .bound a then (if k = .kept ∧ Γ.carry then .free else .gone) else p.hold k x }
/-- To close a run is to close all its attempts and to free the gates that it still locks. -/
def Local.closeRun (p : Local Γ) (n : ℕ) (x : Run Γ) : Local Γ :=
  let p := p.close x.req.attempts
  { p with
    runs := p.runs.set n { x with live := false }
    hold := fun k y => if k = .gate ∧ p.hold k y = .locked n then .free else p.hold k y }
/-- Party `i` starts a run only among `2f + 1` or more parties, itself among them, on distinct ready attempts and one or more distinct free
gates in slots of these attempts, if all online parties are preparers of each of them, and on an admitted message that its application approves. -/
def MayStart (st : State Γ τ) (i : Fin Γ.N) (r : Request Γ) : Prop :=
  let p := st.party i
  i ∈ r.O ∧ 2 * Γ.f + 1 ≤ #r.O ∧ r.attempts ≠ [] ∧ r.attempts.Nodup ∧ r.gates.Nodup ∧
  (r.gates ≠ [] ∧ (range r.gates.length).image r.gateSlot ⊆ (range r.attempts.length).image r.slot) ∧
  (∀ a ∈ r.attempts, p.ready a = true) ∧ (∀ g ∈ r.gates, p.hold .gate g = .free) ∧
  (∀ x ∈ r.attempts ++ r.gates, ∃ P ∈ st.preparers x, r.O ⊆ P) ∧ Γ.admits r.msg ∧ r.msg ∈ p.approves
/-- What a party marks in the act in which it sends the step `s` of run `n`, whose view is now that of `x`. -/
def Local.act (p : Local Γ) (n : ℕ) (x : Run Γ) (s : Step) : Local Γ :=
  let p := { p with runs := p.runs.set n x }
  match s, x.view with
  | .shift true, [_, _, .marks φ] =>
    let next := (x.req.unmarked [φ]).map x.req.name
    Local.close { p with hold := fun k y => if k = .kept ∧ ∃ a ∈ next, p.hold k y = .bound a then .gone else p.hold k y }
      (x.req.attempts.filter (· ∉ next))
  | .reveal .first _ g, _ | .reveal .early _ g, _ =>
    { p with hold := fun k y => if k = .gate ∧ x.req.gates[g]? = some y then .gone else p.hold k y }
  | .release _, _ | .stop, _ => p.closeRun n x
  | _, _ => p
/-- A party accepts a list of one to five distinct attempts for an audit only if it has closed each for an audit on this view, under
one online set, and has audited none of them. -/
def Local.MayAudit (p : Local Γ) (l : List (Refusal Γ)) : Prop :=
  l ≠ [] ∧ l.length ≤ 5 ∧ (l.map (·.name)).Nodup ∧
    ∀ y ∈ l, y ∈ p.refused ∧ (∀ y' ∈ l, y'.req.O = y.req.O) ∧ ∀ l' ∈ p.audits, y.name ∉ l'.map (·.name)

/-! ## The rules of the functionality for runs -/

section Rules
variable (C : Finset (Fin Γ.N)) (st : State Γ τ) (r : Request Γ) (v : List Reply)
/-- The online parties that are corrupt or have started a run on the request number `2f + 1` or more. -/
def Quorum : Prop := 2 * Γ.f + 1 ≤ #{j ∈ r.O | j ∈ C ∨ ∃ x ∈ (st.party j).runs, x.req = r}
/-- All honest online parties have sent their step at the view `v` of the request `r`. -/
def Sent : Prop := ∀ j ∈ r.O, j ∉ C → ∃ x ∈ (st.party j).runs, x.req = r ∧ v <+: x.view
/-- The rows of the attempt at position `a` in reply number `n` of the view are true, where `w1` is the true value of Top: the place has run,
with no error, and has shown the value of the reply. -/
def Row (a : ℕ) (w1 : Tops) (n : ℕ) : Prop :=
  let shown (y : Val) := (r, v.take n, a, y) ∈ st.seen
  match v[n]? with
  | some (.tops w) => w a = w1
  | some (.shifts s) => st.errors (r.name a) (n == 3) = some 0 ∧ shown (.shifts (s a))
  | some (.marks φ) => shown (.marks (φ a))
  | some (.low y) | some (.band y) => shown (.residues y)
  | _ => False
/-- The check `k` on the attempt at position `a` may pass for a party that has revealed at the view `v`. In Table 2 check 1 leaves the
marks of the nonce to check 2, but their place has run. -/
def MayPass (k : Check) (a : ℕ) (w1 : Tops) : Prop := Sent C st r v ∧
  match k with
  | .first => ∀ n < 5, Row st r v a w1 n
  | .early => (∀ n < 4, Row st r v a w1 n) ∧ ∃ y, (r, v.take 4, a, .marks y) ∈ st.seen
  | .second => Row st r v a w1 (v.length - 2) ∧ (r.short = true → Row st r v a w1 4)
  | .third => Row st r v a w1 (v.length - 2)
/-- The rows of a refused attempt are true: those up to its marks, and that of the reply on which it closed. -/
def Refusal.Sound (y : Refusal Γ) (w1 : Tops) : Prop :=
  ∀ n < y.view.length, n < 5 ∨ n + 1 = y.view.length → Row st y.req y.view y.a w1 n
end Rules

/-! ## The host -/

section Host
variable {Q₀ Q : Type} {R₀ : Q₀ → Type} {R : Q → Type} (Γ) (ρ : Rule) (C : Finset (Fin Γ.N)) (cap : ℕ)
  (up : (y : Q₀) → Prog Q R (R₀ y)) (hash : Bytes → Prog Q R Out) (pk : Online.Key) (val : Values Q R Γ.N ρ τ)
variable {Γ} in
/-- `c~` and `c` for each attempt of a request, from the reply to Top in the view `v`. -/
def challenges (r : Request Γ) : List Reply → Prog Q R (ℕ → Bytes × Chal)
  | .tops w1 :: _ => do
    let mu ← digest hash (.of pk.1 pk.2) r.msg
    (fun c a => if h : a < r.attempts.length then c ⟨a, h⟩ else ([], 0)) <$>
      each r.attempts.length fun a => challengeOf hash mu (w1 a)
  | _ => pure fun _ => ([], 0)
/-- The attempts of `r` that are not yet settled settle on its message, which is then signed. -/
def settle (r : Request Γ) (st : State Γ τ) : Prog Q R (State Γ τ) :=
  r.attempts.foldlM (fun st a => if st.settled a = none then do
    pure { st with
      settled := update st.settled a (some r.msg), signed := r.msg :: st.signed, values := ← val.settle a r.msg st.values }
    else pure st) st
/-- The functionalities and the honest parties. At most `cap` attempts go on. -/
def host : (x : Q₀ ⊕ Ask Γ ρ) → State Γ τ → Prog Q R (Two R₀ (fun _ => Answer ρ) x × State Γ τ)
  | .inl y, st => (·, st) <$> up y
  | .inr ask, st =>
    let put (i : Fin Γ.N) (p : Local Γ) : State Γ τ := { st with party := update st.party i p }
    let no : Prog Q R (Answer ρ × State Γ τ) := pure (.refused, st)
    match ask with
    | .approve i msg => pure (.done, put i { st.party i with approves := msg :: (st.party i).approves })
    | .name r => pure (.done, { st with batches := st.batches ++ [⟨r, false, false, false⟩] })
    | .join i b => match st.batches[b]? with
      | some B => if i ∉ C ∧ MayJoin st i b B.req then
          pure (.done, put i { st.party i with
            joined := update (st.party i).joined b (some true)
            hold := fun k x => if x ∈ partsOf B.req k ∧ x.1 ≠ b then .locked b else (st.party i).hold k x })
        else no
      | none => no
    | .go b z named => match st.batches[b]? with
      | some B => if B.going = false ∧ 2 * Γ.f + 1 ≤ #B.req.prep ∧ (∀ j ∈ B.req.prep, j ∉ C → (st.party j).joined b ≠ none) ∧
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
    | .verdict i b ready => match st.batches[b]? with
      | some B => if i ∉ C ∧ (st.party i).joined b = some true ∧ (ready → B.going ∧ !B.spoiled) then
          pure (.done, { put i ((st.party i).verdict b B.req ready) with
            batches := st.batches.set b { B with passed := B.passed || ready } })
        else no
      | none => no
    | .start i r => if i ∉ C ∧ MayStart st i r then
        let p := st.party i
        let st := put i { p with
          ready := fun a => if a ∈ r.attempts then false else p.ready a
          hold := fun k x => if k = .gate ∧ x ∈ r.gates then .locked p.runs.length else p.hold k x
          runs := p.runs ++ [⟨r, [], true⟩] }
        if Quorum C st r then (.done, ·) <$> settle Γ ρ val r st else pure (.done, st)
      else no
    | .top a => if st.settled a ≠ none then pure (.tops (val.top a st.values), st) else no
    | .look r v a named => if 2 * Γ.f + 1 ≤ #r.O ∧ Sent C st r v ∧ a < r.attempts.length ∧ (∃ y, st.owner y = some (r.name a)) then do
        let x := r.name a
        let c := (← challenges hash pk r v) a
        let shows (y : Val) (z : τ) (st : State Γ τ) : Answer ρ × State Γ τ :=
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
      | some ⟨r, v, true⟩ => if i ∈ C then no else do
          let v' := v ++ [x]
          let c ← challenges hash pk r v'
          let e' (a : ℕ) : Vec 6 ℤ := scale (c a).2 (low pk.2)
          let allowed : Prop := match r.step e' v with
            | .reveal k a _ => x = .pass → MayPass C st r v k a (val.top (r.name a) st.values)
            | _ => True
          if allowed then
            let s := r.step e' v'
            let p := (st.party i).act n ⟨r, v', true⟩ s
            let st := put i { p with
              refused := ((List.range r.attempts.length).filter (r.Refuses e' v x)).map (⟨r, v', ·⟩) ++ p.refused }
            match s with
            | .low a g => do
              let (y, z) ← val.low (r.name a) (r.gates.getD g default) (topsIn v a) (c a).2 st.values
              pure (.value (.residues y), { st with seen := (r, v', a, .residues y) :: st.seen, values := z })
            | .band a g D =>
              let y := val.band (r.name a) (r.gates.getD g default) D st.values
              pure (.value (.residues y), { st with seen := (r, v', a, .residues y) :: st.seen })
            | .release a => do
              let (y, z) ← val.release (r.name a) (c a).2 st.values
              pure (.response y, { st with
                given := (r.msg, assemble pk.1.2 pk.2 (topsIn v a) (c a).1 (c a).2 y) :: st.given, values := z })
            | _ => pure (.done, st)
          else no
      | _ => no
    | .audit i l => if i ∉ C ∧ (st.party i).MayAudit l then
        pure (.done, put i { st.party i with audits := l :: (st.party i).audits })
      else no
    | .audited O l => if 2 * Γ.f + 1 ≤ #O ∧ (∀ y ∈ l, y.req.O = O) ∧ ∀ j ∈ O, j ∉ C → l ∈ (st.party j).audits then
        pure (.truth (∀ y ∈ l, y.Sound st (val.top y.name st.values)), st)
      else no
    | .closeRun i n => match (st.party i).runs[n]? with
      | some x => if x.live then pure (.done, put i ((st.party i).closeRun n x)) else no
      | none => no
    | .closeAttempt i a => if (st.party i).ready a then pure (.done, put i ((st.party i).close [a])) else no
    | .drop i k x => if (st.party i).hold k x = .free then
        pure (.done, put i { st.party i with hold := update (st.party i).hold k (update ((st.party i).hold k) x .gone) })
      else no
    | .restart i => pure (.done, put i { st.party i with
        hold := fun _ _ => .gone, ready := fun _ => false, refused := []
        joined := fun b => ((st.party i).joined b).map fun _ => false
        runs := (st.party i).runs.map fun x => { x with live := false } })
end Host

/-! ## The game -/

section Game
variable (W : World) (Γ : Profile) (ρ : Rule)
/-- A forger calls the oracles, or acts as the coordinator, the network and the corrupt parties. -/
abbrev Forger := Online.Key → Prog (W.Q ⊕ Ask Γ ρ) (Two W.R fun _ => Answer ρ) (Bytes × Sig)
/-- The forger wins with a signature that the stock verifier accepts, on a message that is not signed (ordinary game), or with a pair
for which no honest party has entered the round of Release (strong game). -/
def game (C : Finset (Fin Γ.N)) (cap : ℕ) (strong : Bool) (B : Forger W Γ ρ) : W.Prog Prop := do
  let a ← W.matrix; let s ← sample Stock.key
  let pk : Online.Key := (a, image a.2 s)
  let ((m, σ), st) ← (B pk).serve (host Γ ρ C cap (fun y => call y) W.hash pk (trueValues Γ.N ρ Γ.σ a.2 s))
    (State.start (Held.empty ρ))
  pure ((← accepts W.hash 55 (.of a (image a.2 s)) m σ) ∧ if strong then (m, σ) ∉ st.given else m ∉ st.signed)
end Game
end ExactSeeds.Robust
