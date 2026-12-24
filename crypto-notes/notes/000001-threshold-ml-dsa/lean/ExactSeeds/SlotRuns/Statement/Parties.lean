import ExactSeeds.SlotRuns.Statement.Rounds
/-! # Runs on slots: the parties and the game

Batches and key generation stay ideal, as in `Statement.Protocol`, but they hand each honest party *points* of degree `f` on sharings of
each wire. The steps after the message run on these points with real messages. The adversary corrupts a set `C` of at most `f` holders at
the start, and runs the coordinator and the network. It gives each honest party any request and any reply, and sees all that is sent.

**The premises of `proofs/seed-engine.md` as the model.** The proof picks a set `C⁺` of `f` holders that holds `C`.
* (P1) The adversary names all *known* streams once: pads, covers and MACs at the start, and masks and blinds with the values of their
  batch. Known are the seeds of all sets but `C⁺`, the pair keys with a corrupt end, and the keys for covers with a corrupt holder.
* (P2) Hidden streams are uniform, and only honest code reads them. The step from keys and a PRF to such streams is left out.
* (P3) All sharings of a wire hold one value. The adversary names the points of `C⁺` on each sharing: of the key at the start, modulo `q`
  and modulo `p`, and of the wires of a batch at its first pass. These and the values fix the points of all others.
* (P4) No memory is copied. `H'` is a random oracle with classical calls, apart from `H`.

Known streams and points are whole tables, and no cost is counted for them. A reading of the reduction as cheap is for forgers that
compute them from keys. What `Statement.Protocol` and `Statement.Wires` say on costs holds here too: tests on named values are cheap for
finite tables only, and the coins of a rule come from a sampler whose steps are not counted. The public rules of the engine (weights,
panels, `admits`, `lay` and `pos`) may be any functions, which parties and simulator both evaluate, so the reading also needs cheap rules.

**Slots.** The request of a run names the slots in which it reads its wires, and its name hashes them. Here each wire has a sharing in
each slot, and a party reads the point of a slot under the weight of this slot only. So no party refuses under (L2).
`Statement.Addresses` treats parties that hold fewer sharings and test (L2) as a run starts. The profile fixes which places are packed, so
under a profile with a packed place all preparers are online in each run.

**Departures from `proofs/exact-on-slots.md`.**
* Runs draw streams of their own and call an oracle of their own, apart from those of batches.
* The last digest of a batch is a fresh uniform value. The adversary may make any number of *offers* for a batch. Each names its
  values for the batch and the known masks and blinds of its attempts, and shows a digest, under which they stand. The batch goes on
  under one offer that came after its last join. This digest also stands for the name of the batch in labels.
* The name of a run holds attempts, gates and slots, and no address or digest of a carried part. A party reads the wires that the request
  of the batch binds to them. A request holds the message itself, and not the name of an earlier round of approval.
* A party refuses a request with more than `most` attempts or gates, or with an index of `2¹⁶` or more. Where the lists of slots are too
  short, it takes a fixed layout and the first slot.
* Replies and layouts are typed, so a party never gets a reply of another form or a layout that breaks the rule of the profile, and the
  oracle takes typed inputs. The sums of Verdict come in one act with the reply to their round, and the chain goes on over this round.
* A layout is fixed as the run starts and reads no reply. The rule of the profile binds the layouts of attempts and not the slots of
  gates. A layout names a slot for each number, and the lists may be longer than the request. The name hashes them whole, and a real
  request holds finitely many.
* The order inside bundles reads the packed places of the round and the home slots of the places of the ring. The four bits of a coefficient of `w₁` have one set of senders.
* The weight of a row does not read the places in doubt. The game is for one key and one set-up.

`front` holds the order of acts, which the parties and the simulator share. `parties` holds what honest parties compute. -/
noncomputable section
namespace ExactSeeds.SlotRuns
open Classical Finset Function Common
open SeedEngine (signed Sets)
open Protocol (State Local Run MayStart Started challenges topsIn settle)

namespace Engine
variable {Γ : Profile} (G : Engine Γ) (ρ : Rule)

/-! ## The oracle -/

/-- A request as the oracle gets it, with attempts and gates by digest and index, and with its slots. -/
structure Named where (msg : Bytes) (O S : Finset G.H) (attempts gates : List G.Tag) (again : Bool) (plan : G.Plan)
/-- Calls of `H'`: the name `g₀` of a run, and a step of the chain on a reply. -/
inductive Hash | name (x : G.Named) | chain (r : ℕ) (g : G.Dg) (e : G.Msg)
variable {G} in
@[reducible] def Hash.Ans : G.Hash → Type | .name _ => G.Dg | .chain .. => G.Dg × G.Coins
/-- The answers are uniform. -/
def uniform : (z : G.Hash) → PMF z.Ans
  | .name _ => (unif G.Dg : PMF G.Dg)
  | .chain .. => (unif (G.Dg × G.Coins) : PMF (G.Dg × G.Coins))

/-! ## The order of acts -/

/-- The message of a round at places that are not packed, toward each target the values of Verdict, and the points for bundles. -/
abbrev Sent := G.Msg × (G.H → G.Ver) × G.Packet
/-- An offer for the batch `b`: the adversary's values, its summands of the gates, and the known masks and blinds by index. -/
structure Offer where
  (b : ℕ) (z : ρ.Z) (named : ℕ → Vec 6 ℤ) (mask : ZMod (2 ^ 16) → Sets G.H Γ.f → G.One)
  (blind : ZMod (2 ^ 16) → Sets G.H Γ.f → Fin 3 → G.H → G.Blinds)
/-- What the adversary asks. `plain` passes on approvals, names, joins, spoils, closes, drops and restarts. `offer` shows a digest,
and `go` lets the batch go on under it. Each ask to join a batch drops its earlier offers. -/
inductive Ask
  | fix (known : G.Streams) (key : G.H → G.Wires)
  | plain (x : Protocol.Ask Γ.N ρ)
  | offer (y : G.Offer ρ)
  | go (g : G.Dg)
  | verdict (i : G.H) (b : ℕ) (pass : Bool) (points : G.H → G.Wires)
  | start (i : G.H) (r : RunReq Γ.N) (l : G.Plan)
  | approved (i : G.H) (n : ℕ) (y : G.Mac)
  | reply (i : G.H) (n : ℕ) (e : G.Msg) (y : Option G.Ver)
/-- What an ask shows. -/
inductive Answer
  | refused | stopped | plain (x : Protocol.Answer ρ) | digest (g : G.Dg) | macs (m : G.H → G.Mac) | sent (m : G.Sent)
/-- Public memory: the known streams, the named points, the requests of batches, the offers, the digests of batches that went on and
whether they have passed, and the open runs of each party, marked `true` once they have sent Top. -/
structure Mem where
  (known : Option G.Streams) (named : G.H → G.Wires) (reqs : List (BatchReq Γ.N)) (offers : G.Dg → Option (G.Offer ρ))
  (digest : ℕ → Option G.Dg) (passed : ℕ → Prop) (runs : G.H → List (Option (Bool × G.Sight)))
def Mem.start : G.Mem ρ := ⟨none, 0, [], fun _ => none, fun _ => none, fun _ => False, fun _ => []⟩
variable {G ρ}
/-- The known streams. -/
def Mem.streams (m : G.Mem ρ) : G.Streams := m.known.getD (Classical.arbitrary _)
def Mem.tag (m : G.Mem ρ) (x : Name) : G.Tag := ((m.digest x.1).getD (Classical.arbitrary _), x.2)
def Mem.naming (m : G.Mem ρ) (r : RunReq Γ.N) (l : G.Plan) : G.Named :=
  ⟨r.msg, r.O, r.S, r.attempts.map m.tag, r.gates.map m.tag, r.again, l⟩
/-- The first view of a run with the name `g`. The parts of an attempt are those that its batch names. -/
def Mem.first (m : G.Mem ρ) (r : RunReq Γ.N) (l : G.Plan) (g : G.Dg) : G.Sight :=
  ⟨r, l, [], 0, 0, g, Classical.arbitrary _, fun a =>
    let x := r.attempts[a]?
    let p := (x.bind fun x => (m.reqs[x.1]?).bind (·.attempts[x.2]?)).getD default
    ⟨x.getD default, p.1, p.2, default, (x.map m.tag).getD (Classical.arbitrary _), l.attempts.getD a (Classical.arbitrary _),
      fun _ => G.base, [], 0, ∅, 0, Classical.arbitrary _, 0⟩⟩
def Mem.put (m : G.Mem ρ) (i : G.H) (n : ℕ) (x : Option (Bool × G.Sight)) : G.Mem ρ :=
  { m with runs := update m.runs i ((m.runs i).set n x) }
/-- The points `y` replace those on the wires of batch `b`, or of the key. -/
def Mem.name (m : G.Mem ρ) (b : Option ℕ) (y : G.H → G.Wires) : G.Mem ρ :=
  { m with named := fun l c w => if Wire.batch c w = b then y l c w else m.named l c w }

/-- The offer `y` stands under the digest `g`, with its masks and blinds. -/
def Mem.offer (m : G.Mem ρ) (g : G.Dg) (y : G.Offer ρ) : G.Mem ρ :=
  { m with
    offers := update m.offers g (some y)
    known := some { m.streams with
      mask := fun x => if x.1 = g then y.mask x.2 else m.streams.mask x
      blind := fun x => if x.1 = g then y.blind x.2 else m.streams.blind x } }

variable (G ρ) in
/-- What stands behind the order of acts, with a state of type `τ`: the rules on items and runs, the MACs of a round of approval and
their test, the test of Verdict, and the message of a round. `last` is the answer of the rules to the newest reply. -/
structure Side (Q : Type) (R : Q → Type) (τ : Type) where
  rules : Protocol.Ask Γ.N ρ → τ → Prog Q R (Protocol.Answer ρ × τ)
  macs : G.Mem ρ → G.H → G.Sight → τ → Prog Q R ((G.H → G.Mac) × τ)
  admits : G.Mem ρ → G.H → G.Sight → G.Mac → τ → Prog Q R (Prop × τ)
  passes : G.Mem ρ → G.H → G.Sight → G.Ver → τ → Prog Q R (Prop × τ)
  sends : G.Mem ρ → G.H → G.Sight → (last : Protocol.Answer ρ) → τ → Prog Q R (G.Sent × τ)

section Front
variable {Q₀ Q τ : Type} {R₀ : Q₀ → Type} {R : Q → Type} (up : (y : Q₀) → Prog Q R (R₀ y))
  (oracle : (z : G.Hash) → Prog Q R z.Ans) (hash : Bytes → Prog Q R Out) (pk : Online.Key) (side : G.Side ρ Q R τ)
/-- Party `i` closes its run `n`. -/
def closes (m : G.Mem ρ) (i : G.H) (n : ℕ) (x : τ) : Prog Q R (G.Answer ρ × G.Mem ρ × τ) :=
  (fun y => (.stopped, m.put i n none, y.2)) <$> side.rules (.closeRun i n) x
/-- It sends the round of the view `u`. -/
def speaks (m : G.Mem ρ) (i : G.H) (n : ℕ) (u : G.Sight) (last : Protocol.Answer ρ) (x : τ) : Prog Q R (G.Answer ρ × G.Mem ρ × τ) :=
  (fun y => (.sent y.1, m.put i n (if u.Goes pk.2 then some (true, u) else none), y.2)) <$> side.sends m i u last x
/-- The order of acts. Calls to the oracles pass on. -/
def front : (x : (Q₀ ⊕ G.Hash) ⊕ G.Ask ρ) → G.Mem ρ × τ →
    Prog Q R (Two (Two R₀ Hash.Ans) (fun _ => G.Answer ρ) x × G.Mem ρ × τ)
  | .inl (.inl y), s => (·, s) <$> up y
  | .inl (.inr z), s => (·, s) <$> oracle z
  | .inr ask, (m, x) =>
    let no : Prog Q R (G.Answer ρ × G.Mem ρ × τ) := pure (.refused, m, x)
    match ask with
    | .fix known key => if m.known = none then pure (.plain .done, { m.name none key with known := some known }, x) else no
    | .plain ask =>
      let pass (m : G.Mem ρ) := (fun y => (.plain y.1, m, y.2)) <$> side.rules ask x
      match ask with
      | .approve .. | .spoil _ | .closeAttempt .. | .drop .. => pass m
      | .join _ b => pass { m with offers := fun g => (m.offers g).filter (·.b ≠ b) }
      | .name r => pass { m with reqs := m.reqs ++ [r] }
      | .closeRun i n => pass (m.put i n none)
      | .restart i => pass { m with runs := update m.runs i ((m.runs i).map fun _ => none) }
      | _ => no
    | .offer y => if m.known = none then no else (fun g => (.digest g, m.offer g y, x)) <$> sample (unif G.Dg)
    | .go g => match m.offers g with
      | some y => do
        match ← side.rules (.go y.b y.z y.named) x with
        | (.done, x) => pure (.plain .done, { m with digest := update m.digest y.b (some g) }, x)
        | (_, x) => pure (.refused, m, x)
      | none => no
    | .verdict i b pass points => do
      match ← side.rules (.verdict i b pass) x with
      | (.done, x) => pure (.plain .done,
          if pass ∧ ¬ m.passed b then { m.name (some b) points with passed := update m.passed b True } else m, x)
      | (_, x) => pure (.refused, m, x)
    | .start i r l =>
      if r.attempts.length ≤ G.most ∧ r.gates.length ≤ G.most ∧ ∀ y ∈ r.attempts ++ r.gates, y.2 < 2 ^ 16 then do
        match ← side.rules (.start i r) x with
        | (.done, x) =>
          let u := m.first r l (← oracle (.name (m.naming r l)))
          let n := (m.runs i).length
          let m := { m with runs := update m.runs i (m.runs i ++ [some (false, u)]) }
          if Γ.approval ∧ !r.again then (fun y => (.macs y.1, m, y.2)) <$> side.macs m i u x
          else speaks pk side m i n u .done x
        | (_, x) => pure (.refused, m, x)
      else no
    | .approved i n y => match (m.runs i)[n]? with
      | some (some (false, u)) => do
        let (ok, x) ← side.admits m i u y x
        if ok then do speaks pk side m i n u .done (← side.rules (.approved i n) x).2 else closes side m i n x
      | _ => no
    | .reply i n e y => match (m.runs i)[n]? with
      | some (some (true, u)) => do
        let (ok, x) ← if u.check pk.2 = none then pure (True, x) else y.elim (pure (False, x)) (side.passes m i u · x)
        if ¬ ok then closes side m i n x else do
          let e := u.keep pk.2 e
          let y : G.Dg × G.Coins ← oracle (.chain (u.round + 1) u.g e)
          if u.Stops pk.2 y.2 then closes side m i n x else do
            let ch ← challenges Γ hash pk u.req (u.view ++ [u.said pk.2 e])
            let (last, x) ← (u.replies pk.2 e ch).foldlM (fun s z => side.rules (.reply i n z) s.2) (.done, x)
            let v := u.next pk.2 e ch y
            if v.step pk.2 = .stop then pure (.stopped, m.put i n none, x) else speaks pk side m i n v last x
      | _ => no
end Front

/-! ## What a party computes -/

section Compute
variable (A : Mat) (t₀ : Vec 6 Fq) (w : G.Wires) (t : G.Streams) (u : G.Sight)
/-- The weighted term of `j` at a place of this round that is not packed, from its points `w`: `pr(Σ_s L_{j,s} φ_s(j))`. -/
def weighted (j : G.H) (a : ℕ) (x : G.Spot) : x.V :=
  x.pr (∑ s, x.pts.weight (x.slot s) (u.senders t₀ a x) j * (u.seen a).term A (hand w t (u.seen a).tag (some j)) u.one x s)
/-- The signed pads of `j` with the other senders that `D` holds. -/
def padding (D : Finset G.H) (j : G.H) : G.Msg := fun a x =>
  ∑ l ∈ (u.senders t₀ a x).erase j ∩ D, signed j l (t.pad (u.round + 1 : ℕ) u.g s(j, l) a x)
/-- The point of `j` for a bundle: `Σ_s I_s(p_j) Σ_b θ_b (φ_{s,b}(j) - μ_{s,b}(j))` plus its cover. -/
def packet (j : G.H) : G.Packet := fun c n =>
  ∑ s, (G.slots c).basis s ((G.pts c).x j) *
      u.joined t₀ c n (fun a x => (u.seen a).part A (hand w t (u.seen a).tag (some j)) c x s) s +
    (G.slots c).cover u.req.O {B ∈ G.family | B ⊆ u.req.O} (t.cover (u.round + 1 : ℕ) u.g · c n) j
/-- `Σ_s L_{j,s} Σ_i b_{v,i}(j) Δ_{i,s}(j)`, for the check `k` on the attempt at position `a`. A blind has the same pieces in all slots. -/
def blinded (k : Check) (a : ℕ) (v j : G.H) (c : Rg) : G.K c :=
  let s := u.seen a
  ∑ n, (G.ptsK c).weight (G.slotK c n) u.req.O j *
    ∑ i, drawn (G.ptsK c) (G.slotK c n) (some j) (fun U => t.blind s.tag U (position k) v c i) *
      s.tested A (hand w t s.tag (some j)) u.one k u.last c i n
/-- The signed pads of Verdict toward `v`, of `j` with the other online parties that `D` holds. -/
def sealing (D : Finset G.H) (v j : G.H) : G.Ver := fun c => ∑ l ∈ u.req.O.erase j ∩ D, signed j l (t.verdict u.g v s(j, l) c)
/-- The rings in which the Verdict of this round runs. -/
def Sight.Tests (c : Rg) : Prop := ∃ k a, u.check t₀ = some (k, a) ∧ Uses Γ (Γ.short u.req) k c
/-- `m^v_j`, the value of Verdict from `j` toward `v`, on the coordinates that Verdict keeps. -/
def toward (v j : G.H) : G.Ver := fun c =>
  if u.Tests t₀ c then G.cut c (((u.check t₀).map fun y => blinded A w t u y.1 y.2 v j c).getD 0) + sealing t u univ v j c else 0
/-- The message of `j`. It never sends `m^j_j`. -/
def message (j : G.H) : G.Sent :=
  (fun a x => if j ∈ u.senders t₀ a x ∧ ¬ x.Packed then weighted A t₀ w t u j a x + padding t₀ t u univ j a x else 0,
    fun v => if v ∈ u.req.O.erase j then toward A t₀ w t u v j else 0,
    fun c n => if j ∈ u.req.O ∧ (u.bundle t₀ c n).Nonempty then packet A t₀ w t u j c n else 0)
end Compute

section Parties
variable (ρ) {Q : Type} {R : Q → Type} (C : Finset G.H) (cap : ℕ) (hash : Bytes → Prog Q R Out) (a : Rho × Mat) (s : Pair)
/-- The rules of `Protocol.host` on items and runs. A party takes each reply and each approval that passes its own test. The game marks
a message as signed only if all honest approvers have started a run on it, and a pair as given only if all honest online parties have
started its run. -/
def memory : Protocol.Ask Γ.N ρ → State Γ.N (Held ρ) → Prog Q R (Protocol.Answer ρ × State Γ.N (Held ρ)) := fun ask st =>
  let pk : Online.Key := (a, image a.2 s)
  let val : Values Q R Γ.N ρ (Held ρ) := trueValues Γ.N ρ Γ.σ a.2 s
  let put (i : G.H) (p : Local Γ.N) : State Γ.N (Held ρ) := { st with party := update st.party i p }
  let settles (r : RunReq Γ.N) (test : Prop) (st : State Γ.N (Held ρ)) : Prog Q R (Protocol.Answer ρ × State Γ.N (Held ρ)) :=
    if test then (.done, ·) <$> settle Γ ρ val r st else pure (.done, st)
  match ask with
  | .start i r => if i ∉ C ∧ MayStart Γ st i r then
      let p := st.party i
      let st := put i { p with
        ready := fun a => if a ∈ r.attempts then false else p.ready a
        hold := fun k x => if k = .gate ∧ x ∈ r.gates then .locked p.runs.length else p.hold k x
        runs := p.runs ++ [⟨r, !Γ.approval || r.again, [], true⟩] }
      settles r (if Γ.approval then r.again ∧ ∃ r' : RunReq Γ.N, (r'.msg, r'.O, r'.S) = (r.msg, r.O, r.S) ∧ Started Γ C st r.S r'
        else Started Γ C st (if Γ.fixed then r.S else r.O) r) st
    else pure (.refused, st)
  | .approved i n => match (st.party i).runs[n]? with
    | some ⟨r, false, v, true⟩ => settles r (Started Γ C st r.S r) (put i { st.party i with
        runs := (st.party i).runs.set n ⟨r, true, v, true⟩, tokens := (r.msg, r.O, r.S) :: (st.party i).tokens })
    | _ => pure (.refused, st)
  | .reply i n x => match (st.party i).runs[n]? with
    | some ⟨r, true, v, true⟩ => do
      let c ← challenges Γ hash pk r (v ++ [x])
      let step := ExactSeeds.step Γ r (fun a => scale (c a).2 (low pk.2)) (v ++ [x])
      let st := put i ((st.party i).act Γ n ⟨r, true, v ++ [x], true⟩ step)
      match step with
      | .release b => do
        let (z, _) ← val.release (r.attempts.getD b default) (c b).2 st.values
        let pair := (r.msg, assemble a.2 pk.2 (topsIn v b) (c b).1 (c b).2 z)
        pure (.done, { st with given := if Started Γ C st r.O r then pair :: st.given else st.given })
      | _ => pure (.done, st)
    | _ => pure (.refused, st)
  | ask => Protocol.host (Q₀ := Empty) (R₀ := fun _ => Unit) Γ ρ C cap (·.elim) hash pk val (.inr ask) st
/-- The honest parties, with the hidden streams `hid`. Each reads its own points only. -/
def parties (hid : G.Streams) : G.Side ρ Q R (State Γ.N (Held ρ)) :=
  let t (m : G.Mem ρ) := hid.mix C m.streams
  let own (m : G.Mem ρ) (st : State Γ.N (Held ρ)) (j : G.H) := wires (Wire.value a.2 s st.values) m.named (some j)
  { rules := memory ρ C cap hash a s
    macs m i u st := pure (fun v => if i ∈ u.req.S ∧ v ∈ u.req.O.erase i then (t m).mac u.g i v else 0, st)
    admits m i u y st := pure (y = ∑ j ∈ u.req.S.erase i, (t m).mac u.g j i, st)
    passes m i u y st := pure (∀ c, u.Tests (image a.2 s) c → y c + toward a.2 (image a.2 s) (own m st i) (t m) u i i c = 0, st)
    sends m j u _ st := pure (message a.2 (image a.2 s) (own m st j) (t m) u j, st) }
end Parties

/-! ## The game -/

section Game
variable (G ρ) (W : World) (C : Finset G.H) (cap : ℕ)
/-- A program that calls the oracles, `H'` among them, or acts as the coordinator, the network and the corrupt parties. -/
abbrev Caller := Prog ((W.Q ⊕ G.Hash) ⊕ G.Ask ρ) (Two (Two W.R Hash.Ans) fun _ => G.Answer ρ)
/-- The result of a program, the signed messages, and the pairs for which an honest party has reached Release. -/
abbrev Ends (α : Type) := α × List Bytes × List (Bytes × Sig)
/-- A program against the parties on slots, under the key `s`. -/
def onShares {α : Type} (a : Rho × Mat) (s : Pair) (B : G.Caller ρ W α) : W.Prog (Ends α) := do
  let hid ← sample (unif G.Streams)
  let up (y : W.Q) := call (R := Two W.R (Hash.Ans (G := G))) (Sum.inl y)
  let hash (x : Bytes) := (W.hash x).via up
  aside G.uniform ((fun y => (y.1, y.2.2.signed, y.2.2.given)) <$>
    B.serve (front up (fun z => call (R := Two W.R Hash.Ans) (Sum.inr z)) hash (a, image a.2 s) (parties ρ C cap hash a s hid))
      (Mem.start G ρ, State.start (Held.empty ρ)))
abbrev Forger := Online.Key → G.Caller ρ W (Bytes × Sig)
/-- The forger wins with a signature that the stock verifier accepts, on a message that is not signed (ordinary game), or with a
pair for which no honest party has reached Release (strong game). -/
def game (strong : Bool) (B : G.Forger ρ W) : W.Prog Prop := do
  let a ← W.matrix; let s ← sample Stock.key
  let ((m, σ), signed, given) ← G.onShares ρ W C cap a s (B (a, image a.2 s))
  pure ((← accepts W.hash 55 (.of a (image a.2 s)) m σ) ∧ if strong then (m, σ) ∉ given else m ∉ signed)
end Game
end Engine
end ExactSeeds.SlotRuns
