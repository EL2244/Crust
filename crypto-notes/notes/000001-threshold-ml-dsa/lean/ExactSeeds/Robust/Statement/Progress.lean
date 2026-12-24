import ExactSeeds.Robust.Statement.Standard
import ExactSeeds.Robust.Statement.Completes
/-! # The robust form on points: progress beside cheaters, over ideal batches

An honest coordinator runs one attempt at a time against the parties of `Robust/Statement/Parties`. A fixed set `C` of at most `f` holders is
faulty. One program speaks for them. It hears each request and the answers of the honest holders before it answers, it may send
anything or nothing, it calls `H'`, and it may know the key. Links are ideal and timely: each honest holder answers, also outside the online
set, where an account needs its value, approves each message and keeps its state. Signatures on summaries, streams and tags on links are
ideal and carry no term. The claims follow Theorem 4 of `proofs/exact-robust.md`.

For each attempt a rule gives the online set and the message from the reports so far. The coordinator has one batch make the attempt and
another a gate, and runs the attempt. It audits a refused attempt at once, and asks for accounts after a failed check, audit or Release.
It names a sender whose reveal does not open its commitment, a prover whose polynomial is not zero at its point, and a holder whose
value is off. It counts a party as late if a message that it needs is missing. In step 4 of an account this is each holder that gives no value,
and the prover if a ring has no polynomial that fits. The coordinator of that file waits in this case, which does not occur under the premises.
The claims bound blame from above only, so none shows that a silent holder is counted late.

**Limits.**
* Batches are ideal and always end, so part (b) is not here. The known streams of words and accounts and the points of `C⁺` on the key are
  fixed at the start. What cheaters name for a batch reads the reports so far and nothing else, where
  `Realizes` lets it read all that has shown. Each holder has points on all outputs of ready batches, as `Robust/Statement/Parties` says.
* Parts are not carried, each attempt takes a new gate, each audit has one attempt and comes before the next run, and the preparers of
  both batches are the online set. So the counts `a = 2` and `a = 8` of part (e) and the mean number of runs are not claimed.
* The rule for the online set is free in `Progress`. `Struck` is part (d) for the rule that strikes each blamed party, with no queue.
* A message of another form makes its sender late, where that file names it. The holders test the signature on a summary, where that file has the
  coordinator test it too. A faulty prover counts as having signed each admitted summary, so it is never late for a missing signature. Named
  holders are still asked. All online parties send bare points, and cheaters hear them. Accounts run one after another.
* The caps must admit each account on rounds of one attempt that hold each place once (`Serves`). This still asks more than one account of the
  coordinator needs, which lies under one check, audit or Release.
* The coordinator also gives the list of an audit to the members, whose test is its own, so that `bound` pays for its verdict.
* It finds the polynomial of an account, and `f + 1` points after a failed Release, by a choice among all candidates. No cost is counted for
  this. A search over all sets takes up to `2^22.3` runs of Verify for `f + 1 = 13` among 25, `2^31.7` among 37 and far more for larger `f`, and
  decoding at degree `f` is not modelled. -/
noncomputable section
namespace ExactSeeds.Robust
open Classical Finset Function Common
open SeedEngine (Sets)
open RobustTools (Checks)
open Shares (Rg)
open LowerBounds.Exact (fixedHash)
open scoped Polynomial BigOperators

namespace Engine
variable {Γ : Profile} {G : Engine Γ} {ρ : Rule}
/-- How an attempt ends: with a signature from the points that were asked for, with one from other points, with a refusal whose audit has
passed, given up before Release, or with no signature after Release. -/
inductive Fate | signed (σ : Sig) | mended (σ : Sig) | refused | lost | failed
variable (G) in
/-- The parties that are named or late. -/
structure Blame where (named late : Finset G.H)
variable (G) in
/-- The request of the run, the fate of its attempt, and the blame. -/
structure Report where (req : Request Γ) (fate : Fate) (blame : G.Blame)
variable (G ρ) in
/-- What the faulty parties hear: the request to each holder, and the answers of the honest ones. -/
abbrev Cue := (G.H → Option (G.Ask ρ)) × (G.H → G.Answer ρ)
variable (G ρ) in
/-- The faulty parties, with a state. The answer `refused` stands for silence. -/
structure Cheaters where
  σ : Type
  start : σ
  act : G.Cue ρ → σ → Prog G.Hash Hash.Ans ((G.H → G.Answer ρ) × σ)
variable (G ρ) in
/-- What is fixed for one attempt: the online set, the message, the slot, the layout, and what cheaters name for the two batches: values,
summands of the gate, known masks and blinds, and the points of `C⁺`. -/
structure Job where
  (O : Finset G.H) (msg : Bytes) (slot : G.Sl) (lay : G.Lay) (z z' : ρ.Z) (named : ℕ → Vec 6 ℤ)
  (mask : ZMod (2 ^ 16) → Sets G.H Γ.f → G.One) (blind : ZMod (2 ^ 16) × Fin 4 → (c : Rg) → Option G.Sl → Sets G.H Γ.f → G.K c)
  points : G.H → G.Wires

section Chair
variable (H : Bytes → Out) (E : Rho → Mat) (pk : Online.Key)
variable (G ρ) in
/-- A program of the coordinator. It calls `H'` and honest holders, or lets the faulty parties speak. -/
abbrev Chair := Prog ((((World.plain H E).Q ⊕ G.Hash) ⊕ G.Ask ρ) ⊕ G.Cue ρ)
  (Two (Two (Two (World.plain H E).R Hash.Ans) fun _ => G.Answer ρ) fun _ => G.H → G.Answer ρ)
def hashes (z : G.Hash) : G.Chair ρ H E z.Ans := call (R := Two (Two (Two _ Hash.Ans) fun _ => G.Answer ρ) _) (.inl (.inl (.inr z)))
def ask (x : G.Ask ρ) : G.Chair ρ H E (G.Answer ρ) := call (R := Two (Two (Two _ Hash.Ans) fun _ => G.Answer ρ) _) (.inl (.inr x))
def cue (q : G.Cue ρ) : G.Chair ρ H E (G.H → G.Answer ρ) :=
  call (R := Two (Two (Two _ Hash.Ans) fun _ => G.Answer ρ) fun _ => G.H → G.Answer ρ) (.inr q)
/-- A request on the game itself, which the faulty parties hear with its answer. -/
def tell (x : G.Ask ρ) : G.Chair ρ H E (G.Answer ρ) := do
  let y ← ask H E x
  let _ ← cue H E (fun _ => some x, fun _ => y)
  pure y
/-- One request to each member of `S`. Only the links read `C`. -/
def toAll (S : Finset G.H) (x : G.H → G.Ask ρ) : G.Chair ρ H E (G.H → G.Answer ρ) := do
  let o ← each Γ.N fun j => if j ∈ S \ G.corrupt then ask H E (x j) else pure .refused
  let o' ← cue H E (fun j => if j ∈ S then some (x j) else none, o)
  pure fun j => if j ∈ G.corrupt then o' j else o j

/-! ## Accounts -/

/-- The account of `j` on the items `l`. The coordinator forms statement and summary from the messages that it holds, with the coins from
`H'`. In each ring it takes a polynomial of degree `f` on which `2f + 1` values lie, where the own value of `j` is zero, and names each holder
whose value is off. So it names `j` if the polynomial is not zero at its point. Each holder with no value is late, and `j` is late if a ring
has no such polynomial. -/
def account (m : G.Mem ρ) (j : G.H) (l : G.Items ℕ) : G.Chair ρ H E G.Blame := do
  let S := m.claim pk.1.2 pk.2 j l
  let st : G.Dg ← hashes H E (.claim j (fun c => (l c).filterMap fun y => (m.trail j)[y.1]?.map (·.u.g, y.2)) S)
  match (← toAll H E {j} (.account · l)) j with
  | .proved (some t) => do
    match ← Checks.talk S (fun r g e => hashes H E (.fold r g e)) (fun s => pure ((t[s.length]?.map (·.1)).getD 0)) (Checks.depth S + 2) st [] with
    | some t => do
      let o ← toAll H E (univ.erase j) (.answer · (summary j st S t))
      let value (i : G.H) (c : Rg) : Option (G.K c) := if i = j then some 0 else match o i with | .value y => some (y c) | _ => none
      let Fits (c : Rg) (g : (G.K c)[X]) := g.natDegree ≤ Γ.f ∧ 2 * Γ.f + 1 ≤ #{i | value i c = some (g.eval ((G.ptsK c).x i))}
      pure ⟨{i | ∃ c, ∃ y ∈ value i c, (∃ g, Fits c g) ∧ y ≠ (epsilon (Fits c)).eval ((G.ptsK c).x i)},
        {i | ∃ c, value i c = none ∨ i = j ∧ ¬ ∃ g, Fits c g}⟩
    | none => pure ⟨∅, {j}⟩
  | _ => pure ⟨∅, {j}⟩
/-- The accounts of all members of `S`. -/
def accountsOf (m : G.Mem ρ) (S : Finset G.H) (l : G.H → G.Items ℕ) : G.Chair ρ H E G.Blame :=
  S.toList.foldlM (fun b j => (fun b' => ⟨b.named ∪ b'.named, b.late ∪ b'.late⟩) <$> account H E pk m j (l j)) ⟨∅, ∅⟩
/-- The items of `j` that meet a test on the view of their round. -/
def Mem.items (m : G.Mem ρ) (j : G.H) (p : G.Sight → (c : Rg) → Option (G.Elem c) → Prop) : G.Items ℕ := fun c =>
  (m.trail j).zipIdx.flatMap fun y => (univ.filter (p y.1.u c)).toList.map (y.2, ·)
/-- The element was sent under the test `x`, in its levels or at Open, or it is the entry in its tally. Bare points count for the members
that were asked. -/
def Under (x : G.Test) (asked : Prop) (u : G.Sight) (c : Rg) : Option (G.Elem c) → Prop
  | none => u.check pk.2 = some x ∧ x.Uses c
  | some e => u.Sends pk.2 e ∧ match e with
    | .level .. | .opened _ => x.Folds c ∧ u.au = x.au ∧ ((u.folding pk.2).seen 0).tag = (x.seen 0).tag
    | e => ((∃ y, e = .bare y) → asked) ∧ ∃ y ∈ u.places pk.2 e, ∃ i, x.covers i c y.2 ∧ (x.seen i).tag = (u.seen y.1).tag

/-! ## Rounds -/

variable (panel : Finset G.H)
/-- The reply from the messages `y`: a coordinate of a decoded bundle, of a sum, or of the value that the points of the panel give. -/
def gather (u : G.Sight) (y : G.H → G.Packet) : G.Msg := u.keep pk.2 fun a => fun
  | .plain c x =>
    if Packs c x then G.coord c (u.pos pk.2 c (a, x)).2 ((G.slots c).decode u.O (y · c (.packed (u.pos pk.2 c (a, x)).1)) (u.home c (a, x)))
    else if Sums c x then G.coord c (u.line pk.2 c (a, x)).2 (∑ j ∈ u.O, y j c (.summed (u.line pk.2 c (a, x)).1))
    else G.coord c 0 ((G.slots c).decode panel (y · c (.bare x)) (u.home c (a, x)))
  | .level _ c n i => ∑ j ∈ u.O, y j c (.level n i)
  | .opened _ c s => ∑ j ∈ u.O, y j c (.opened s)
/-- The coordinator notes the answers `o` on the view `u`, as each member does. -/
def Mem.note (m : G.Mem ρ) (u : G.Sight) (o : G.H → G.Answer ρ) : G.Mem ρ :=
  { m with trail := fun j =>
      let n := (m.tasks u.au j).length - 1
      if j ∉ u.O then m.trail j else
      match o j with
      | .sent y _ => m.trail j ++ [⟨n, u, y, none⟩]
      | .revealed z => (m.trail j).map (fun w =>
          if w.n = n ∧ w.u.au = u.au ∧ w.u.round + 1 = u.round then { w with entry := some z.1 } else w) ++ [⟨n, u, 0, none⟩]
      | _ => m.trail j }
/-- Release. If the points of the panel give no signature that Verify accepts, their senders account for them, and the coordinator takes any
`f + 1` points that give one. -/
def release (m : G.Mem ρ) (u : G.Sight) (msg : Bytes) (y : G.H → Option G.Packet) : G.Chair ρ H E (Fate × G.Blame) :=
  let s := u.seen 0
  let sig (P : Finset G.H) : Sig := assemble pk.1.2 pk.2 s.tops s.ct s.c fun i =>
    G.slotsQ.decode P (fun j => (y j).getD 0 .long (.bare (.release i))) s.slot
  let Gives (P : Finset G.H) :=
    P ⊆ u.O ∧ #P = Γ.f + 1 ∧ (∀ j ∈ P, y j ≠ none) ∧ accepts (fixedHash H) 55 (.of pk.1 pk.2) msg (sig P) = pure True
  if Gives panel then pure (.signed (sig panel), ⟨∅, ∅⟩) else do
    let b ← accountsOf H E pk m {j ∈ panel | y j ≠ none} (m.items · fun v _ e => v = u ∧ ∃ e' ∈ e, u.Sends pk.2 e')
    pure (if ∃ P, Gives P then .mended (sig (epsilon Gives)) else .failed, ⟨b.named, b.late ∪ {j ∈ panel | y j = none}⟩)
/-- The rounds of the newest run or audit, from the view `u` and the answers `o` on it, where `h` holds the test and the commitments of the round
before. They end with a fate, or with none at a refusal and at an audit that passes, and with the last view. -/
def rounds (msg : Bytes) : ℕ → G.Mem ρ → G.Sight → (G.H → G.Answer ρ) → Option G.Test × (G.H → Option G.Dg) →
    G.Chair ρ H E (Option (Fate × G.Blame) × G.Mem ρ × G.Sight)
  | 0, m, u, _, _ => pure (some (.lost, ⟨∅, ∅⟩), m, u)
  | left + 1, m, u, o, h =>
    let m := m.note u o
    let lost (b : G.Blame) : G.Chair ρ H E (Option (Fate × G.Blame) × G.Mem ρ × G.Sight) := pure (some (.lost, b), m, u)
    let onward (e : G.Msg) (root : Option G.Dg) (list : Option (G.H → G.Shown)) (h : Option G.Test × (G.H → Option G.Dg)) :
        G.Chair ρ H E (Option (Fate × G.Blame) × G.Mem ρ × G.Sight) := do
      let o ← toAll H E u.O fun j => .reply j u.au ((m.tasks u.au j).length - 1) e root list
      let ch : ℕ → Bytes × Chal ← match u.task with
        | .run r _ => challenges (fun x => pure (H x)) pk r (u.view ++ [u.said pk.2 e])
        | .audit _ => pure fun _ => ([], 0)
      let v := u.next pk.2 e ch (← hashes H E (.chain (u.round + 1) u.g e))
      if v.step pk.2 = .stop then pure (none, m, v) else rounds msg left m v o h
    if u.Reveals pk.2 then do
      let shown (j : G.H) : Option G.Shown := match o j with | .revealed z => some z | _ => none
      let leaf : G.H → Option G.Dg ← each Γ.N fun j => (shown j).elim (pure none) fun z => some <$> hashes H E (.tally (.commit u.prev j z.1 z.2))
      let b : G.Blame := ⟨{j ∈ u.O | shown j ≠ none ∧ leaf j ≠ h.2 j}, {j ∈ u.O | shown j = none}⟩
      let list (j : G.H) : G.Shown := (shown j).getD (0, Classical.arbitrary _)
      if b.named ∪ b.late ≠ ∅ then lost b else
      if ∀ c, (∃ x ∈ h.1, x.Uses c) → ∑ j ∈ u.O, (list j).1 c = 0 then onward 0 none (some list) (none, fun _ => none) else do
        let _ ← toAll H E u.O fun j => .reply j u.au ((m.tasks u.au j).length - 1) 0 none (some list)
        lost (← accountsOf H E pk m u.O fun j => m.items j fun v c e => ∃ x ∈ h.1, Under pk x (j ∈ panel) v c e)
    else
      let sent (j : G.H) : Option (G.Packet × Option G.Dg) :=
        match o j with | .sent y d => if u.check pk.2 ≠ none ∧ d = none then none else some (y, d) | _ => none
      match u.step pk.2 with
      | .release _ => (fun r => (some r, m, u)) <$> release H E pk panel m u msg fun j => (sent j).map (·.1)
      | s => do
        let needed := match s with | .low .. | .band .. => panel | _ => u.O
        let d (j : G.H) : Option G.Dg := if j ∈ u.O then (sent j).bind (·.2) else none
        if ∃ j ∈ needed, sent j = none then lost ⟨∅, {j ∈ needed | sent j = none}⟩ else do
          let root : Option G.Dg ← if u.check pk.2 = none then pure none else some <$> hashes H E (.tally (.root u.g d))
          onward (gather pk panel u fun j => ((sent j).map (·.1)).getD 0) root none (u.check pk.2, d)

/-! ## Attempts in turn -/

/-- The next batch is named and joined, goes on, and all honest preparers become ready. -/
def batch (m : G.Mem ρ) (x : G.Job ρ) (q : BatchReq Γ.N) (z : ρ.Z) (named : ℕ → Vec 6 ℤ) : G.Chair ρ H E (G.Mem ρ) := do
  let b := m.reqs.length
  let _ ← tell H E (.plain (.name q))
  let _ ← toAll H E q.prep fun j => .plain (.join j b)
  match ← tell H E (.offer ⟨b, z, named, x.mask, x.blind⟩) with
  | .digest g => do
    let _ ← tell H E (.go g)
    let _ ← toAll H E q.prep (.verdict · b true x.points)
    pure { m with reqs := m.reqs ++ [q], digest := update m.digest b (some g) }
  | _ => pure m
/-- One attempt: the approval, two batches, the run, a close, and the audit of a refusal. -/
def serve (m : G.Mem ρ) (x : G.Job ρ) : G.Chair ρ H E (G.Report × G.Mem ρ) := do
  let O := x.O
  let b := m.reqs.length
  let panel := (O.toList.take (Γ.f + 1)).toFinset
  let opened (au : Bool) (m : G.Mem ρ) := O.toList.foldl (fun m j => m.add au j) m
  let _ ← toAll H E O fun j => .plain (.approve j x.msg)
  let m ← batch H E m x ⟨O, none, 1, 1, 0, [((b, 0), (b, 0))]⟩ x.z 0
  let m ← batch H E m x ⟨O, none, 0, 0, 1, []⟩ x.z' x.named
  let r : Request Γ := ⟨x.msg, O, [(b, 0)], [(b + 1, 0)], fun _ => x.slot, fun _ => x.slot⟩
  let o ← toAll H E O (.start · r [x.lay])
  let (y, m, v) ← rounds H E pk panel x.msg (G.levels #O .one + 18) (opened false m)
    (m.first r [x.lay] (← hashes H E (.name (m.naming r [x.lay])))) o (none, fun _ => none)
  let _ ← toAll H E O fun j => .plain (.closeRun j ((m.tasks false j).length - 1))
  match y with
  | some y => pure (⟨r, y.1, y.2⟩, m)
  | none => do
    let o ← toAll H E O (.audit · [(b, 0)])
    let g : G.Dg × G.Coins ← hashes H E (.audit [((v.seen 0).tag, v.g)])
    let (y, m, _) ← rounds H E pk panel x.msg (G.levels #O .audit + 4) (opened true m) (auditing pk.2 (⟨r, v.view, 0⟩, v.g, v.seen 0) [] g) o
      (none, fun _ => none)
    pure (y.elim ⟨r, .refused, ⟨∅, ∅⟩⟩ fun y => ⟨r, y.1, y.2⟩, m)
/-- `n` attempts in turn, where `next` gives each job from the reports so far. -/
def chair (known : G.Streams) (key : G.H → G.Wires) (next : List G.Report → G.Job ρ) (n : ℕ) : G.Chair ρ H E (List G.Report) := do
  let _ ← tell H E (.fix known key)
  Prod.fst <$> (List.range n).foldlM (fun s _ => (fun y => (s.1 ++ [y.1], y.2)) <$> serve H E pk s.2 (next s.1)) ([], Mem.start G ρ)
/-- The coordinator and the faulty parties as one program. -/
def beside {α : Type} (A : G.Cheaters ρ) (P : G.Chair ρ H E α) : G.Caller ρ (.plain H E) α :=
  Prod.fst <$> P.serve (fun
    | .inl z, s => (·, s) <$> call z
    | .inr q, s => (A.act q s).via fun z => call (R := Two (Two _ Hash.Ans) fun _ => G.Answer ρ) (.inl (.inr z))) A.start
end Chair

/-- The view is on one attempt: a run with one attempt, or an audit of one. -/
def Sight.Single (u : G.Sight) : Prop := match u.task with | .run r _ => r.attempts.length = 1 | .audit l => l.length = 1
/-- Two views hold one place, or they commit to tests at one position of blinds. -/
def Sight.Clash (t : Vec 6 Fq) (u v : G.Sight) : Prop :=
  (∃ a x, u.Holds t a x ∧ v.Holds t a x) ∨ ∃ x ∈ u.check t, ∃ x' ∈ v.check t, x.use = x'.use
/-- Items as the coordinator forms them. In each ring `j` has sent each item, none stands twice, and their rounds number at most `n`. Each of these
rounds is on one attempt, and no two of them clash. -/
def Mem.Forms (m : G.Mem ρ) (t : Vec 6 Fq) (j : G.H) (n : ℕ) (l : G.Items ℕ) : Prop := ∀ c,
  (l c).Nodup ∧ #((l c).map (·.1)).toFinset ≤ n ∧ ∀ y ∈ l c, m.Has t j c y ∧
    ∀ z ∈ (m.trail j)[y.1]?, z.u.Single ∧ ∀ y' ∈ l c, ∀ z' ∈ (m.trail j)[y'.1]?, z.u.Clash t z'.u → y.1 = y'.1
/-- The caps of the profile admit each statement on such items. -/
def Serves (G : Engine Γ) (n : ℕ) : Prop := ∀ (ρ : Rule) (A : Mat) (t : Vec 6 Fq) (m : G.Mem ρ) (j : G.H) (l : G.Items ℕ),
  m.Forms t j n l → Capped (m.claim A t j l)
/-- Parts (a) and (c) for one report, on the nonces `h` that batches drew and the pairs for which an honest party has entered Release. Only
faulty parties are named or late. So honest holders answer in each account, and the account of an honest prover ends with a fit in each ring.
If the attempt signs, Verify accepts, the stock pass on its nonce passes too, and the output of this
pass is given and has the same `c~`. With no faulty party online the signature is this output. Else it may also be an earlier given signature
with this `c~` or a strong forgery, and no claim here bounds these two. A refusal is one of the stock pass, or a part
overflows. An attempt is given up, or needs other points at Release, only if a member of its online set is named or late. -/
def Report.Fair (H : Bytes → Out) (a : Rho × Mat) (s : Pair) (given : List (Bytes × Sig)) (h : Held ρ) (y : G.Report) : Prop :=
  let n := h.nonce (y.req.name 0)
  let stock := digest (fixedHash H) (.of a (image a.2 s)) y.req.msg >>= fun mu => pass (fixedHash H) a.2 s mu n
  let Signs (σ : Sig) := accepts (fixedHash H) 55 (.of a (image a.2 s)) y.req.msg σ = pure True ∧
    ∃ σ', stock = pure (some σ') ∧ (y.req.msg, σ') ∈ given ∧ σ.ct = σ'.ct ∧ (Disjoint y.req.O G.corrupt → σ = σ')
  let Event := ¬ Disjoint (y.blame.named ∪ y.blame.late) y.req.O
  y.blame.named ∪ y.blame.late ⊆ G.corrupt ∧ match y.fate with
    | .signed σ => Signs σ
    | .mended σ => Signs σ ∧ Event
    | .refused => stock = pure none ∨ Γ.σ.Over (leakW (a.2.app (modq n)) 0) (leakY n 0)
    | .lost => Event
    | .failed => False
/-- The attempt is given up, or needs other points at Release. -/
def Report.Event (y : G.Report) : Bool := match y.fate with | .signed _ | .refused => false | _ => true
/-- All holders that no report blames, or all holders if fewer than `2f + 1` are left. -/
def strike (l : List G.Report) : Finset G.H :=
  let O : Finset G.H := {j | ∀ y ∈ l, j ∉ y.blame.named ∪ y.blame.late}
  if 2 * Γ.f + 1 ≤ #O then O else univ
/-- The premises of `Progress`: a valid setting, caps that admit the accounts, a short key, and jobs with `2f + 1` or more online parties, admitted
messages and summands in range. -/
structure Able (G : Engine Γ) (cap : ℕ) (s : Pair) (next : List G.Report → G.Job ρ) (runs : ℕ) : Prop where
  (fits : G.Fits) (most : 0 < G.most) (serves : ∀ T, G.Serves (G.levels T .one + G.levels T .audit + 20))
  (short : size s.1 ≤ 4 ∧ size s.2 ≤ 4) (room : runs ≤ cap)
  jobs : ∀ l, 2 * Γ.f + 1 ≤ #(next l).O ∧ Γ.admits (next l).msg ∧ ∀ g p, 0 ≤ (next l).named g p ∧ (next l).named g p ≤ Γ.f * 1023
/-- The program keeps to the counts `n`, with `h` calls of `H'` and `k` asks. -/
def Counted {W : World} {α : Type} (B : G.Caller ρ W α) (n : Counts) (h k : ℕ) : Prop :=
  n.Bound B ∧ B.Calls (fun | .inl (.inr _) => true | _ => false) h ∧ B.Calls Sum.isRight k
/-- The terms of `Progress`, for `Q` calls of `H'`. -/
def slack (G : Engine Γ) (n : Counts) (Q : ℝ) : ℝ :=
  G.bound n + Q * ∑ c, 29 / (Fintype.card (G.K c) : ℝ) + 5 * Q ^ 2 / Fintype.card G.Dg
end Engine
open Engine

section Claims
/-- A claim on each game of a coordinator beside cheaters that meets the premises. It reads the law of the ends and the terms, where
`h + k (N + depth + 4)` bounds all calls of `H'`, those of honest parties among them. -/
def Beside (P : ∀ (_ : Bytes → Out) {Γ : Profile} {G : Engine Γ} {ρ : Rule}, Rho × Mat → Pair → (List G.Report → G.Job ρ) → ℕ →
    PMF (Ends ρ (List G.Report)) → ℝ → Prop) : Prop :=
  ∀ (H : Bytes → Out) (E : Rho → Mat) (Γ : Profile) (G : Engine Γ) (ρ : Rule) (cap : ℕ) (a : Rho × Mat) (s : Pair) (known : G.Streams)
    (key : G.H → G.Wires) (next : List G.Report → G.Job ρ) (runs : ℕ) (A : G.Cheaters ρ) (n : Counts) (h k : ℕ),
    let B := beside H E A (chair H E (a, image a.2 s) known key next runs)
    G.Able cap s next runs → Counted B n h k →
      P H a s next runs ((World.plain H E).env.law (G.onPoints ρ _ cap a s B)) (G.slack n (h + k * (Γ.N + G.depth + 4)))
/-- **Theorem 4 (a) and (c), over ideal batches, for one attempt in a run.** Each report is on its job and is fair, but for `bound`, collisions,
and in each call and ring `14` over the size of the check field for a false account and `15` over it for a node. -/
def Progress : Prop := Beside fun H _ _ _ a s next runs law ε =>
  (law.toOuterMeasure {y | ¬ (y.1.length = runs ∧ ∀ i (p : i < y.1.length),
    y.1[i].req.O = (next (y.1.take i)).O ∧ y.1[i].req.msg = (next (y.1.take i)).msg ∧ y.1[i].Fair H a s y.2.2.1 y.2.2.2)}).toReal ≤ ε
/-- **At most `f` events** (part (d), with no queue). If the coordinator strikes each blamed party, at most `f` attempts are given up or need other
points at Release, but for the same terms. -/
def Struck : Prop := Beside fun _ Γ _ _ _ _ next _ law ε => (∀ l, (next l).O = strike l) →
  (law.toOuterMeasure {y | Γ.f < y.1.countP Report.Event}).toReal ≤ ε
/-- **Refusals follow the stock pass.** If a pass of the standard's loop on a fresh nonce, which also fails at an overflow, fails with chance at most
`p` on each message of a job, then each attempt is refused with chance at most `p`, but for the same terms. So with no faulty party it signs
with chance at least `1 - p`, less twice these terms. The claim is on each attempt alone, so no tail over several attempts follows, and no size
of `p` is claimed. -/
def Refusals : Prop := Beside fun H Γ _ _ a s next _ law ε => ∀ (p : ℝ) (i : ℕ),
  (∀ l, (LowerBounds.Exact.law (digest (fixedHash H) (.of a (image a.2 s)) (next l).msg >>=
    ExactSeeds.Completes.cappedPass (fixedHash H) Γ.σ a.2 s) none).toReal ≤ p) →
  (law.toOuterMeasure {y | ∃ x ∈ y.1[i]?, x.fate matches .refused}).toReal ≤ p + ε
end Claims
/-- **The counts of the coordinator.** Let no test take more than five rounds of levels and no account more than `depth` levels, and let the cheaters call `H'` at most `c` times when they
speak. This charges their largest act each time. Then `r` attempts take at most `1 + r (N (4N + 42) + 6)` asks, and at most `(1 + r (4N + 48)) c + r (2N depth + 38 N + 66)` calls of `H'`. -/
def ChairCounts : Prop := ∀ (H : Bytes → Out) (E : Rho → Mat) (Γ : Profile) (G : Engine Γ) (ρ : Rule) (pk : Online.Key) (known : G.Streams)
    (key : G.H → G.Wires) (next : List G.Report → G.Job ρ) (r : ℕ) (A : G.Cheaters ρ) (c : ℕ),
    Γ.Valid → (∀ T mode, G.levels T mode ≤ 5) → (∀ n, (G.cuts n).length ≤ G.depth) → (∀ q x, (A.act q x).Calls (fun _ => true) c) →
  let h := (1 + r * (4 * Γ.N + 48)) * c + r * (2 * Γ.N * G.depth + 38 * Γ.N + 66)
  let k := 1 + r * (Γ.N * (4 * Γ.N + 42) + 6)
  Counted (beside H E A (chair H E pk known key next r)) ⟨h, h, h, h, k, k, k, k, k, k⟩ h k
/-- **The premises can be met,** at the design's test slots and sizes, with all layouts and five rounds of levels at most, for any cap on attempts
in one run from 1 to `2^16`. An account has at most `2^13` rows and inputs and block counts that fold up to `2^20` products in a ring, and seven levels. -/
def CapsMet : Prop := ∀ (Γ : Profile) (most : ℕ), Γ.Valid → Γ.σ = design → Γ.f ≤ 12 → 0 < most → most ≤ 2 ^ 16 →
  ∃ G : Engine Γ, G.Sized ∧ G.most = most ∧ (∀ L, G.admits L) ∧
    (G.cap = 2 ^ 13 ∧ G.inputs = 2 ^ 13 ∧ G.span = 2 ^ 20 ∧ G.depth = 7) ∧ (∀ n, (G.cuts n).length ≤ G.depth) ∧
    (∀ T mode, G.levels T mode ≤ 5) ∧
    ∀ C : Finset (Fin Γ.N), #C ≤ Γ.f → ∃ plus, let G' : Engine Γ := { G with corrupt := C, plus := plus }
      G'.Fits ∧ ∀ T, G'.Serves (G'.levels T .one + G'.levels T .audit + 20)
/-- **The size of the terms.** At the design's sizes, usual counts and `2^128` calls they sum to less than `2^-119`. -/
def SlackSize : Prop := ∀ (Γ : Profile) (G : Engine Γ) (n : Counts) (Q : ℝ), Γ.Valid → G.Sized → n.Usual → 0 ≤ Q → Q ≤ 2 ^ 128 →
  G.slack n Q < 1 / 2 ^ 119
end ExactSeeds.Robust
