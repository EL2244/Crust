import MoulinMajority.Model.Steps
/-! # Controls: what goes wrong when one rule is dropped

Each control copies the few definitions that one rule touches, with a flag, and shows that the copy with the rule kept
is the model's own definition. It then gives an event that the rule stops: f + 1 corrupt parties, no degree test,
disclosure after the commit point, no commit echo, weights that start at r^0, an attempt used twice, no check in a
resharing, no pads, and a disclosure under another session. No control of this file runs the whole game, so none of
them bounds a chance. -/
open Moulin MoulinMajority.Check MoulinMajority.ResharingField
noncomputable section
namespace MoulinMajority.Ablation
open Classical Finset Function Shared.Games Moulin.Proof
open Moulin.Engine (nth)

/-- A setup that is valid, except that a committee may hold f + 1 corrupt parties. -/
def Plus (G : Setup) : Prop := (∀ j, 1 ≤ G.point j ∧ G.point j ≤ 128) ∧ ∀ ρ, StrictMonoOn G.point (G.members ρ) ∧
  #(G.members ρ ∩ G.corrupt) ≤ G.f ρ + 1 ∧ (G.members ρ = ∅ ∨ 3 ≤ G.threshold ρ ∧ G.threshold ρ ≤ #(G.members ρ) ∧ G.params ρ = .c32)
/-- The honest dealers' part of the totals of deal b under the table T. -/
def part {G : Setup} (S : SessionView G) (b : Bool) (T : Table G) : Vals :=
  ∑ j ∈ S.t.dealers.toFinset \ G.corrupt, S.P.outputs S.t b [j] fun _ => (S.holds T j).curve S.t j b 0
/-- The claim Shifts at one setup, task and deal. -/
def ShiftsAt (G : Setup) (t : Task G) (b : Bool) : Prop := ∃ shift : Vals →ₗ[Twin] Table G,
  (∀ δ i j u, u ≠ .point b → u ≠ .deal b → shift δ i j u = 0) ∧ ∀ S : SessionView G, S.t = t → S.P.Fits t →
    S.Keyed t.dealers.toFinset (t.holders b).toFinset → ∀ T δ, let T' := T + shift δ
    (∀ j ∉ G.corrupt, S.P.entry t j (S.holds T' j) b = S.P.entry t j (S.holds T j) b ∧ (j ∈ t.holders b →
      S.P.points t j (S.holds T' j) b = S.P.points t j (S.holds T j) b + vanishing (t.land b) j • cut (S.P.count t b) δ)) ∧
    let part (T : Table G) := ∑ j ∈ t.dealers.toFinset \ G.corrupt, S.P.outputs t b [j] fun _ => (S.holds T j).curve t j b 0
    part T' = part T + cut (S.P.count t b) δ
/-- Control: on three parties with two corrupt ones, the honest part of the totals is the same under each table, so the
adversary knows the totals and Shifts fails. -/
def TooMany : Prop := (Shifts ↔ ∀ (G : Setup) (t : Task G) (b : Bool), G.Ok → t.Ok → ShiftsAt G t b) ∧
  ∃ (G : Setup) (t : Task G), Plus G ∧ ¬ G.Ok ∧ t.Ok ∧
    (∀ S : SessionView G, S.t = t → ∀ T T', part S false T' = part S false T) ∧ ¬ ShiftsAt G t false

/-- What a run says when it is told to abort. If lock is cleared, it discloses its streams and dithers even after it has
sent the echo on which parties commit. -/
def stopped {G : Setup} (lock : Bool) (w : World G) (c : ℕ) : Response G := match w.runs[c]? with
  | none => .quiet
  | some a => if a.wait.isSome ∧ a.transcript.task.attempts ≠ 0 ∧ a.transcript.past ≠ [] ∧ (lock → ∀ y ∈ a.log.head?, ¬ y.1.step matches .commit)
      then .disclosed (w.own a).streams a.own.2 else .quiet
/-- The two tables hold the same streams between party j and each other party. -/
def Agree {G : Setup} (j : Party G) (T T' : Table G) : Prop := ∀ i, i ≠ j → T j i = T' j i ∧ T i j = T' i j
/-- Where i and j are the only honest parties, the streams that j discloses fix the points of i, if i's own polynomial
does not run through its point. The claim does not state that the totals follow. -/
def Learns : Prop := ∀ (G : Setup) (S : SessionView G) (i j : Party G) (b : Bool), i ≠ j → (∀ k ∉ G.corrupt, k = i ∨ k = j) →
  i ∉ S.t.seeded b i → ∀ T T' : Table G, Agree j T T' → S.P.points S.t i (S.holds T' i) b = S.P.points S.t i (S.holds T i) b
/-- Control: after the echo on which parties commit an abort discloses nothing. Without that test it discloses the run's
streams, which fix the points of the other honest party. -/
def ShowAfterLock : Prop := (∀ (G : Setup) (ρ : Task G → Plan) (μ : Mode G Id) (w : World G) (c : ℕ),
    (Id.run (answer ρ μ (.abort c) w)).1 = stopped true w c) ∧
  (∀ (G : Setup) (w : World G) (c : ℕ) (a : PrepRun G), w.runs[c]? = some a → a.wait.isSome → a.transcript.task.attempts ≠ 0 →
    a.transcript.past ≠ [] → (∃ y ∈ a.log.head?, y.1.step matches .commit) →
    stopped true w c = .quiet ∧ stopped false w c = .disclosed (w.own a).streams a.own.2) ∧ Learns

/-- No message of the steps is marked as the commit point, on any replies. -/
def Quiet {G : Setup} {O Q β : Type} {R : Q → Type} : PartySteps G O Q R β → Prop
  | .done _ => True
  | .fail => True
  | .send m k => (¬ m.step matches .commit) ∧ ∀ r l, Quiet (k r l)
  | .ask _ k => ∀ y, Quiet (k y)
/-- A copy of the engine, whose last echo is marked as the commit point only if lock is set. -/
def engineF (lock : Bool) {G : Setup} (P : Plan) (t : Task G) (i : Party G) : PreCommit G (PrepResult G) := do
  let a (n) := cell false n
  let (r, _) ← exchange { echo := t.parties, body := fun o =>
    { sum := o.padded t i 3 P.signs fun n => P.eval t i o (a n) ^ 2, toCoordinator := P.roundingMessage t i o } }
  require ((∀ n < P.signs, (r.sum n).1 ≠ 0 ∧ IsSquare (r.sum n).1) ∧ #r.audited = t.attempts ∧ r.audited ⊆ range (2 * t.attempts))
  let (out, seen, n) ← P.openings t i (P.program (fun n => (sqrtLow (r.sum n).1)⁻¹ • a n) (candidateOf t r)) (if · then P.firstKeptMask else P.signs)
    ((List.range P.signs).map fun n => (([(a n, a n)], 0), (r.sum n).1)) 4 fun o => if t.attempts = 0 then {} else P.audit t i o r
  P.check t i seen n
  let _ ← exchange { echo := t.parties, step := if lock then .commit else .other }
  pure ⟨out.revealed, fun i o x k => (P.eval t i o (out.shared x k), match x with
    | .tieMask => if t.attempts = 0 ∧ k < 1301 then (P.points t i o true k).2 else 0
    | .nonce τ => if (out.revealed τ).isSome ∧ k < 2816 then (P.points t i o true (2816 * candidateOf t r τ + k)).2 else 0
    | _ => 0)⟩
/-- Control: without the mark, an abort discloses at each waiting run of a batch, also while another party commits. -/
def NoLock : Prop := (∀ (G : Setup) (P : Plan) (t : Task G) (i : Party G), engineF true P t i = P.engine t i) ∧
  (∀ (G : Setup) (P : Plan) (t : Task G) (i : Party G), Quiet (engineF false P t i)) ∧
  (∀ (G : Setup) (w : World G) (c : ℕ) (a : PrepRun G), w.runs[c]? = some a → a.wait.isSome → a.transcript.task.attempts ≠ 0 →
    a.transcript.past ≠ [] → ¬ a.Locked → stopped true w c = .disclosed (w.own a).streams a.own.2) ∧ Learns

/-- An abort reads one run and the streams of that run's own session alone. -/
def OwnRid : Prop := ∀ (G : Setup) (w w' : World G) (c : ℕ) (a : PrepRun G), w.runs[c]? = some a → w'.runs[c]? = some a →
  a.transcript.sid.bind (w.tables.lookup ·) = a.transcript.sid.bind (w'.tables.lookup ·) → stopped true w c = stopped true w' c

/-- A copy of the check, with the test of degree only if fit is set. -/
def checkF (fit : Bool) {G : Setup} (P : Plan) (t : Task G) (i : Party G) (l : List OpenedRelation) (n : ℕ) : PreCommit G Unit := do
  let a := P.eval t i; let ch (o : PartyState G) := P.quad (a o); let D := t.dealers.toFinset
  let r₀ ← openCoin t i fun o => narrow (ch o 0, (wide (P.points t i o false)).2)
  let c₁ (o) := combined (a o) r₀.1 l; let ρ₂ (o m) := ch o (24 + 8 * m)
  let τ₂ ← foldRound t i (n + 1) P.second fun o => P.second.masked (c₁ o) (ρ₂ o)
  let (r₁, _) ← openCoin t i fun o => narrow (ch o 8, 0)
  let c₃ (o) := (P.second.folded (c₁ o) (ρ₂ o) τ₂ r₁).cons (ch o (16 * P.k1 + 8)) (ch o (16 * P.k1 + 16))
  let ρ₄ (o m) := ch o (16 * P.k1 + 24 + 8 * m)
  let τ₄ ← foldRound t i (n + 3) P.fourth fun o => P.fourth.masked (c₃ o) (ρ₄ o)
  let (r₂, _) ← openCoin t i fun o => narrow (ch o 16, 0)
  require (∀ e ∈ Icc 1 P.k2, r₂ ≠ (e : Kp))
  let l ← listing i t.parties t.parties fun o => let c := P.fourth.folded (c₃ o) (ρ₄ o) τ₄ r₂
    let plain := if fit then (wide (fitSum ((P.count t false).1 - 8, 0) r₀ (P.points t i o false))).1 else 0
    cat (8, 16) (fitSum (P.kept, P.keptModQ) r₀ (P.points t i o true))
      (if i ∈ D then cut (32, 0) (ofP (flatten (nth ![c.x 0, c.y 0, c.z, plain]))) else 0)
  let v ← fitted D t.f fun j => skip (8, 16) (l j)
  require ((wide (v 0)).1 * (wide (skip (8, 0) (v 0))).1 = (wide (skip (16, 0) (v 0))).1)
  let _ ← if fit then fitted t.parties t.f fun j => cut (8, 16) (l j) else pure 0
/-- Control: some kept points lie on no polynomial of degree f and fail the test of degree at all coins. Nothing is stated here of
the copy without the test. -/
def NoFit : Prop := (∀ (G : Setup) (P : Plan) (t : Task G) (i : Party G) l n, checkF true P t i l n = P.check t i l n) ∧
  ∃ (G : Setup) (t : Task G) (P : Plan), G.Ok ∧ t.Ok ∧ P.Fits t ∧ ∃ v : Party G → Vals,
    (¬ ∃ c : ℕ → Vals, ∀ j ∈ t.parties \ G.corrupt, v j = curve t.f c (G.point j)) ∧
    ∀ r₀ (l : Party G → Vals), (∀ j ∈ t.parties \ G.corrupt, l j = cut (8, 16) (fitSum (P.kept, P.keptModQ) r₀ (v j))) →
      fit G.point t.parties t.f l = none

/-- A copy of the sum for the test of degree, with weights from r^0 on if zero is set. -/
def fitSumF (zero : Bool) (n : ℕ × ℕ) (r : Kp × Kq) (v : Vals) : Vals := narrow (wide (skip n v) +
  (∑ k ∈ range n.1, (v k).1 • r.1 ^ (k + if zero then 0 else 1), ∑ k ∈ range n.2, (v k).2 • r.2 ^ (k + if zero then 0 else 1)))
/-- The change that adds d to value 0 mod P and takes d from the blind. -/
def swap (n : ℕ × ℕ) (d : Fp) (v : Vals) : Vals := v + (Pi.single 0 ((d, 0) : Twin) : Vals) - (Pi.single n.1 ((d, 0) : Twin) : Vals)
/-- Control: with weights from r^0 on that change leaves each sum as it is, and with the protocol's weights it changes the
sum unless r is 1. It is not shown that a dealer can make this change in the game. -/
def FromZero : Prop := fitSumF false = fitSum ∧ ∀ (n : ℕ × ℕ) (d : Fp) (v : Vals), 0 < n.1 →
  (∀ r, fitSumF true n r (swap n d v) = fitSumF true n r v) ∧ (d ≠ 0 → ∀ r, fitSum n r (swap n d v) = fitSum n r v → r.1 = 1)

open Shared.Gauss (Chal conj) in
/-- A copy of the signing session, with the echo of the first round only if echo is set. -/
def signingF (echo : Bool) {G : Setup} (t : Task G) (i : Party G) (p : ReadyBatch) (ts : List ℕ) (m : Common.Bytes) : PostCommit G Unit := do
  let mu ← ask (.spend p.key p.A m); let image (τ : ℕ) := if τ ∈ ts then (p.image τ).getD 0 else 0
  let _ ← exchange { echo := if echo then t.parties else ∅ }
  let (w, _) ← openBatched t i (0, 1536 * ts.length)
    (fun o => ofQ (byAttempt ts 1536 fun τ => nth (imageOf p.A fun k => (o (.nonce τ) k).2))) 0 (.w p.A image)
  let pick ← ask (.offsets t.row p.A mu fun τ => (ts.idxOf? τ).map fun n => enc' 14 fun k => (w (1536 * n + k)).2 + image τ k)
  let c (τ : ℕ) : Option Chal := (pick τ).map (·.c); let live := ts.filter (c · ≠ none)
  require (live ≠ [])
  let v ← openChecked t i (fun o => ofP (byAttempt live 1 fun τ _ => testShare t p.maskedKey ((c τ).getD 0) τ o)) (.testValue c)
  let gv (τ : ℕ) := (live.idxOf? τ).map fun n => (v n).1
  let acc ← openChecked t i (fun o => ofP (byAttempt live 1 fun τ _ =>
    ∑ j ∈ range 120 with Admitted t.row ((gv τ).getD 0) j, (o (.noise τ) (1 + j)).1)) (.accept gv)
  let taken := live.filter fun τ => (acc (live.idxOf τ)).1 = 1
  require (taken ≠ [])
  let z (o : OutputShares) (τ : ℕ) : Common.Vec 5 Common.Fq := fun k => (o (.nonce τ) k).2 + Common.scale ((c τ).getD 0) (fun k => (o .key k).2) k
  .send { body := fun o => { toCoordinator := ofQ (byAttempt taken 1280 fun τ => nth (z o τ)) } } fun _ _ => .fail
/-- Control: without the echo two honest parties go on with one attempt under two messages. It is not shown what the
coordinator then learns. -/
def OneTry : Prop :=
  (∀ (G : Setup) (t : Task G) (i : Party G) (p : ReadyBatch) ts m, signingF true t i p ts m = signing t i p ts m) ∧
  (∀ (G : Setup) (a : OnlineRun G) k (tags : List (Tag G)) (apart : Party G → Prop) (r : Broadcast G) (p : Private G), a.wait = some k →
    (∃ b, a.log.head? = some ({ echo := ∅ }, b)) → a.take tags apart r p = some (.inr (k r r.list))) ∧
  (∀ (G : Setup) (a : OnlineRun G) k (tags : List (Tag G)) (apart : Party G → Prop) (r : Broadcast G) (p : Private G) (j : Party G),
    a.wait = some k → (∃ b, a.log.head? = some ({ echo := a.transcript.task.parties }, b)) → j ∈ a.transcript.task.parties \ G.corrupt → j ≠ a.party →
    (∀ τ ∈ tags, τ.1 = j → τ.2.1 ≠ a.transcript) → ∃ j', a.take tags apart r p = some (.inl (.complaint j'))) ∧
  ∀ (G : Setup) (t : Task G) (past : List (Broadcast G)) (ts : List ℕ) (m m' : Common.Bytes), m ≠ m' →
    (⟨t, { request := (ts, m) } :: past⟩ : Transcript G) ≠ ⟨t, { request := (ts, m') } :: past⟩

/-- A copy of the resharing, with the test of the sums only if rows is set. -/
def handingF (rows : Bool) {G : Setup} (t : Task G) (i : Party G) (key : KeyInfo) (ρ no : ℕ) : PostCommit G Unit := do
  let n := (2944, 1280); let held (o : OutputShares) := if i ∈ t.parties then cat n (o .key) (o .blind) else o .keyMask
  let (d, _) ← exchange { body := fun o =>
    { sum := if i ∈ t.parties then cut (2960, 1312) (weightIn t.parties i • held o + o .pad) else 0 } }
  let r := ResharingField.wide ((← fitted t.parties t.f (← listing i t.parties t.parties (· .checkCoin))) 0)
  let l ← listing i (t.parties ∪ t.receivers) (t.parties ∪ t.receivers) fun o => ResharingField.fitSum n r (held o)
  require (i ∈ t.receivers)
  let x ← fitted t.parties t.f l; let y ← fitted t.receivers (G.f ρ) l
  require (rows → ResharingField.wide (x 0 - y 0) = ResharingField.wide (ResharingField.fitSum n r d.sum))
  storing t.receivers { key with runNo := no, committee := ρ } fun o => cut n (o .keyMask + d.sum)
/-- Control: the test refuses sums that a corrupt holder moved by e, and without it the receivers store a key that is
moved by e. -/
def NoRows : Prop :=
  (∀ (G : Setup) (t : Task G) (i : Party G) (key : KeyInfo) (ρ no : ℕ), handingF true t i key ρ no = resharing t i key ρ no) ∧
  ∀ (n : ℕ × ℕ) (r : KP × ResharingField.Kq) (x s e : Vals), ResharingField.wide x = ResharingField.wide (ResharingField.fitSum n r s) → ResharingField.wide (ResharingField.fitSum n r e) ≠ 0 →
    ResharingField.wide x ≠ ResharingField.wide (ResharingField.fitSum n r (s + e))

/-- A party's share of a value to be rounded, with the pad only if pad is set. -/
def shareF (pad : Bool) {G : Setup} (P : Plan) (t : Task G) (i : Party G) (o : PartyState G) (n : ℕ) : Fp :=
  (P.weightedMask t i o n + (if pad then padOver i t.rounders o.streams .rounding else 0) n).1
/-- The rounded nonce from these shares. -/
def yF (pad : Bool) {G : Setup} (P : Plan) (t : Task G) (i : Party G) (o : PartyState G) (c : ℕ) : Common.Pair :=
  rounded t (after (2816 * c) (shareF pad P t i o)) (o.dither c)
/-- The message of a rounding party, with the pads only if pad is set. -/
def fieldF (pad : Bool) {G : Setup} (P : Plan) (t : Task G) (i : Party G) (o : PartyState G) : Vals :=
  if i ∈ t.rounders then cut (0, 2816 * t.candidates) (ofQ (fun n => (flat (yF pad P t i o (n / 2816)) (n % 2816) : ℤ)) -
    P.weightedMask t i o + if pad then padOver i t.rounders o.streams .rounding else 0) else 0
/-- Control: without pads the message of an honest rounding party tells apart kept points that differ mod q. -/
def NoPads : Prop := (∀ (G : Setup) (P : Plan) (t : Task G) (i : Party G) (o : PartyState G), fieldF true P t i o = P.roundingMessage t i o) ∧
  ∀ (G : Setup) (P : Plan) (t : Task G) (i : Party G) (o o' : PartyState G) (e : ℕ → Common.Fq) (k : ℕ), i ∈ t.rounders →
    t.slots = 0 → (weightIn t.rounders i).2 ≠ 0 → k < 2816 * t.candidates → e k ≠ 0 → o'.dither = o.dither →
    P.points t i o' true = P.points t i o true + ofQ e → fieldF false P t i o' ≠ fieldF false P t i o

/-- All controls over ideal channels. -/
def Controls : Prop := TooMany ∧ NoFit ∧ ShowAfterLock ∧ NoLock ∧ FromZero ∧ OneTry ∧ NoRows ∧ NoPads ∧ OwnRid
end MoulinMajority.Ablation
