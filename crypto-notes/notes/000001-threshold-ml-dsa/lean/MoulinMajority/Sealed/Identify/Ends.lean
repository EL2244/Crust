import MoulinMajority.Sealed.Identify.Statement
import MoulinMajority.Model.Claims
/-! # Identification under the sealed layer: a load or a phase that ends with no finding has true values

After the commit point the coordinator of `Identify/Coordinator` stops with no finding where its steps stop or end. This file repeats its code from the
load on with one more log, which holds each load and each online phase that ends with no finding, and `Same` says that the log changes nothing else.
True means: computed from the value at 0 of the points that the processes of the honest signers hold after the commit point. In a load with
no finding the coordinator's record of the batch holds the true masked key. In a phase with no finding each list gives the true values: the commitments, the test values, the
verdicts and the responses. Such a phase stops early only where the true values give no pick or accept no attempt. So after the commit point a false entry
in a list leaves a finding or leaves the values at 0 as they are. The error is the two terms for collisions of `Identify/Statement`, with the figures printed
there, and no budget is needed. No form with a search in place of the collision on 48 bytes is stated.
`Identify/Signs` forms the signature.

Limits, beside those of `Identify/Statement`. The value at 0 is read from the first f + 1 honest signers. Nothing before the commit point is covered: no claim
here ties these points to the program of the batch, so false dealt values, products, noise, cell bits or rounding that pass the check can spoil each attempt with no
finding, as far as this file goes. Within the budget, `Identify/Checked` ties the values modulo P to the checked relations, and `Identify/Refusals` bounds refusals of the least
attempt on one message for classical cheaters. Neither covers false rounding, where `Identify/Audit` bounds the number of pairs with large errors. The public part of each commitment is taken as the coordinator holds it. Silence at the last reply of the load is no finding, so
no signer need be ready: `Identify/Named` says when an honest signer then refuses a request. `Same` also holds for an empty log. `BatchLogs` says of one batch alone that it
logs a load if it has no finding and a phase if it counts as signed. It pins no task or record, so that the log of the life holds each load and phase rests on reading the code below. The gains bound the program with the log. -/
noncomputable section
namespace MoulinMajority.Sealed.Identify
open Classical Finset Function Common Common.Threshold
open MoulinMajority.Sessions (types holding answered)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V β : Type} {D : Form G V}

/-- A load or an online phase with no finding: the task, the processes and what it gave. A phase holds the pool before it, the public part of the nonce of
each attempt, the request, and the values at 0 of its lists, one for each round that passed. -/
inductive Outcome (G : Setup)
  | load (t : Task G) (c : Party G → ℕ) (key : KeyInfo) (got : Option ReadyBatch)
  | phase (t : Task G) (c : Party G → ℕ) (p : ReadyBatch) (part : ℕ → Both Fq) (ts : List ℕ) (m : Bytes) (got : List Vals)
section
variable (dec : Reader G) (t : Task G)
/-- `late`, with the values at 0 of the lists. -/
def lateKept (i : Party G) (c : Party G → ℕ) (phase : Option ℕ) : PostCommit G β → Record G → (Party G → Input G V) → (opens : Bool) → Option Vals →
    Coordinator D ((Finding G ⊕ Option β × Record G) × List Vals)
  | .ask z k, h, x, opens, due => do lateKept i c phase (k (← oracles (answered z))) h x opens due
  | .send s k, h, x, opens, due => do
    let u := t.afterCommit; let w ← give t.signers opens c x
    let y ← if phase = none then h.opened dec t t.signers (fun _ => False) c w else
      let y := sorted t.signers t.parties w fun _ x => x matches .clear ..
      pure (if y.Nonempty then .inl y else .inr fun j => if j ∈ t.signers then (((w j).body, fun _ => none, (w j).tags), none) else (({}, fun _ => none, 0), none))
    let .inr m := y | pure (.inl (y.getLeft?.getD {}), [])
    let b (j : Party G) := (m j).1.1
    let points (j : Party G) := if s.spread ∨ s.echo = ∅ then (b j).toCoordinator else (b j).entry j
    let names := u.sortedParties.filter fun j => ∃ d ∈ due, points j ≠ codeword u.f d (G.point j)
    if names ≠ [] then return (.inl { blamed := names }, [])
    let some f := if s.lists ∨ s.echo = ∅ then fit G.point u.parties u.f points else some 0 | return (.inl { misfit := points }, [])
    if s.echo = ∅ then return (.inr (none, h), [f 0])
    let v := replyTo u s.spread b {}; let l (j : Party G) := if s.spread then (v.priv j).received false else v.broadcast.list
    let (h, x) ← phase.elim (h.wrap t.signers m v) fun k => pure (h, fun j => .online k (l j) fun e => (m e).1.2.2 j)
    let y ← lateKept i c phase (k v.broadcast (l i)) h x false (if s.spread then f 0 else none)
    pure (y.1, f 0 :: y.2)
  | p, h, x, opens, due => (·, []) <$> late dec t i c phase p h x opens due
/-- `phases`, with the log. -/
def phasesKept (pub : List KeyInfo) (i : Party G) (c : Party G → ℕ) (h : Record G) (part : ℕ → Both Fq) :
    ℕ → ReadyBatch → Bool → Coordinator D ((Option (Finding G) × Bool) × List (Outcome G))
  | 0, _, signed => pure ((none, signed), [])
  | n + 1, p, signed => do
    let a ← askCorrupt {}
    let some (ts, m) := a.request.filter fun y => y.1 ≠ [] ∧ y.1.Pairwise (· < ·) ∧ ∀ τ ∈ y.1, p.image τ ≠ none | pure ((none, signed), [])
    let r : Request (types G V) := ⟨holding G V D.level pub p.key, t.signers, m, .attempts ts⟩
    match ← lateKept dec t i c (some n) (signing t.afterCommit i p ts m) h (fun _ => .sign n r) true none with
    | (.inl y, _) => pure ((some y, signed), [])
    | (.inr _, z) =>
      let y ← phasesKept pub i c h part n { p with image := fun τ => if τ ∈ ts then none else p.image τ } (signed ∨ (← askCorrupt {}).signed)
      pure (y.1, .phase t c p part ts m z :: y.2)
/-- The public part of the nonce of attempt τ: the sum of the rounding messages, the rounding of the revealed value and, in a packed batch, the
rounding of the value that round 6 opened. -/
def publicNonce (h : RoundLog G) (told : ℕ → Option (ℕ → Moulin.Fp)) (τ : ℕ) : Both Fq := let c := Packed.polysPerUnit t
  let r := rounded t ((told τ).getD 0) 0 + if t.slots = 0 then 0 else rounded t (fun g =>
    h.read t 6 (h.rounds[5]?.elim (fun _ => {}) (·.1)) (c * (11 * τ + g / 256) + g % 256 % c) (g % 256 / c)) 0
  both (fun k => h.roundingSum t (2816 * candidateOf t (h.rounds[2]?.elim {} (·.2.broadcast)) τ + k)) + (modq r.1, modq r.2)
/-- `batch`, with the log. -/
def batchKept (pub : List KeyInfo) (S : List (Party G)) (i : Party G) (key : KeyInfo) (K : Size) (n : ℕ) : Coordinator D ((Option (Finding G) × Bool) × List (Outcome G)) := do
  let t : Task G := .batch S.toFinset key K
  let a ← askCorrupt { task := some t }; let c := a.proc
  modify fun h => { h with procs := h.procs ++ S.map fun j => (j, c j) }
  let w ← gather t.parties { task := some t } true fun j => .start (c j) t (a.source j)
  let y := sorted t.parties t.parties w fun _ x => x matches .nonce _
  if y.Nonempty then return ((some y, false), [])
  let nonces := only t.parties fun j => match w j with | .nonce u => u | _ => 0
  let e ← point (.hash (.part 0 0 none)); let list := only t.parties fun _ => e
  let rid ← point (.hash (.rid t nonces)); let th ← point (.hash (.view rid {} list))
  let p := match t.plan.party t i with | .send _ k => k {} 0 | p => p
  let y ← early dec t key c p { log := { rounds := [(fun _ => {}, {})] }, nonces := nonces, rid := rid, th := th } fun _ => .first nonces list
  let .inr (κ, h, x) := y | pure ((y.getLeft?, false), [])
  let word := h.log.rounds[if t.slots = 0 then 3 else 6]?.elim 0 (·.2.broadcast.word)
  match ← late dec t i c none (openMaskedKey t.afterCommit i key word κ.revealed) h x false none with
  | .inr (some p, h') => let y ← phasesKept dec t pub i c h' (publicNonce t h.log κ.revealed) n p false; pure (y.1, .load t c key (some p) :: y.2)
  | .inr (none, _) => pure ((none, false), [.load t c key none])
  | .inl y => pure ((some y, false), [])
/-- `lifetime`, with the log. -/
def lifetimeKept (pub : List KeyInfo) (key : KeyInfo) (K : ℕ) : ℕ → Selector G → Coordinator D ((Selector G × List (List (Party G) × Finding G)) × List (Outcome G))
  | 0, p => pure ((p, []), [])
  | n + 1, p => do
    let (p, some (i :: W)) := p.pick key.committee (← askCorrupt {}).search | pure ((p, []), [])
    let (S, k, w) := p.widen key.committee (i :: W)
    let ((y, signed), e) ← batchKept dec pub S i key ⟨if p.failed then 4 else K, k, w⟩ n
    let p := if signed then { p with failed := false } else p
    let ((p', l), e') ← lifetimeKept pub key K n (y.elim p (p.note key.committee (i :: W)))
    pure ((p', (y.map fun y => (if y.misfit.isSome then i :: W else S, y)).toList ++ l), e ++ e')
/-- `Cheaters.joined`, with the log. -/
def Cheaters.kept (B : Cheaters D) (n : ℕ) : Threshold.Adversary (layered D) ((RunSummary G × List (Outcome G)) × List (Read G)) := fun z =>
  let p : Coordinator D _ := do
    let a ← askCorrupt {}; pure (a.key, ← lifetimeKept dec z.1.1 a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) n {})
  (fun y => (((y.1.1.1, y.1.1.2.1.1, y.1.1.2.1.2, y.1.2.missed), y.1.1.2.2), y.1.2.read)) <$> (p.run {}).serve (fun
    | .inl x, s => .ask x fun y => .ret (y, s)
    | .inr x, s => do
      let y ← B.act x s
      x.2.salt.elim (pure y) fun _ => (fun v => ({ y.1 with salt := v }, y.2)) <$> sample (unif Dig)) (B.first z)
end
/-- Without the log it is the program of `Identify/Coordinator`. -/
def Same : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) dec (B : Cheaters D) n z, B.joined dec n z = (fun y => (y.1.1, y.2)) <$> B.kept dec n z
/-- A batch with no finding logs its load first, and a batch that counts as signed logs a phase. -/
def BatchLogs : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) dec pub S i key K n m, Leaves (fun y => (y.1.1.1 = none → ∃ t c got l, y.1.2 = .load t c key got :: l) ∧
  (y.1.1.2 → ∃ t c p part ts msg got, .phase t c p part ts msg got ∈ y.1.2)) (batchKept (D := D) dec pub S i key K n m)

/-- The value at 0 of the points that the processes c of the honest signers hold after the commit point. -/
def whole (q : Party G → Desk G V) (t : Task G) (c : Party G → ℕ) : OutputShares :=
  secretOf t.signers t.f fun j => (((q j).procs (c j)).bind (·.memory.phases 0)).elim 0 (·.own)
/-- The key less the mask of the batch. -/
def masked (x : OutputShares) (k : ℕ) : Moulin.Fp := (cut (2816, 0) (x .key - x .keyMask) k).1
/-- The lists of `signing` on the values x: nothing in the echo, the commitments less their public parts, the symbols at 0, the test values, the verdicts and
y + c s1 for each accepted attempt. They end early if no attempt has a pick or none is accepted. -/
def trueLists (t : Task G) (p : ReadyBatch) (ts : List ℕ) (m : Bytes) (x : OutputShares) : X (List Vals) := do
  let A ← call (Ora.a p.key.rho); let mu ← answered (.spend p.key A m)
  let w := cut (0, 1536 * ts.length) (ofQ (byAttempt ts 1536 fun τ => nth (imageOf A fun k => (x (.nonce τ) k).2)))
  let pick ← answered (.offsets t.row A mu fun τ => (ts.idxOf? τ).map fun n => enc' 14 fun k => (w (1536 * n + k)).2 + (p.image τ).getD 0 k)
  let c (τ : ℕ) := (pick τ).map (·.c); let live := ts.filter (c · ≠ none)
  let v := ofP (byAttempt live 1 fun τ _ => testShare t (masked x) ((c τ).getD 0) τ x)
  let accept := ofP (byAttempt live 1 fun τ _ => ∑ j ∈ range 120 with Admitted t.row (v (live.idxOf τ)).1 j, (x (.noise τ) (1 + j)).1)
  let taken := live.filter fun τ => (accept (live.idxOf τ)).1 = 1
  let z := ofQ (byAttempt taken 1280 fun τ => nth fun k : Fin (5 * 256) => (x (.nonce τ) k).2 + scale ((c τ).getD 0) (fun k => (x .key k).2) k)
  pure ([0, w, codeword t.f w 0] ++ if live = [] then [] else [v, accept] ++ if taken = [] then [] else [z])
/-- The entry holds true values, under the key of its batch. -/
def Outcome.right (q : Party G → Desk G V) : Outcome G → X Prop
  | .load t c key got => (fun A => ∃ p ∈ got, p.key = key ∧ p.A = A ∧ p.maskedKey = masked (whole q t c)) <$> call (Ora.a key.rho)
  | .phase t c p _ ts m got => (fun y => got = y ∧ ∃ S K, t = .batch S p.key K) <$> trueLists t.afterCommit p ts m (whole q t c)
/-- Each load and each online phase with no finding has true values, up to the two terms for collisions. -/
def EndsTrue : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) (dec : Reader G) (B : Cheaters D) n M (v : Gains), G.Ok → Reads D dec → Grows v →
  v.Bounds Threshold.Move.isOracle (B.kept dec n) → Sends Threshold.Move.isOracle (B.kept dec n) M →
  (model D).adv (.random (Oracle.law G)) G.corrupt (fun y g => (fun l => ∃ P ∈ l, ¬ P) <$>
    (y.1.2.mapM (Outcome.right fun i => (g.state i).2)).via fun z => .ask (.inl z) .ret) (B.kept dec n) ≤
    v.collide 1 (own G M) (1 / 2 ^ 384) + v.collide 1 (own G M) (1 / 2 ^ 512)
end MoulinMajority.Sealed.Identify
