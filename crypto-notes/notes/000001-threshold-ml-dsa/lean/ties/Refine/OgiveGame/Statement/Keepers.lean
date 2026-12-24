import Refine.OgiveGame.Statement.Bytes
/-! # Requests to a keeper, and the part of the reduction that both forms share

The reduction stands between an adversary that sends bytes and the model's game. For each party it notes a keeper with all secret fields left blank.
From these notes it refuses what the text refuses on public values alone, it passes the rest on, and it writes the model's replies as bytes. -/
noncomputable section
namespace Refine.Ogive.Play
open Classical Finset Function Common MeasureTheory
open Rust (le)
open _root_.Ogive (Ora Bits Hash Key Salt Seats Seated Code Ask Listed H below padsOf picks)
variable {f : Shape} {Y : Setup f} {α Q : Type} {R : Q → Type}

/-! ## The text -/
/-- The calls of a keeper on bytes. With list the adversary names what the application approves. -/
inductive Request
  | forget (id : Bytes) | close (id : Bytes) | dropBlocks | commit (b : Bytes) | «open» (b : Bytes) | take (b : Bytes)
  | list (b did gid : Bytes) (i S : ℕ) (ctx msg : Bytes) | help (b : Bytes) | decline (b : Bytes)
  | score (b : Bytes) | release (b : Bytes) | reclaim (b : Bytes) | flags (b : Bytes) | call (b : Bytes)
def said (r : Keeper × Step Bytes) : Option Bytes × Keeper := (r.2.toOption, r.1)
def done (r : Keeper × Step Unit) : Option Bytes × Keeper := (r.2.toOption.map fun _ => [], r.1)
/-- The text takes a request. The host ends the pool of a Commit that aborts after (B0), which the text does itself unless pads ran out. -/
def Request.run [Shake] (φ : ℕ → Fns) (K : Keeper) : Request → Option Bytes × Keeper
  | forget id => (some [], K.forget id) | close id => (some [], K.close id) | dropBlocks => (some [], K.dropBlocks)
  | commit b => let r := K.commit (φ 0) b; if r.2 = .error .nobody then (none, r.1.forget (b.take 16)) else said r
  | «open» b => said (K.open (φ 0) b) | take b => done (K.take (φ 0) b)
  | list b did gid i S ctx msg => said (K.list (φ 0) b did gid i S ctx msg) | help b => said (K.help (φ 0) b) | decline b => done (K.decline b)
  | score b => said (K.score (φ 0) b) | release b => said (K.release (φ 1) b) | reclaim b => done (K.reclaim b)
  | flags b => said (K.flags (φ (((K.flags (φ 0) b).1.listOf b).elim 0 (·.chain.places.length))) b) | call b => said (K.call b)
/-- A List with a reply: whether the application approved it, d1, the set and the formatted message. -/
structure Replied where (own : Bool) (d1 : Bytes) (set : ℕ) (msg : Bytes)
/-- The entry of the list that a call with a reply has just opened. -/
def logged (own : Bool) (b : Bytes) (y : Option Bytes × Keeper) : List Replied := match y.1, readList b, y.2.lists.getLast? with
  | some _, .ok x, some l => [⟨own, l.d1, x.set, Rime.format x.ctx x.msg⟩] | _, _, _ => []
/-- What a request adds to the log, for its reply and the next keeper y. -/
def Request.answered : Request → Option Bytes × Keeper → List Replied
  | list b .., y => logged true b y | help b, y => logged false b y | _, _ => []
def signer (G : Group) (i : Y.Party) (piece : ℕ → Pair) : Signer := ⟨G, i + 1, keyName (i + 1), seedName, piece⟩
/-- What a win asks of the forged message, in the text and in the model. -/
inductive Goal | approvals | opened
/-- On approvals, fewer than T parties are corrupt or approved the message. On opened lists, no list on the message has a reply from each honest party of its
set. Lists are matched by d1, set and message, which fix the decoded request but for a collision. -/
def Goal.New (log : List (Y.Party × Replied)) (M : Bytes) : Goal → Prop
  | approvals => #{i : Y.Party | i = Y.u ∨ ∃ x, (i, x) ∈ log ∧ x.own ∧ x.msg = M} < Y.T
  | opened => ¬ ∃ e ∈ log, e.2.msg = M ∧ ∀ j : Y.Party, j ≠ Y.u → has e.2.set (j + 1) → ∃ own, (j, { e.2 with own := own }) ∈ log
def Goal.model : Goal → Ogive.Goal f Y.Γ | approvals => Ogive.Unapproved | opened => Ogive.Unopened
/-- The stock verifier on the table accepts, and the message is new. -/
def Wins (G : Goal) (g : Y.Tables) (k : PK) (log : List (Y.Party × Replied)) (o : Ogive.Forgery) : Prop :=
  fixed g (accepts _root_.Ogive.fips 55 k o.1 o.2) = .pure True ∧ G.New log o.1
instance (z : Ora f Y.Γ) : MeasurableSpace z.Ans := ⊤
/-- The mean from above, over tables that are drawn whole from the laws of the model's oracles. -/
def mean (w : Y.Tables → ENNReal) : ℝ := (⨅ (u : Y.Tables → ENNReal) (_ : Measurable u) (_ : w ≤ u),
  ∫⁻ g, u g ∂Measure.infinitePi fun z : Ora f Y.Γ => z.law.toMeasure).toReal

/-! ## The reduction -/
/-- A value with the property p, by choice. -/
def anyOf (p : α → Prop) : Option α := if h : ∃ x, p x then some h.choose else none
def hashOf (b : Bytes) : Hash := (anyOf (bits · = b)).getD 0
def seatsOf (S : ℕ) : Step (Seats f Y.Γ) := must .refused (anyOf fun x => Seated f x ∧ seats x = S)
/-- pid, for the name of a kept pool. -/
def pidIn (K : Keeper) (id : Bytes) : Hash := hashOf ((K.pools.find? (·.id = id)).elim [] (·.pid))
/-- Programs that call the model's oracles and send its moves. -/
abbrev Below (Y : Setup f) (R : Q → Type) := Prog (Ora f Y.Γ ⊕ Q) (Two Ora.Reply R)
def send (x : Q) : Below Y R (R x) := call (R := Two Ora.Reply R) (.inr x)
/-- Runs code that calls the hashes alone. -/
def openly (p : Code f Y.Γ α) : Below Y R α := p.via fun
  | .inl y => call (R := Two Ora.Reply R) (.inl (.inl y)) | .inr (.inl x) => call (R := Two Ora.Reply R) (.inl (.inr (.inl x)))
  | .inr (.inr x) => pure x.law.support_nonempty.some
/-- The moves of the model at one party. list gets d₁ and the place, and it first closes a list under d₁ that the text has dropped. -/
structure Wire (Y : Setup f) (R : Q → Type) where
  commit : Hash → ℕ → ℕ → Below Y R (Option (Hash × (Fin 64 → Y.Γ.ρ.Half) × Option Key))
  «open» : Hash → ℕ → ℕ → (Fin f.places → Hash) → (Fin 64 → Y.Γ.ρ.Wrap) → Option Key → Below Y R (Option (Salt × (Fin f.places → Salt)))
  take : Hash → ℕ → ℕ → (Fin f.places → Salt) → Below Y R (Option Unit)
  list : Hash → Ask f Y.Γ → ℕ → Below Y R (Option Bytes)
/-- Goes on if the tests on the notes pass. -/
def onPass (x : Keeper × Step α) (next : Keeper → α → Below Y R (Option Bytes × Keeper)) : Below Y R (Option Bytes × Keeper) :=
  match x with | (K, .ok y) => next K y | (K, .error _) => pure (none, K)
/-- Goes on if the model replies, and else the notes are K. -/
def onReply (K : Keeper) (x : Below Y R (Option α)) (next : α → Below Y R (Bytes × Keeper)) : Below Y R (Option Bytes × Keeper) := do
  (← x).elim (pure (none, K)) fun y => Prod.map some id <$> next y
variable (W : Wire Y R) (k : PK) (K : Keeper) (b : Bytes)
def commits : Below Y R (Option Bytes × Keeper) := onPass (K, K.admits b) fun K n =>
  let (id, a, c) := readHead b; let x := K.pools[n]!
  onReply (K.forget id) (W.commit (hashOf x.pid) a c) fun (cm, parts, lk) =>
    pure (bits cm ++ (first c parts).flatMap (Y.ρ.enc <| vals ·) ++ lk.elim [] bits, { K with
      pools := K.pools.set n { x with next := a + c }
      blocks := K.blocks ++ [⟨id, a, c, [], [], [], none⟩] })
def opens : Below Y R (Option Bytes × Keeper) := onPass (K.onBlock b fun K y n => do
    need ((readHead b).2.2 = y.count ∧ y.opened = none) .refused
    let r ← must .malformed <| anyOf fun r : (Fin f.places → Hash) × (Fin 64 → Y.Γ.ρ.Wrap) × Option Key =>
      r.2.1 = below y.count r.2.1 ∧ (r.2.2.isSome ↔ f ≠ .three) ∧
      b.drop 19 = joined r.1 ++ sumBytes y.count r.2.1 ++ r.2.2.elim [] bits
    pure (K, y, n, ← seatsOf (Y := Y) K.pools[n]!.set, r)) fun K (y, n, S, cm, sum, lk) =>
  let x := K.pools[n]!; let pid := hashOf x.pid
  onReply K (W.open pid y.first y.count cm sum lk) fun (sd, gates) => do
    let ct ← openly (H (.content pid S y.first y.count cm sum))
    pure (bits sd ++ (partners (formOf f) x.p).flatMap ((List.ofFn fun l => bits (gates l))[·]!), { K with
      pools := lk.elim K.pools fun z => K.pools.set n { x with link := some [], taken := bits z }
      blocks := K.blocks ++ [{ y with opened := some (joined cm, sumVals y.count sum, bits ct) }] })
def takes : Below Y R (Option Bytes × Keeper) := onPass (K.onBlock b fun K y n => do
    let (_, sums, ct) ← must .refused y.opened
    need ((readHead b).2.2 = y.count) .refused
    let sd ← must .malformed <| anyOf fun sd : Fin f.places → Salt => b.drop 19 = joined sd
    let sum ← must .refused <| anyOf fun x : Fin 64 → Y.Γ.ρ.Wrap => x = below y.count x ∧ sumVals y.count x = sums
    pure (K, y, n, ← seatsOf (Y := Y) K.pools[n]!.set, sd, sum, ct)) fun K (y, n, S, sd, sum, ct) =>
  let x := K.pools[n]!; let pid := hashOf x.pid
  onReply K (W.take pid y.first y.count sd) fun _ => do
    let pad ← openly <| each f.places fun l => (fun z => (padsOf y.count z.2).getD 0) <$> H (.commit pid y.first y.count (S l) (sd l))
    let w := first y.count fun t : Fin 64 => Y.Γ.ρ.opened (sum t - f.add fun l => pad l t)
    pure ([], { K with free := K.free ++ w.zipIdx.map fun v => ⟨y.pool, x.set, y.first + v.2, ct, v.1, []⟩ })
/-- A stage with its places and its called place alone. -/
def noted (places : List ℕ) (called : ℕ) : Stage := ⟨[], [], places, [], [], [], [], called⟩
/-- List but for (L3). All its tests read public values. -/
def lists (x : Asked) : Below Y R (Option Bytes × Keeper) := onPass (K, do
    let pool := K.pools[← K.pool x.pool]!
    need (x.set = pool.set ∧ (∀ i, has x.approvers i → has x.set i) ∧ size x.approvers = Y.T ∧
      f.Slots x.slots ∧ (f = .three ∨ pool.link.isSome) ∧ x.attempts.Nodup) .refused
    let attempts ← x.attempts.mapM fun y => must .refused (K.free.find? (Names x.set y ·))
    pure (pool, attempts, ← seatsOf (Y := Y) x.set)) fun K (pool, attempts, S) => do
  let r : Ask f Y.Γ := ⟨hashOf pool.pid, S, {i | has x.approvers (i + 1)}, x.slots, x.attempts.map fun y => (pidIn K y.1, y.2),
    Rime.format x.ctx x.msg⟩
  let mu ← openly (digest _root_.Ogive.fips k r.msg)
  let d ← openly (H (.list r.pid S r.approvers r.w mu (attempts.map fun a => (a.j, hashOf a.ct))))
  if K.lists.length < 16 ∧ ∀ l ∈ K.lists, l.id ≠ nameOf (bits d) then onReply K (W.list d r pool.p) fun y => pure (y, { K with
    free := lessNamed K.free x.set x.attempts
    lists := K.lists ++ [⟨nameOf (bits d), x.pool, bits d, mu, x.slots, attempts, .listed, [], [], 0, noted [] 0, .new⟩] })
  else pure (none, K)
/-- The places with a pick among the next n places of a list. -/
def found (A : Mat) (t : Vec 6 Fq) (l : Listing) (coin : Fin f.groups → Key) (n : ℕ) : Below Y R (List ℕ) :=
  List.map (·.1) <$> openly (picks A t (hashOf l.d1) (⟨0, l.mu, l.attempts.map (⟨0, 0, 0, ·.w, 0⟩), ()⟩ : Listed Unit) coin l.done n)
/-- A request of the other form is refused, and its list is dropped. -/
def foreign : Below Y R (Option Bytes × Keeper) := pure (done (K.onList b fun _ _ => .error .refused))
/-- The requests on pools, blocks and lists. The form adds the steps after the message. -/
def shared (after : Request → Below Y R (Option Bytes × Keeper)) : Request → Below Y R (Option Bytes × Keeper)
  | .forget id => pure (some [], K.forget id) | .close id => pure (some [], K.close id) | .dropBlocks => pure (some [], K.dropBlocks)
  | .decline b => pure (done (K.decline b)) | .commit b => commits W K b | .open b => opens W K b | .take b => takes W K b
  | .list b did gid i S ctx msg => onPass (K, do
      let x ← readList b; need (did = K.s.g.did ∧ gid = Y.gid ∧ i = K.s.i ∧ x.set = S ∧ x.ctx = ctx ∧ x.msg = msg) .refused; pure x) (lists W k)
  | .help b => onPass (K, do let x ← readList b; need (¬ has x.approvers K.s.i) .refused; pure x) (lists W k)
  | x => after x
end Refine.Ogive.Play
