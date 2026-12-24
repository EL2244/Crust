import Refine.FrazilRobust.Statement.Held
import Rust.FrazilRobust.Funs.Ahead
/-! # A preparer in a batch and in the run for u

Section 5 of specs/frazil-robust.md, from Join to the pass. The calls on runs are taken as they return, and demand names what the claims
ask of their results. It also asks that a held batch with the name of a new one has its source, and that the batch in work holds as many drawn kits as its order
names when a slot covers its kits and at ready, which FitBench does not give. -/
noncomputable section
namespace Refine.FrazilRobust
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open Common (Bytes Vec)
open Refine.SeedEngine.Large (P)
open frazil_robust.holder (Holder)
open frazil_robust.ahead (Ahead Nonce)
open frazil_robust.batch (Layout Opening)
open frazil.batch (Lift Kits)
open seed_engine.run (Run)
open seed_engine.firm.claims (Signer)
open _root_.MoulinTables.Two (near)
open Refine.Mldsa (read)
open Refine.Frazil.Script (word vec)

/-- Steps on a state, which a refusal leaves as it then stands. -/
abbrev Acts (σ : Type) := ExceptT Abort (StateT σ Result)
def inside {σ α : Type} (x : Calling α) : Acts σ α := fun s => thenMap x.run (·, s)
def becomes {σ : Type} (s : σ) : Acts σ Unit := fun _ => .ok (.ok (), s)
/-- The code gives the reply and the state of these steps, where they return. -/
def Does {σ τ α β : Type} (rel : α → β → Prop) (same : τ → σ → Prop) (code : Result (Res α × τ)) (steps : Acts σ β) (s : σ) : Prop :=
  ∀ x, steps.run s = .ok x → code ⦃ y => Matches rel y.1 x.1 ∧ same y.2 x.2 ⦄
def numbers32 (l : List ℕ) : alloc.vec.Vec U32 := vec (l.map fun x => ⟨.ofNat 32 x⟩)
def salted (b : Bytes) : Array U8 32#usize := epsilon (bytes ·.val = b)
deriving instance Inhabited for draw.OfAttempt, draw.OfKit, dead.Aid

/-- The batch in work, the holder and its memory. -/
structure Bench where
  work : Ahead
  holder : Holder
  shelf : Shelf
namespace Bench
variable (b : Bench)
def group : Group := b.holder.share.group
def me : ℕ := b.holder.keys.me.val
def degree : ℕ := degreeOf b.holder.keys.terms
def site (y : ℕ) : Site := siteOf b.group.profile b.work.source y
def Member (y : ℕ) : Prop := (b.site y).members.testBit b.me
/-- The centres of part a of nonce n. -/
def centres (y a : ℕ) (n : Nonce) : List ℕ := (b.site y).centres b.group.profile a b.me ((b.site y).sent a b.me) (partAt _ n.x.val.val a)
/-- All is erased, and the batch waits no more. -/
def ended : Bench := { b with work := { b.work with stage := .Over, nonces := vec [], kits := ⟨vec []⟩ }
                              shelf := (b.shelf.change (bytes b.work.digest.val) ({ · with waits := false })).sweep }
/-- The nonce of attempt y has its sources and keys. It is formed once it has its planes, its description and, at a member, its Commit. -/
def Drew (y : ℕ) (n : Nonce) : Prop := Sized 1280 q n.drawn.mask.val ∧ Sized 1280 q n.drawn.lanes.val ∧ n.drawn.r.val.length = b.degree * 256 ∧
  Sized 256 P n.drawn.u.val ∧ n.keys.val.val.length = if b.Member y then b.group.profile.t.val else 0
def Formed (y : ℕ) (n : Nonce) : Prop := Sized (b.degree * 2816) (2 ^ 17) n.x.val.val ∧ n.described.val.length = 30752 ∧
  (b.Member y → n.message.val.val.length = (b.site y).size b.group.profile b.me)
def AllFormed : Prop := ∀ y < b.work.source.order.attempts.val, ∃ n ∈ heldNonce b.work y, b.Formed y n
/-- The batch in memory under the last digest is this one. -/
def Tied : Prop := ∀ x ∈ b.shelf.held (bytes b.work.digest.val), x.source = b.work.source
end Bench
structure FitBench (b : Bench) : Prop where
  shelf : FitShelf b.group b.shelf
  source : IsSource b.group b.work.source ∧ Recalls b.degree (some b.work)
  nonces : (b.work.nonces.val = [] ∨ b.work.nonces.val.length = b.work.source.order.attempts.val) ∧ ∀ y, ∀ n ∈ heldNonce b.work y, b.Drew y n
  kits : ∀ k ∈ b.work.kits.val.val, k.mask.val < P
  audited : (nats b.work.audited.val).Pairwise (· < ·) ∧ b.work.audited.val.length ≤ 8 ∧ ∀ y ∈ b.work.audited.val, y.val < b.work.source.order.attempts.val
  stage : match b.work.stage with
    | .Batch r L => Shaped b.work.source L ∧ b.shelf.length < 64 ∧ (∀ x ∈ b.work.nonces.val, x.isSome) ∧
        (seed_engine.run.firm.Run.phase r = .ok .Locked → b.work.nonces.val ≠ [] → b.AllFormed)
    | .Run _ O => b.AllFormed ∧ b.Tied ∧ 0 < b.work.source.order.attempts.val ∧
        (∀ x ∈ b.shelf.held (bytes b.work.digest.val), ∀ a ∈ x.attempts.val, a = none) ∧
        O.rows.val.length = min b.work.source.slots.val b.work.source.order.attempts.val
    | .Passed => b.Tied ∧ b.work.nonces.val.length = b.work.source.order.attempts.val ∧
        ∀ y ∈ nats b.work.audited.val, ∃ n ∈ heldNonce b.work y, b.Formed y n
    | _ => True

variable [X : Ext] (aes : Cipher)
def phaseOf {σ : Type} (r : Run) : Acts σ seed_engine.run.firm.Phase := inside (ask (seed_engine.run.firm.Run.phase r))
/-- The next 64 coins of the key for claims. -/
def nextCoins : Acts Holder (Array U8 64#usize) := fun h => thenMap (Signer.impl.coins h.signer) fun x => (.ok x.1, { h with signer := x.2 })
def onHolder {α : Type} (x : Acts Holder α) : Acts Bench α := fun b => thenMap (x.run b.holder) fun y => (y.1, { b with holder := y.2 })
/-- The next message of a run. -/
def sends {σ : Type} (r : Run) (k : Keys) : Acts σ (Bytes × Run) := do
  let x ← inside (ask (Run.send r k))
  let out ← inside (plainly (toExcept x.1))
  pure (bytes out.val, x.2)

/-- **Join:** the tests on the request, the source, the plan, the keys of the preparers and the start of the batch. -/
def joins (salt : seed_engine.name.Salt) (request : Slice U8) : Acts Holder (Ahead × Bytes) := do
  let h ← get
  let r ← inside (call (seed_engine.name.Request.decode request))
  inside (call (seed_engine.name.Request.admits r h.keys salt))
  inside (test (r.outsiders.val = 0) .Order)
  let birth ← inside (ask (seed_engine.firm.tally.Birth.of r (sliceOf (vec []))))
  inside (demand (birth.body.val.length < 2 ^ 60))
  let s ← inside (plainly (sourceOf h.share.group birth))
  let (L, G) ← inside (call (Layout.new h.share.group.profile h.keys.terms s))
  let crew ← if h.crew.preparers = r.preparers then pure h.crew else inside (call (seed_engine.firm.crew.Crew.new h.keys h.share.group.kid r.preparers))
  becomes { h with crew }
  let coins ← nextCoins
  let x ← inside (call (seed_engine.run.firm.Run.start_firm h.keys crew salt (r, sliceOf (vec [])) G coins))
  pure (⟨s, .Batch x.1 L, digestOf (zeros 64), digestOf (zeros 64), vec [], ⟨vec []⟩, vec [], none, false, false⟩, bytes x.2.val)

/-! ## The batch -/
/-- After Join the party draws its sources, and its own keys for Commit. -/
def drawnAll (b : Bench) : Bench := let s := b.work.source; let p := b.group.profile; let σ := ofBatch aes b.holder.keys (bytes s.rid.val)
  { b with work := { b.work with
    nonces := vec ((List.range s.order.attempts.val).map fun y => some ⟨⟨vec []⟩, epsilon (DrewAttempt σ p s.slots.val y), vec [],
      ⟨vec (if b.Member y then ((b.site y).keysOf b.me).map fun w => asK (σ.ownK w.1 w.2.2) else [])⟩, ⟨vec []⟩, ⟨salted (zeros 32)⟩⟩)
    kits := ⟨vec ((List.range s.order.kits.val).map fun y => epsilon (DrewKit σ s.slots.val y))⟩ } }
/-- The run holds count points of a wire of numbers or of bits. -/
def HasWide (r : Run) (m count : ℕ) (w : Usize) : Prop := w.val < r.store.points.val.length ∧ (Batch.numbers r.store.points w).length = m * count
def HasBits (r : Run) (m count : ℕ) (w : Usize) : Prop :=
  w.val < r.store.points.val.length ∧ (Batch.packedBits r.store.points w).length = m * ((count + 63) / 64)
/-- A lifted bit in lane i, modulo 2^64. An odd square counts as the even number below it. -/
def liftedAt (r : Run) (m count : ℕ) (l : Lift) (i : ℕ) : GR m 64 :=
  let h := heardIn r.store.publics; let ρ := laneG m 64 count (Batch.numbers r.store.points l.drawn) i
  l.square.elim ρ fun u => let θ := (nats (h.wide u.val))[i]!; liftedG ρ ((θ - θ % 2 : ℕ) : Zn 64) (l.kept.any fun v => bit (h.bits v.val) i)
/-- In its round a slot gives o - E_lo - ϱ. -/
def covers (b : Bench) (r : Run) (l : Kits × ℕ) : Acts Bench Run := do
  let s := b.work.source; let m := b.degree; let count := inSlotOf s.order.kits.val s.slots.val l.2; let node := SeedEngine.Batch.node r.plan l.1.covered.val
  let φ ← phaseOf r
  inside (demand (l.1.covered.val < r.plan.nodes.val.length))
  if φ = .Working ∧ r.done = node.ready then
    inside (demand (node.count.val = count ∧ b.work.kits.val.val.length = s.order.kits.val ∧ ∀ a ∈ l.1.circle.val ++ l.1.low.val,
      HasWide r m count a.drawn ∧ Lifted r.store.publics.val.length (heardIn r.store.publics) count a))
    inside (ask (Run.give_wide r l.1.covered (wordsOf (planes count fun i => ((weighedLifts l.1).map fun a => (a.2.val : GR m 64) * liftedAt r m count a.1 i).sum -
      along (genG m 64) m ((nats b.work.kits.val.val[s.slots.val * i + l.2]!.scaled.val)[·]!)))))
  else pure r
/-- At the pass of the last tally each nonce gets its description and its planes, and each member its Commit and salt. It gives the root. -/
def rooted (r : Run) (L : Layout) : Acts Bench Bytes := do
  let b ← get
  let s := b.work.source; let m := b.degree; let j := b.me
  inside (demand (Replied s L r.store.publics.val.length (heardIn r.store.publics) ∧ ∀ k < L.nonces.val.length, ∀ a < 2, ∀ l ∈ liftsOf L k a,
    HasWide r m (places a * inSlotOf s.order.attempts.val s.slots.val k) l.drawn))
  let coins ← onHolder nextCoins
  let all ← b.work.nonces.val.reduceOption.zipIdx.mapM fun x => do
    let text := description (heardIn r.store.publics) s L x.2
    let ρ := (drawnFor s L x.2).map fun w => let v := Batch.numbers r.store.points (word w.1)
      (List.range m).flatMap fun c => (v.drop (v.length / m * c + w.2.1)).take w.2.2
    let n := { x.1 with described := bytesOf text, x := ⟨wordsOf (nonceFrom m text ρ)⟩ }
    if b.Member x.2 then
      let message ← inside (rich ((b.site x.2).commit b.group j (b.centres x.2 0 n) (b.centres x.2 1 n) (nats n.drawn.mask.val) (elsK n.keys.val.val)))
      let salt := read (oracle "frazil-robust/salt" (bytes coins.val ++ bytes s.rid.val ++ le 2 x.2 ++ le 1 j)) 0 32
      pure ({ n with message := ⟨bytesOf message⟩, salt := ⟨salted salt⟩ }, [(b.site x.2).leaf j salt message])
    else pure (n, [])
  modify fun b => { b with work.nonces := vec (all.map (some ·.1)) }
  pure (rootOf (bytes s.rid.val) j (all.flatMap (·.2)))
/-- Kit y, with its verdict bits, its public terms and its mask plus the scaled e_o. -/
def kitOf (b : Bench) (r : Run) (L : Layout) (y : ℕ) : items.Kit :=
  let s := b.work.source; let t := toldOf (heardIn r.store.publics) s L y
  let point (w : Usize) := let v := Batch.packedBits r.store.points w
    ∑ c ∈ Finset.range b.degree with bit v (64 * (c * (v.length / b.degree)) + y / s.slots.val), 2 ^ c
  ⟨⟨.ofNat 64 ((b.work.kits.val.val[y]!.mask.val + near P (t.1 : ZMod (2 ^ 22))) % P)⟩,
    vec (L.kits.val[slotOf s y]?.elim [] (·.verdicts.val.map fun w => ⟨.ofNat 8 (point w)⟩)), ⟨⟨.ofNat 32 t.1⟩, ⟨.ofNat 128 t.2⟩⟩⟩
/-- **Ready:** kits and coins enter the memory under the last digest, and the run for u starts. A batch with no attempt ends. -/
def ready (r : Run) (L : Layout) (reply : Slice U8) : Acts Bench Bytes := do
  let x ← inside (ask (Run.finish r reply))
  let g ← inside (plainly (toExcept x.1))
  let b ← get
  let s := b.work.source; let o := s.order; let m := b.degree; let k := b.holder.keys
  inside (test (b.shelf.batch ((bytes g.val).take 8) = none) .Used)
  inside (demand (b.work.kits.val.val.length = o.kits.val ∧ Replied s L x.2.store.publics.val.length (heardIn x.2.store.publics) ∧
    (∀ h ∈ b.shelf, h.source.rid = s.rid → h.source = s) ∧ (∀ y < o.kits.val, (toldOf (heardIn x.2.store.publics) s L y).1 < 2 ^ 22) ∧
    ∀ l ∈ L.kits.val.zipIdx, ∀ w ∈ l.1.verdicts.val, HasBits x.2 m (inSlotOf o.kits.val s.slots.val l.2) w))
  becomes { b with
    work := { b.work with digest := g, kits := ⟨vec []⟩ }
    shelf := b.shelf ++ [⟨g, s, vec (.replicate o.attempts.val none), vec ((List.range o.kits.val).map fun y => some (kitOf b x.2 L y, .Free)),
      vec (.replicate o.coins.val true), true⟩] }
  if b.work.nonces.val = [] then
    modify Bench.ended
    pure []
  else
    let (O, G) ← inside (call (Opening.new k.terms s))
    let coins ← onHolder nextCoins
    let run ← inside (call (seed_engine.run.firm.Run.open_firm k (digestOf (runName b.group s (bytes g.val))) (sliceOf (vec [s.rid])) G coins))
    inside (demand (Lays s run.plan O))
    let run ← inside (giveRows Run.give_wide s m O (fun y => (heldNonce b.work y).elim [] (nats ·.x.val.val))
      (fun y => (heldNonce b.work y).elim [] fun n => negWide (nats n.drawn.r.val)) (keyPlanes b.holder.share) run)
    let y ← sends run k
    modify fun b => { b with work.stage := .Run y.2 O }
    pure y.1
/-- A reply in the batch. A failed tally gives an empty message and keeps the batch. -/
def inBatch (r : Run) (L : Layout) (reply : Slice U8) : Acts Bench Bytes := do
  let φ ← phaseOf r
  if φ = .Locked then ready r L reply else
  let k := (← get).holder.keys
  let x ← inside (ask (Run.take r k reply))
  let φ' ← phaseOf x.2
  let y ← if x.1 = .Err .Test ∧ (φ' = .Apart ∨ φ' = .Closed) ∧ (φ = .Joining ∨ φ = .Working) then pure ([], x.2) else do
    inside (plainly (toExcept x.1))
    if φ = .Joining ∧ φ' = .Working then modify (drawnAll aes)
    let b ← get
    let r ← L.kits.val.zipIdx.foldlM (covers b) x.2
    sends r k
  let φ'' ← phaseOf y.2
  let b ← get
  inside (demand (y.1.length < 2 ^ 60))
  let root ← if φ'' = .Locked ∧ b.work.nonces.val ≠ [] then rooted y.2 L else pure []
  modify fun b => { b with work.stage := .Batch y.2 L }
  pure (y.1 ++ root)

/-! ## The run for u -/
/-- What a member sends for attempt y at its pass: (A1) in the audited set, and else the salt and the Commit. -/
def sentAtPass (b : Bench) (y : ℕ) (n : Nonce) : Bytes :=
  if ¬ b.Member y then [] else if y ∈ nats b.work.audited.val then
    Shown.bytes ⟨bytes n.salt.val.val, elsK n.keys.val.val, b.centres y 0 n, b.centres y 1 n, nats n.drawn.mask.val⟩
  else bytes n.salt.val.val ++ bytes n.message.val.val
/-- The attempt that waits for its commitment, with û plus the scaled e_u. -/
def waitingOn (n : Nonce) (e : List ℕ) : stock.Ready :=
  ⟨⟨n.drawn.lanes, wordsOf (List.zipWith (fun u (v : ℕ) => (u + near P (v : ZMod (2 ^ 17))) % P) (nats n.drawn.u.val) e), numbers32 e⟩, vec [],
    digestOf (zeros 64), .Sent⟩
/-- **The pass.** Attempts outside the audited set are committed and their nonces erased. Audited ones take no mark. -/
def passes (e : ℕ → List ℕ) : Acts Bench Bytes := do
  let b ← get
  let i ← inside (plainly (orElse .Used (b.shelf.batch (bytes b.work.digest.val))))
  let all := b.work.nonces.val.reduceOption.zipIdx; let K := nats b.work.audited.val
  becomes { b with
    work := { b.work with stage := .Passed, nonces := vec (all.map fun x => if x.2 ∈ K then some x.1 else none) }
    shelf := b.shelf.modify i fun h => { h with waits := false, attempts := vec ((h.attempts.val.zip all).map fun x =>
      if x.2.2 ∈ K then x.1 else some (waitingOn x.2.1 (e x.2.2))) } }
  pure (all.flatMap fun x => sentAtPass b x.2 x.1)
/-- A reply in the run. The first one ends with the audited set. -/
def inRun (r : Run) (O : Opening) (reply : Slice U8) : Acts Bench Bytes := do
  let b ← get
  let s := b.work.source; let k := b.holder.keys
  let φ ← phaseOf r
  let x ← inside (ask (Run.take r k reply))
  let φ' ← phaseOf x.2
  if x.1 = .Err .Test ∧ φ = .Working ∧ φ' = .Closed then
    becomes { b with work.stage := .Run x.2 O }
    pure []
  else
  inside (plainly (toExcept x.1))
  if x.2.done.val = 1 ∧ φ = .Working then
    let bits ← inside (ask (seed_engine.run.firm.Run.appended x.2))
    let K ← inside (plainly (orElse .Malformed (setIn s.order.attempts.val (bytes bits.val))))
    becomes { b with work.audited := vec (K.map word) }
  let passed ← inside (ask (seed_engine.run.firm.Run.has_passed x.2 O.check))
  if passed then
    let views ← inside (ask (seed_engine.run.firm.Run.views x.2))
    let h := heardIn x.2.store.publics
    inside (demand ((∀ a ∈ O.rows.val.zipIdx, a.1.shown.val < x.2.store.publics.val.length ∧
      Sized (256 * inSlotOf s.order.attempts.val s.slots.val a.2) (2 ^ 17) (h.wide a.1.shown.val)) ∧ x.2.done.val < views.val.length))
    modify fun b => { b with work.last := views.val[x.2.done.val]! }
    passes (openedU h s O)
  else
    let y ← sends x.2 k
    modify fun b => { b with work.stage := .Run y.2 O }
    pure y.1
/-- **A step.** A refusal in the batch or in the run ends the batch. -/
def stepped (reply : Slice U8) : Acts Bench Bytes := do
  let b ← get
  let ending (x : Acts Bench Bytes) : Acts Bench Bytes := tryCatch x fun e => do modify Bench.ended; throw e
  match b.work.stage with
  | .Batch r L => ending (inBatch aes r L reply)
  | .Run r O => ending (inRun r O reply)
  | _ => throw .Order

/-! ## Claims -/
/-- The code holds this state, which fits, and the holder has changed in its signer and its keys of preparers alone. -/
def Benched (h : Holder) (y : Ahead × Holder × stock.Stock) (b : Bench) : Prop :=
  y.1 = b.work ∧ y.2.1 = b.holder ∧ y.2.2.val = b.shelf ∧ FitBench b ∧
    b.holder = { h with signer := b.holder.signer, crew := b.holder.crew }
/-- **Join, the steps and the end of a batch,** on all bytes. Giving a wire leaves the plan of a run. -/
def Prepares : Prop := ∀ aes, Sound aes → (∀ (r : Run) w x r', Run.give_wide r w x = .ok r' → r'.plan = r.plan) ∧
  ∀ h, FitHolder h →
  (∀ salt request, Does (fun a y => a.1 = y.1 ∧ bytes a.2.val = y.2 ∧ ∀ m : Shelf, FitShelf h.share.group m → m.length < 64 → FitBench ⟨y.1, h, m⟩)
    (fun h' y => h' = y ∧ y = { h with signer := y.signer, crew := y.crew }) (Ahead.join h salt request) (joins salt request) h) ∧
  ∀ A (st : stock.Stock), let b : Bench := ⟨A, h, st.val⟩; FitBench b →
    Ahead.end A st ⦃ A' st' => Benched h (A', h, st') b.ended ⦄ ∧
    ∀ reply, Does (bytes ·.val = ·) (Benched h) (Ahead.step A h st reply) (stepped aes reply) b

end Refine.FrazilRobust
