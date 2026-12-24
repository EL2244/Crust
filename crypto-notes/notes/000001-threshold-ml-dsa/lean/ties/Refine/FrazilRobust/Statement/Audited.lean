import Refine.FrazilRobust.Statement.Ahead
/-! # A preparer after its pass, and in a dead batch

(A2), single keys, the commitments, accounts and questions in sections 4, 5 and 7 of specs/frazil-robust.md. -/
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
open frazil_robust.ahead (Ahead)
open seed_engine.firm.account.sheet (Sheet)
open Refine.Frazil.Script (word vec)

namespace Bench
variable (aes : Cipher) (b : Bench)
def audited : List ℕ := nats b.work.audited.val
def Passed : Prop := b.work.stage = .Passed
/-- The points of all keys of the audited attempts, and the sums on the bytes v. -/
def points : List K := pointsOf aes b.holder.keys b.work.source (keysOf b.group.profile b.work.source b.audited)
def totals (v : Bytes) : Option (List Totals) := b.audited.mapM fun y => do
  let n ← heldNonce b.work y
  let w ← blend b.group.profile (bytes b.work.last.val) y v
  pure (w.sums b.degree (nats n.x.val.val) (nats n.drawn.mask.val) (pointsOf aes b.holder.keys b.work.source (b.site y).keys))
/-- An attempt that waits takes its commitment and d_a, and is free. -/
def committed (x : Ident) (w : Bytes) (a : stock.Ready) : stock.Ready := if a.mark = .Sent then
  { a with w := vec ((split 14 1536 (number w)).map fun v => ⟨.ofNat 16 v⟩), d := digestOf (attemptDigest x w), mark := .Free } else a
/-- The commitments of the attempts outside the audited set, in order. -/
def taking (body : Bytes) : Bench := let g := bytes b.work.digest.val
  { b with shelf := b.shelf.change g fun h => { h with attempts := vec (h.attempts.val.mapIdx fun y a => if y ∈ b.audited then a else
      a.map (committed (g, y) ((body.drop (2688 * (y - b.audited.countP (· < y)))).take 2688))) } }
end Bench

variable [X : Ext] (aes : Cipher)
/-- **(A2),** once. -/
def summing (v : Bytes) : Acts Bench Bytes := do
  let b ← get
  inside (test (b.Passed ∧ b.work.late = none ∧ b.audited ≠ []) .Order)
  inside (test (v.length = 32) .Malformed)
  becomes { b with work.late := some (salted v) }
  (·.flatMap Totals.bytes) <$> inside (rich (b.totals aes v))
/-- **Single keys,** once and after (A2). -/
def keying (v : Bytes) : Acts Bench Bytes := do
  let b ← get
  inside (test (b.Passed ∧ b.work.late.isSome ∧ ¬ b.work.single ∧ v = []) .Order)
  becomes { b with work.single := true }
  pure ((b.points aes).flatMap kBytes)
/-- **Take,** which ends the audit. -/
def takes (body : Bytes) : Acts Bench Unit := do
  let b ← get
  inside (test b.Passed .Order)
  inside (test (body.length = 2688 * (b.work.source.order.attempts.val - b.audited.length)) .Malformed)
  becomes (b.taking body).ended
/-- A batch whose tally has failed is opened, and its nonces are erased. After a failed Join nothing opens. -/
def killed : Acts Bench Unit := do
  let b ← get
  let .Batch r L := b.work.stage | pure ()
  let dead (r : seed_engine.run.Run) (aid : dead.Aid) : Bench :=
    { b with work := { b.work with stage := .Dead r ⟨aid, b.work.kits⟩, nonces := vec [], kits := ⟨vec []⟩ } }
  let φ ← phaseOf r
  if φ = .Apart then becomes (dead r ⟨0#usize, vec []⟩) else
  inside (test (φ = .Closed ∧ r.done.val = r.plan.rounds.val.length) .Order)
  inside (demand (Replied b.work.source L r.store.publics.val.length (heardIn r.store.publics)))
  let x ← inside (ask (seed_engine.run.dead.Run.open_batch r))
  match x.1 with
  | .Ok _ => becomes (dead x.2 (epsilon (IsAid (heardIn r.store.publics) b.work.source L)))
  | .Err e => do
    becomes { b with work.stage := .Batch x.2 L }
    throw e
/-- The case that a request calls for, with the shadow's sheet and what goes beside it. -/
def caseFor (b : Bench) (request : Bytes) : Calling ((Bytes × Sheet) × Bytes) :=
  let s := b.work.source; let t := b.holder.keys.terms; let j := b.me
  match b.work.stage with
  | .Passed =>
    if request = [3] then do
      let v ← plainly (orElse .Order b.work.late)
      let sums ← rich (b.totals aes (bytes v.val))
      let texts := describedIn b.work b.audited
      (·, texts) <$> sumsShadow b.group t j s (bytes b.work.last.val) (bytes v.val) b.audited texts sums
    else if request = [4] ∧ b.work.single then (·, []) <$> keysShadow b.group t j s b.audited (b.points aes) else plainly (.error .Order)
  | .Run r _ => do
    test (request = [5]) .Order
    let I := seed_engine.run.Run.Insts.Seed_engineFirmAccountRecordSent
    let texts := describedIn b.work (List.range s.order.attempts.val)
    let x ← checkShadow I t s (bytes b.work.digest.val) texts r
    let sheet ← call (thenMap (rowsSheet I x.2 b.holder.keys.me none r) (·.1))
    pure ((x.1, sheet), texts)
  | .Dead r own => do
    test (request.head? = some 6) .Order
    let row ← rowIn s r.plan request.tail
    test (request.length = 10) .Malformed
    let claim ← call (seed_engine.run.dead.Run.basic dead.Own.Insts.Seed_engineFirmDisputeHeld r b.holder.keys own row)
    let views ← ask (seed_engine.run.firm.Run.views r)
    let last ← beforeCommit r.plan views.val
    (·, []) <$> basicShadow t j s r.plan (digestOf last) row claim
  | _ => plainly (.error .Order)
/-- **One account for a batch,** with its run and audit. -/
def accounting (request : Bytes) : Acts Bench Bytes := do
  inside (test (¬ (← get).work.proved) .Used)
  if request.head? = some 6 then killed
  let b ← get
  let c ← inside (caseFor aes b request)
  let A := { b.work with proved := true }
  fun _ => thenMap (ownAccount aes b.holder c.1.1 c.2 c.1.2 (some A)) fun x => (x.1, { b with work := A, holder := x.2 })
/-- **A question** in a dead batch. Before a signed value of a key, share and seeds must give their digest again. -/
def asking (request : Slice U8) : Acts Bench Bytes := do
  killed
  let b ← get
  inside (test ((bytes request.val).head? = some 8 → MadeOn b.holder.share b.holder.keys) .Test)
  let .Dead r own := b.work.stage | throw .Order
  fun _ => thenMap (seed_engine.run.dead.Run.claim dead.Own.Insts.Seed_engineFirmDisputeHeld r b.holder.keys (b.holder.signer, b.group.kid) own request)
    fun x => ((toExcept x.1).map (bytes ·.val), { b with work.stage := .Dead x.2.1 own, holder.signer := x.2.2 })

/-- **The calls after the pass and on a dead batch,** on all bytes. The state fits again, and of the holder only the signer changes. -/
def Audits : Prop := ∀ aes, Sound aes → ∀ h A (st : stock.Stock) (v : Slice U8), FitHolder h → let b : Bench := ⟨A, h, st.val⟩; FitBench b →
  let Same (A' : Ahead) (h' : Holder) (m : Shelf) (y : Bench) := (⟨A', h', m⟩ : Bench) = y ∧ FitBench y ∧ h' = { h with signer := h'.signer }
  Does (bytes ·.val = ·) (Same · h st.val) (Ahead.sums A h v) (summing aes (bytes v.val)) b ∧
  Does (bytes ·.val = ·) (Same · h st.val) (Ahead.keys A h v) (keying aes (bytes v.val)) b ∧
  Does (· = ·) (fun y => Same y.1 h y.2.val) (Ahead.take A st v) (takes (bytes v.val)) b ∧
  Does (bytes ·.val = ·) (fun y => Same y.1 y.2 st.val) (Ahead.account A h v) (accounting aes (bytes v.val)) b ∧
  Does (bytes ·.val = ·) (fun y => Same y.1 y.2 st.val) (Ahead.question A h v) (asking v) b

omit X in
/-- **An audited attempt takes no mark,** at the pass or with the commitments, and a pass erases each other nonce. -/
def Unmarked : Prop := (∀ (b b' : Bench) e out, FitBench b → (∃ r O, b.work.stage = .Run r O) → (passes e).run b = .ok (.ok out, b') →
  ∀ y < b.work.source.order.attempts.val, let x := (bytes b.work.digest.val, y)
    if y ∈ b.audited then b'.shelf.attemptMark x = none else b'.shelf.attemptMark x = some .Sent ∧ heldNonce b'.work y = none) ∧
  ∀ (b : Bench) body, ∀ y ∈ b.audited, let x := (bytes b.work.digest.val, y); (b.taking body).shelf.attemptMark x = b.shelf.attemptMark x

end Refine.FrazilRobust
