import GyreHelped.Links.Witness.Signs.Defs
/-! # A relay on real links

This file writes one adversary of the game on real links that follows the protocol, with no corrupt party. It reads only the parties'
replies and the hash. It delivers each ciphertext, dealing, list and MAC as it was sent, forms the lanes of each round of shows from
what all helpers send, reads each coin from the hash at the digest of the common view, and learns the public key and the public part of
the group from what opened. It knows where the helpers' plan stands from the skeleton of the plan, which reads the public inputs alone
(`GyreHelped.Engine.Witness.Relay.Program`). It never calls the keyed oracle. -/
noncomputable section
namespace GyreHelped.Links.Witness
open Classical Function Common Common.Channels GyreHelped.Engine
open Finset hiding image
open GyreHelped.Engine.Witness (lanesFrom keySkeleton Off)
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key} {S : ℕ}

/-- The table that run `r` deals: the streams of key generation and of the batch named `rid`, the keys `Kᵢ` and the blinds, each as the
oracle gives it under the key that the two parties hold. -/
def Choice.table (C : Choice p L κ S) (σ : Fin S) (r : Run p) (rid : Digest) : Table p L :=
  (fun | (_, .inl _, k, a, b, x) => C.value σ r a b (.deal rid k) x | (_, .inr _, k, a, b, x) => C.value σ r a b (.keyDeal r k) x,
    fun (_, i, e) => C.value σ r (.inr i) (.inr i) (.key r) e, fun (_, a, e) => C.value σ r (.inl a) (.inl a) (.blind r) e)
/-- A coin that the adversary reads falls on a node of the folds. -/
def onNode : Mark p L κ | .oracle (.coin ..), y => decide (¬ Off y) | _, _ => false

/-! ## The links -/

variable (p) in
/-- The parties: the helpers, and the holders that are not helpers. -/
def members : Finset (Party p) := univ.image party
/-- What each party sent each peer in step 2 of the links: a ciphertext and a MAC. -/
abbrev Second (p : Setup) (κ : Capsule Key) := Party p → Option (Party p → Option (κ.CT × Key))
/-- Steps 1 and 2 of the links: each party shows its fresh key and sends its ciphertexts, and then takes those of its peers. -/
def linkUp₂ (r : Run p) (keys : Party p → κ.EK) : Prg p L κ (Second p κ) := do
  let one ← forEach (members p) (fun a => play (.first (role a) r keys)) none
  forEach (members p) (fun a => play (.second (role a) r (fun b => ((one b).map (·.1)).getD (keys b))
    fun b => ((one b).bind (·.2 a)).getD (κ.encaps (keys b)).support_nonempty.some.1)) none
/-- Step 3 of party `x`, on what its peers sent it in step 2. -/
def third (r : Run p) (keys : Party p → κ.EK) (two : Second p κ) (x : Role p) : Prg p L κ (Option ℕ) :=
  let got (b : Party p) := ((two b).bind (· (party x))).getD ((κ.encaps (keys b)).support_nonempty.some.1, 0)
  play (.third x r (fun b => (got b).1) fun b => (got b).2)

/-! ## One batch, or one key generation -/

/-- The relay's record: what the last dealing sent, the digest of the common view, the digest before the last echo, and the replies to the
last echo. -/
structure Ledger (p : Setup) where (mail : Role p → Fin p.M → List Fq) (dg before : Digest) (last : Fin p.M → Sent p)
/-- The record at the start, with the digest `d`. -/
def Ledger.start (d : Digest) : Ledger p := ⟨fun _ _ => [], d, 0, fun _ => ([], 0)⟩
/-- Each helper takes a step. -/
def steps (pid : Fin p.M → PId) (st : Fin p.M → Step p) : Prg p L κ (Fin p.M → Sent p) := each p.M fun j => play (.step (pid j) (st j))
/-- **The relay** of one batch or key generation along its skeleton, with the helpers' processes `pid`, the holders' dealings `hold` and the
hash input `node` that takes an input into the digest. It ends with the skeleton's public result, if it passes, and its record. -/
def drive {k : ℕ} {γ : Type} (node : Digest → Input k → Node p) (pid : Fin p.M → PId) (hold : Fin p.N → Fin p.M → List Fq) :
    Plan k Unit γ → Ledger p → Prg p L κ (Option γ × Ledger p)
  | .deal _ _ c, D => do
    let ys ← steps pid fun _ => .deal
    drive node pid hold c { D with mail := Sum.elim (fun i b => (ys i).1.getD b.val []) hold, dg := ← hashOf (node D.dg .dealt) }
  | .take c, D => do
    let _ ← steps pid fun j => .take fun a => D.mail a j
    drive node pid hold c { D with dg := ← hashOf (node D.dg .taken) }
  | .show v c, D => do
    let ys ← steps pid fun _ => .send
    let o := lanesFrom k v.length fun j => (ys j).1
    let _ ← steps pid fun _ => .shown (o.map List.ofFn)
    drive node pid hold (c o) { D with dg := ← hashOf (node D.dg (.shown o)) }
  | .echo c, D => do
    let ys ← steps pid fun _ => .echo
    let _ ← steps pid fun j => .pass fun b => (ys b).2 (.inl j)
    drive node pid hold c { D with dg := ← hashOf (node D.dg .echoed), before := D.dg, last := ys }
  | .list v c, D => do
    let ys ← steps pid fun _ => .send
    let _ ← steps pid fun _ => .lists fun j => (ys j).1.headD []
    let ps := polysOf p.M v.length fun j => (ys j).1.headD []
    drive node pid hold (c ps) { D with dg := ← hashOf (node D.dg (.listed ps)) }
  | .coin t c, D => do
    let x ← play (.oracle (.coin D.dg t))
    let _ ← steps pid fun _ => .toss
    drive node pid hold (c x) D
  | .sealed v c, D => do
    let ys ← steps pid fun _ => .send
    let _ ← steps pid fun j => .sealed (fun b => (ys b).1.headD []) fun b => (ys b).2 (.inl j)
    let ps := polysOf p.M v.length fun j => (ys j).1.headD []
    drive node pid hold (c ps) { D with dg := ← hashOf (node D.dg (.sealed ps)) }
  | .pass a, D => pure (some a, D)
  | .stop, D => pure (none, D)

variable (H : Bytes → Out) (E : Rho → Mat) (sl : Key.Slots L) (r : Run p) (t : TaskNo p)
/-- Setting B: each holder links and deals its key. -/
def dealKeys (keys : Party p → κ.EK) (two : Second p κ) : Prg p L κ (Fin p.N → List (List Fq)) :=
  each p.N fun i => if p.settingA then pure [] else do
    let n ← third r keys two (.inr i)
    Prod.fst <$> play (.step (.inr (n.getD 0)) .deal)
/-- **The relay of key generation**: all parties link, the holders of setting B deal their keys, the helpers follow their plan, and the
holders of setting B read the last messages. It gives the name of the key and the public key that opened. -/
def relayKey (keys : Party p → κ.EK) : Prg p L κ (Digest × Rho × Vec 6 Fq) := do
  let two ← linkUp₂ r keys
  let ns ← each p.M fun j => third r keys two (.inl j)
  let hold ← dealKeys r keys two
  let d ← hashOf (.name r)
  let y ← drive .keyNext (fun j => .inr ((ns j).getD 0)) (fun i b => (hold i).getD b.val []) (keySkeleton p E sl) (.start d)
  let pk := (y.1.map fun o => (o.rho, o.t)).getD (fun _ => 0, 0)
  let kid ← hashOf (.kid r y.2.before pk)
  let _ ← each p.N fun i => if p.settingA then pure false else play (.receive i r kid pk (fun a => (y.2.last a).1.headD [])
    (fun a => (y.2.last a).1.getD (i.val + 1) []) fun a => (y.2.last a).2 (.inr i))
  pure (kid, pk)
/-- The helpers start a batch under the key named `kid` and join the list of their nonces. It gives their processes and the batch's name. -/
def startBatch (kid : Digest) : Prg p L κ ((Fin p.M → ℕ) × Digest) := do
  let ns ← each p.M fun j => play (.start j r t)
  let n (j : Fin p.M) := ((ns j).map (·.1)).getD 0
  let ν (j : Fin p.M) := ((ns j).map (·.2)).getD 0
  let _ ← each p.M fun j => play (.join (n j) ν)
  pure (n, ← hashOf (.batch kid t ν))
/-- What the relay knows before the hand-off: the names of the key and of the batch, the public key and the public part of group 0. -/
structure Known (p : Setup) where (kid rid : Digest) (pk : Rho × Vec 6 Fq) (pub : Pub p)
/-- **The relay up to the hand-off**: key generation in run `r`, then a signing batch of task `t`. -/
def relay (keys : Party p → κ.EK) : Prg p L κ (Known p) := do
  let K ← relayKey E sl r keys
  let B ← startBatch r t K.1
  let y ← drive .next (fun j => .inl (B.1 j)) (fun _ _ => []) (signOn (0 : _ →ₗ[Fq] Unit) t (E K.2.1) 0 0) (.start B.2)
  pure ⟨K.1, B.2, K.2, (y.1.bind fun o => if h : 0 < t.val then
    some fun l => ((o ⟨0, h⟩).void l, Bare.lowD fun c => (o ⟨0, h⟩).d c l) else none).getD fun _ => (true, 0)⟩
/-- **The signer**: the relay, then the coordinator, whose signature it outputs. -/
def relaySigner (T : Finset (Fin p.N)) (level : ℕ) (senders : Finset (Fin p.M)) (l : Fin p.κ) (msg : Bytes) : Adversary p L κ :=
  fun keys => do
    let y ← relay E sl r t keys
    pure (r, msg, ← coord H E r y.pk y.kid y.rid y.pub T level senders l msg)
end GyreHelped.Links.Witness
