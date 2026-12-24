import GyreHelped.Engine.Witness.Relay.Never
import GyreHelped.Witness.LayerGame
/-! # A coordinator that relays

This file writes one adversary of the engine's game that follows the protocol. As the coordinator it reads only the replies of
the parties: it delivers each dealing as it was sent, forms the lanes of each round of shows from what all helpers send, hands all
helpers' lists to each, reads each coin from the coin hash, and sums the hand-off and the three rounds. It knows where the helpers'
plan stands from the *skeleton*: the same plan on held values of a one-point type, which reads the public inputs alone. For its
corrupt parties it runs the game's own steps on a table of its own (`Own`), and names their streams from that table.

Three adversaries are built on the relay. `relayForger` relays one key generation and searches for a signature. `relaySigner` relays
a key generation, a batch, the hand-off of its group 0 and the three rounds of one attempt on one lane, with no retry.
`relayThenForge` does the same, and searches for a signature on another message only if no party refused and the relayed
signature is accepted. -/
noncomputable section
namespace GyreHelped.Engine.Witness
open Classical Function Common Polynomial
open Finset hiding image
open Gyre.Online (cOf ctOf muOf)
open GyreHelped.Layer (Share KeyShare highOfPacked lockOf)

variable {p : Setup} {L : Layer.LockField} {κ : ℕ} {γ : Type}

/-! ## The corrupt parties' coins -/

/-- The coins of the corrupt parties: a table, from which they take their streams, keys and blinds; answers, from which they take
their streams of the hand-off; their seeds of round 3; and the nonce that a corrupt party lists. -/
structure Own (p : Setup) (L : Layer.LockField) where (ω : Table p L) (O : Fix p L) (g : Fin p.N → L.F) (z : Nonce p)
/-- The stream that the adversary names from `a` to `b`: that of its own table (a party has no stream to itself). -/
def Own.stream (w : Own p L) (r : Run p) (d : Dealing p) (k : ℕ) (a b : Role p) : ℕ → Fq :=
  if a = b then 0 else w.ω.streams r d k a b
/-- A listed nonce: the number that a party's start gave, or the corrupt parties' nonce. -/
def Own.nonce (w : Own p L) (n : Option ℕ) : Nonce p := (n.bind fun n => if h : n < p.procs then some ⟨n, h⟩ else none).getD w.z

/-! ## Steps of processes -/

/-- A move on a process, without its number. -/
inductive Step (p : Setup)
  | deal (named : Role p → ℕ → Fq) | take (named : Role p → ℕ → Fq) (got : Role p → List Fq) | send | shown (o : List (List Fq))
  | echo | pass | lists (Ls : Fin p.M → List Fq) | sealed (Ls : Fin p.M → List Fq) | toss
/-- The move on process `n`. -/
def Step.move : Step p → PId → Move p L
  | .deal nm, n => .deal n nm | .take nm got, n => .take n nm got | .send, n => .send n | .shown o, n => .shown n o
  | .echo, n => .echo n | .pass, n => .pass n | .lists Ls, n => .lists n Ls | .sealed Ls, n => .sealed n Ls | .toss, n => .toss n
/-- The move on process `n`, asked of the game. -/
def Step.ask : Step p → PId → Prg p L (List (List Fq))
  | .deal nm, n => Witness.move (.deal n nm) | .take nm got, n => Witness.move (.take n nm got) | .send, n => Witness.move (.send n)
  | .shown o, n => Witness.move (.shown n o) | .echo, n => Witness.move (.echo n) | .pass, n => Witness.move (.pass n)
  | .lists Ls, n => Witness.move (.lists n Ls) | .sealed Ls, n => Witness.move (.sealed n Ls) | .toss, n => Witness.move (.toss n)

variable (H : Bytes → Out) (E : Rho → Mat) (sl : Key.Slots L) (w : Own p L)
/-- The game's own step of a process on the table `ω`. -/
abbrev stepOn (ω : Table p L) (st : Step p) (n : PId) (s : State p L) : Inner p L (List (List Fq) × State p L) :=
  procStep E sl (fun _ _ _ _ v => v) ω (st.move n) n s
/-- What a corrupt party's process sends at a step: the game's own step, run on the corrupt parties' coins in a state of its own. -/
def Own.reply (st : Step p) (y : PId × State p L) : List (List Fq) := (runOn w.O (stepOn E sl w.ω st y.1 y.2)).1

/-! ## One batch, or one key generation -/

/-- The helpers' processes of one batch or key generation, as the coordinator knows them: the run and the dealing, each new process,
the number of each honest helper's process, a state that holds one process alone, the input of a coin, and what each holder dealt
each helper. -/
structure Crew (p : Setup) (L : Layer.LockField) (κ : ℕ) where
  (run : Run p) (dealing : Dealing p) (base : Fin p.M → Proc p κ) (pid : Fin p.M → PId) (alone : Proc p κ → PId × State p L)
  (coinIn : List (Input κ) → Tag → CoinIn p) (hold : Fin p.N → Fin p.M → List Fq)
/-- The coordinator's record: the counts of the dealings, what it delivered at each take (by sender and receiver), the common view,
what the last dealing sent, and the replies to the last echo. -/
structure Desk (p : Setup) (κ : ℕ) where
  (cs : List Deal.Count) (gs : List (Role p → Fin p.M → List Fq)) (V : List (Input κ)) (mail : Role p → Fin p.M → List Fq)
  (last : Fin p.M → List (List Fq))
/-- The record at the start. -/
def Desk.empty : Desk p κ := ⟨[], [], [], fun _ _ => [], fun _ => []⟩
/-- The record after one more input. -/
def Desk.next (D : Desk p κ) (e : Input κ) : Desk p κ := { D with V := D.V ++ [e] }

variable (C : Crew p L κ)
/-- Helper `j`'s process at the record: its streams with corrupt parties are named from the corrupt parties' table. -/
def Crew.proc (D : Desk p κ) (j : Fin p.M) : Proc p κ :=
  { C.base j with
    dealNamed := (List.range D.cs.length).map fun k => w.stream C.run C.dealing k (.inl j), counts := D.cs,
    takeNamed := (List.range D.gs.length).map fun k a => w.stream C.run C.dealing k a (.inl j),
    got := D.gs.map fun g a => g a j, view := D.V, halted := false }
/-- Each helper takes its step and replies: an honest one in the game, a corrupt one on the corrupt parties' coins. -/
def Crew.askAll (D : Desk p κ) (st : Fin p.M → Step p) : Prg p L (Fin p.M → List (List Fq)) :=
  each p.M fun j => if j ∈ p.Ch then pure (w.reply E sl (st j) (C.alone (C.proc w D j))) else (st j).ask (C.pid j)
/-- Each honest helper takes its step. -/
def Crew.tellAll (st : Fin p.M → Step p) : Prg p L (Fin p.M → List (List Fq)) :=
  each p.M fun j => if j ∈ p.Ch then pure [] else (st j).ask (C.pid j)
/-- The record after a dealing with the replies `ys`. -/
def Crew.dealt (D : Desk p κ) (c : Deal.Count) (ys : Fin p.M → List (List Fq)) : Desk p κ :=
  { D with cs := D.cs ++ [c], V := D.V ++ [.dealt], mail := Sum.elim (fun i b => (ys i).getD b.val []) C.hold }
/-- The record after a take of what the last dealing sent. -/
def Desk.taken (D : Desk p κ) : Desk p κ := { D with gs := D.gs ++ [D.mail], V := D.V ++ [.taken] }
/-- The lanes of `n` shows, through what all helpers sent. -/
def lanesFrom (κ n : ℕ) (ys : Fin p.M → List (List Fq)) : List (Fin κ → Fq) :=
  (List.range n).map fun i => throughLanes κ univ fun j => ((ys j).headD []).getD i 0

/-- **The relay** of one batch or key generation along its skeleton. It ends with the skeleton's public result, if it passes, and its
record. -/
def Crew.drive : Plan κ Unit γ → Desk p κ → Prg p L (Option γ × Desk p κ)
  | .deal r n k, D => do
    let ys ← C.askAll E sl w D fun j => .deal (w.stream C.run C.dealing D.cs.length (.inl j))
    drive k (C.dealt D ⟨r, n⟩ ys)
  | .take k, D => do
    let _ ← C.tellAll fun j => .take (fun a => w.stream C.run C.dealing D.gs.length a (.inl j)) fun a => D.mail a j
    drive k D.taken
  | .show v k, D => do
    let ys ← C.askAll E sl w D fun _ => .send
    let o := lanesFrom κ v.length ys
    let _ ← C.tellAll fun _ => .shown (o.map List.ofFn)
    drive (k o) (D.next (.shown o))
  | .echo k, D => do
    let ys ← C.askAll E sl w D fun _ => .echo
    let _ ← C.tellAll fun _ => .pass
    drive k { D.next .echoed with last := ys }
  | .list v k, D => do
    let ys ← C.askAll E sl w D fun _ => .send
    let _ ← C.tellAll fun _ => .lists fun j => (ys j).headD []
    let ps := polysOf p.M v.length fun j => (ys j).headD []
    drive (k ps) (D.next (.listed ps))
  | .coin t k, D => do
    let r ← move (.coin (C.coinIn (Input.hashed D.V) t))
    let _ ← C.tellAll fun _ => .toss
    drive (k r) (D.next (.coin r))
  | .sealed v k, D => do
    let ys ← C.askAll E sl w D fun _ => .send
    let _ ← C.tellAll fun _ => .sealed fun j => (ys j).headD []
    let ps := polysOf p.M v.length fun j => (ys j).headD []
    drive (k ps) (D.next (.sealed ps))
  | .pass a, D => pure (some a, D)
  | .stop, D => pure (none, D)

/-! ## Key generation -/

/-- A state that holds one process of key generation. -/
def keyAlone (x : Proc p 1) : PId × State p L := (.inr 0, { (State.empty : State p L) with keys := [x] })
/-- The helpers of run `r`'s key generation, with the numbers `ns` of the honest ones' processes. -/
def keyCrew (r : Run p) (ns : Fin p.M → ℕ) (hold : Fin p.N → Fin p.M → List Fq) : Crew p L 1 :=
  ⟨r, .inr (), fun j => Proc.start (.inl j) r 0 (fun _ => 0, 0), fun j => .inr (ns j), keyAlone, fun V t => (.inr (r, V), t), hold⟩
variable (p) in
/-- The skeleton of key generation. -/
def keySkeleton : Plan 1 Unit (Key.Held Unit p.N L.ℓ sl.d) :=
  .deal 0 0 (Key.plan sl p.N p.M p.h p.levels E 0 ⟨0, 0, 0, 0⟩ 0 0 0 0)
/-- What a helper's last message gives every holder (setting B): its values less its masks. -/
def lastAll (last : Fin p.M → List (List Fq)) (a : Fin p.M) (v : ℕ) : Fq := ((last a).headD []).getD v 0
/-- What a helper's last message gives holder `i`: its points of the masks. -/
def lastTo (last : Fin p.M → List (List Fq)) (i : Fin p.N) (a : Fin p.M) : List Fq := (last a).getD (i.val + 1) []

/-- The end of a key generation, as the coordinator knows it: `ρ` and `t`, the helpers' processes, and their last messages. -/
structure KeyEnd (p : Setup) where (pk : Rho × Vec 6 Fq) (xs : Fin p.M → Proc p 1) (last : Fin p.M → List (List Fq))

/-- Setting B: each holder starts and deals its key. -/
def dealKeys (r : Run p) : Prg p L (Fin p.N → List (List Fq)) :=
  each p.N fun i => if p.settingA then pure [] else
    if i ∈ p.Cs then pure (w.reply E sl (.deal (w.stream r (.inr ()) 0 (.inr i))) (keyAlone (Proc.start (.inr i) r 0 (fun _ => 0, 0))))
    else do
      let n ← move (.keygen (.inr i) r)
      (Step.deal (w.stream r (.inr ()) 0 (.inr i))).ask (.inr (n.getD 0))
/-- **The relay of key generation** in run `r`: the honest helpers start, the holders of setting B deal their keys, the helpers follow
their plan, and the honest holders of setting B read the last messages. -/
def relayKey (r : Run p) : Prg p L (KeyEnd p) := do
  let ns ← each p.M fun j => if j ∈ p.Ch then pure none else move (.keygen (.inl j) r)
  let hold ← dealKeys E sl w r
  let C : Crew p L 1 := keyCrew r (fun j => (ns j).getD 0) fun i b => (hold i).getD b.val []
  let y ← C.drive E sl w (keySkeleton p E sl) Desk.empty
  let _ ← each p.N fun i => if p.settingA ∨ i ∈ p.Cs then pure false else
    move (.receive i r ⟨y.2.V.dropLast, lastAll y.2.last, lastTo y.2.last i, fun a => w.stream r (.inr ()) 0 (.inl a) (.inr i)⟩)
  pure ⟨(y.1.map fun o => (o.rho, o.t)).getD (fun _ => 0, 0), C.proc w y.2, y.2.last⟩

/-- A holder's shares of `s₁` and of each `σᵢ`, from its values in the order of `heldValues`. -/
def keyShare (v : ℕ → Fq) : KeyShare L p.N :=
  (fun i => v i.val, fun i' k => sl.elt fun c => v (5 * 256 + (i'.val * 256 + k.val) * sl.d + c.val))
/-- A corrupt holder's share of the key: in setting A what its helper keeps, and in setting B what it reads from the last messages. -/
def ownKey (r : Run p) (K : KeyEnd p) (i : Fin p.N) : KeyShare L p.N :=
  if p.settingA then
    if h : i.val < p.M then ((holderKey E sl w.ω (keyAlone (K.xs ⟨i.val, h⟩)).2 i r).map (·.1)).getD 0 else 0
  else keyShare sl (Deal.holderShare (lastAll K.last) fun a => Deal.maskTaken (Deal.maskSeeds p.N p.T a.val)
    (fun _ => w.stream r (.inr ()) 0 (.inl a) (.inr i)) i (lastTo K.last i a))

/-- **The forger**: it relays one key generation and then searches for a signature that the stock verifier accepts under the key
that opened, on the empty formatted message `M' = []` (a string that the game allows and ML-DSA.Verify never forms). -/
def relayForger (r : Run p) : Adversary p L := do
  let K ← relayKey E sl w r
  pure (r, [], epsilon fun σ => accepts (LowerBounds.Exact.fixedHash H) 55 (.of (K.pk.1, E K.pk.1) K.pk.2) [] σ = pure True)

/-! ## A signing batch -/

/-- A state that holds one batch process. -/
def signAlone (x : Proc p p.κ) : PId × State p L := (.inl 0, { (State.empty : State p L) with batches := [x] })
/-- The helpers of the signing batch `rid` under the key `pk`. -/
def signCrew (rid : Rid p) (pk : Rho × Vec 6 Fq) : Crew p L p.κ :=
  ⟨rid.run, ridDealing rid, signBase rid pk, fun j => .inl (rid.nonces j).val, signAlone, fun V t => (.inl (rid, V), t),
    fun _ _ => []⟩
/-- **The relay of a signing batch** of task `t` under the key `pk` of run `r`: the honest helpers start and join the list of
nonces, and all follow their plan. It gives the batch's name, the public part of its first group, and the helpers' processes. -/
def relayBatch (r : Run p) (t : TaskNo p) (pk : Rho × Vec 6 Fq) : Prg p L (Rid p × Pub p × (Fin p.M → Proc p p.κ)) := do
  let ns ← each p.M fun j => if j ∈ p.Ch then pure none else move (.start j r t)
  let rid : Rid p := ⟨r, t, fun j => w.nonce (ns j)⟩
  let _ ← each p.M fun j => if j ∈ p.Ch then pure [] else move (.join (rid.nonces j).val rid.nonces)
  let C : Crew p L p.κ := signCrew rid pk
  let y ← C.drive E sl w (signOn (0 : _ →ₗ[Fq] Unit) t (E pk.1) 0 0) Desk.empty
  let pub : Pub p := (y.1.bind fun o => if h : 0 < t.val then
    some fun l => ((o ⟨0, h⟩).void l, Bare.lowD fun c => (o ⟨0, h⟩).d c l) else none).getD fun _ => (true, 0)
  pure (rid, pub, C.proc w y.2)

/-! ## The hand-off and the rounds -/

/-- Each sender hands off group 0, with its streams to corrupt signers named from the corrupt parties' answers. A corrupt sender's
message is the game's own, on its processes `xs` and `ys` and the corrupt parties' coins. -/
def relayHandoff (lab : Label p) (xs : Fin p.M → Proc p 1) (ys : Fin p.M → Proc p p.κ) : Prg p L (Fin p.M → List (Share L p.N)) :=
  each p.M fun b => if b ∈ lab.req.senders then
    if b ∈ p.Ch then pure (runOn w.O (answer H E sl w.ω (.handoff 0 lab.req fun g j => w.O (.stream lab g b j))
      { (State.empty : State p L) with batches := [ys b], keys := [xs b] })).1
    else move (.handoff (lab.rid.nonces b).val lab.req fun g j => w.O (.stream lab g b j))
  else pure []
/-- A corrupt signer's share of the attempt. -/
def ownShare (x : Name p) (j : Fin p.N) : Share L p.N :=
  Deal.handoffHeld x.1.req.senders (fun b => w.O (.stream x.1 x.2.1 b j)) x.2.2
/-- One round: each honest signer is asked, and each corrupt signer sends what the protocol asks. -/
def relayRound {Γ : Type} (S : Finset (Fin p.N)) (own : Fin p.N → Prg p L (Option Γ)) (ask : Fin p.N → Prg p L (Option Γ)) :
    Prg p L (Fin p.N → Option Γ) :=
  each p.N fun j => if j ∈ S then (if j ∈ p.Cs then own j else ask j) else pure none

/-- Each element of a packed mask lies within 299,300 of zero, as it does for a true mask. -/
def Narrow (y : Fin 640 → Fq) : Prop := ∀ g, (y g).valMinAbs.natAbs ≤ 299300
/-- **The relay of the rounds** on the attempt `x`, with the coordinator's share `own` of the hand-off and the corrupt signers' key
shares `ks`: it relays the sum of each round, reads each signer's seed from the sum of the locks, calls `G` there and removes it from
the packed mask. It forms the signature if the packed mask lies in its range, and else outputs the blank one. -/
def relayRounds (pk : Rho × Vec 6 Fq) (x : Name p) (own : Share L p.N) (ks : Fin p.N → KeyShare L p.N) (msg : Bytes) :
    Prg p L Sig := do
  let S := x.1.req.signers
  let A := E pk.1
  let d := ((Name.pub x).map (·.2)).getD 0
  let mu := muOf H (.of (pk.1, A) pk.2) msg
  let r1 ← relayRound S (fun j => pure (some (ownShare w x j).2.2.1)) fun j => move (.round1 x j msg)
  let e := own.2.2.1 + ∑ j ∈ S, (r1 j).getD 0
  let w1 := highOfPacked d e
  let c := cOf H mu w1
  let r2 ← relayRound S (fun j => pure (some ((ownShare w x j).1 + 8 • scale c (Layer.weight S j • (ks j).1),
    (ownShare w x j).2.1 + 16 • A.app (scale c (Layer.weight S j • (ks j).1))))) fun j => move (.round2 x j e)
  let y := (own.1, own.2.1) + ∑ j ∈ S, (r2 j).getD 0
  let psi' := y.2 - 16 • scale c pk.2
  let r3 ← relayRound S (fun j => if Passes d pk.2 c (w1, y.1, psi') then do
      let m ← move (.oracle ((x, msg, e, y.1, psi'), j, w.g j))
      pure (some ((ownShare w x j).2.2.2.1 + m,
        lockOf L S j (ownShare w x j) (ks j) (w.ω.key x.1.rid.run j) (w.g j) c pk.2 (L.pack (e, y.1, psi'))))
    else pure none) fun j => move (.round3 x j y.1 psi')
  let locks := own.2.2.2.2 + ∑ j ∈ S, ((r3 j).getD 0).2
  let G ← askMasks (x, msg, e, y.1, psi') locks
  let mask := own.2.2.2.1 + ∑ j ∈ S, (((r3 j).getD 0).1 - G j)
  pure (if Narrow mask then GyreHelped.Witness.signatureOf A pk.2 (ctOf H mu w1) c (w1, y.1, psi') mask
    else GyreHelped.Witness.LayerGame.blank)

/-- **The relay of one attempt** under the key `K` of run `r`: a batch of task `t`; the honest holders make nonces; the senders hand off
group 0 to the signers `S` at the level; the honest signers take the label; and the rounds run once, on lane `l` and the message. -/
def relayAttempt (r : Run p) (t : TaskNo p) (S : Finset (Fin p.N)) (level : ℕ) (senders : Finset (Fin p.M)) (l : Fin p.κ)
    (msg : Bytes) (K : KeyEnd p) : Prg p L Sig := do
  let B ← relayBatch E sl w r t K.pk
  let hn ← each p.N fun i => if i ∈ p.Cs then pure none else move (.nonce i)
  let lab : Label p := ⟨B.1, ⟨[0], S, fun i => w.nonce (hn i), level, senders⟩, [B.2.1]⟩
  let sent ← relayHandoff H E sl w lab K.xs B.2.2
  let _ ← each p.N fun i => if i ∈ S ∧ i ∉ p.Cs then move (.accept i lab fun g b => w.O (.stream lab g b i)) else pure false
  relayRounds H E w K.pk (lab, 0, l) (Deal.handoffHeld senders (fun b => (sent b).headD 0) l) (ownKey E sl w r K) msg
/-- **The signer**: it relays a key generation in run `r` and one attempt on the message, and outputs the signature that it formed. -/
def relaySigner (r : Run p) (t : TaskNo p) (S : Finset (Fin p.N)) (level : ℕ) (senders : Finset (Fin p.M)) (l : Fin p.κ)
    (msg : Bytes) : Adversary p L := do
  let K ← relayKey E sl w r
  let σ ← relayAttempt H E sl w r t S level senders l msg K
  pure (r, msg, σ)

/-! ## Relay, then forge -/

/-- The kinds of moves of signing. -/
inductive Kind | start | handoff | take | round1 | round2 | round3 | g
  deriving DecidableEq
/-- The kind of a move, if it is one of signing. -/
def kindOf : Move p L → Option Kind
  | .start .. => some .start | .handoff .. => some .handoff | .accept .. => some .take | .round1 .. => some .round1
  | .round2 .. => some .round2 | .round3 .. => some .round3 | .oracle _ => some .g | _ => none
/-- A refusal: a start, a hand-off, a take or a round that is answered with nothing. -/
def refused : ReplyMark p L
  | .start .., y => Option.isNone y | .handoff .., y => List.isEmpty y | .accept .., y => !y
  | .round1 .., y => Option.isNone y | .round2 .., y => Option.isNone y | .round3 .., y => Option.isNone y | _, _ => false
/-- An answer in round 3. -/
def answered3 : ReplyMark p L | .round3 .., y => Option.isSome y | _, _ => false
/-- A refusal, or the value zero of `G`. -/
def unheard : ReplyMark p L | .oracle _, y => decide (y = 0) | mv, y => refused mv y
/-- **Relay, then forge.** It relays a key generation and one attempt on `msg`. If no start, hand-off, take or round was refused, no
call of `G` gave zero, and the stock verifier accepts the signature that it formed, it searches for a signature on `out` under the
key that opened; else it outputs the blank signature, which the verifier rejects. -/
def relayThenForge (r : Run p) (t : TaskNo p) (S : Finset (Fin p.N)) (level : ℕ) (senders : Finset (Fin p.M)) (l : Fin p.κ)
    (msg out : Bytes) : Adversary p L := do
  let K ← relayKey E sl w r
  let y ← watch unheard (relayAttempt H E sl w r t S level senders l msg K)
  let ok (m : Bytes) (σ : Sig) : Prop := accepts (LowerBounds.Exact.fixedHash H) 55 (.of (K.pk.1, E K.pk.1) K.pk.2) m σ = pure True
  pure (r, out, if y.2 = false ∧ ok msg y.1 then epsilon (ok out) else GyreHelped.Witness.LayerGame.blank)
end GyreHelped.Engine.Witness
