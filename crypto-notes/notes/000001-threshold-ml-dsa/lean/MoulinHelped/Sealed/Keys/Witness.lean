import MoulinHelped.Sealed.Keys.Statement
import MoulinHelped.Sealed.Witness
/-! # Witnesses and controls for key runs of helped Moulin under the sealed layer

The caps leave room, a code of public length decodes each sealed message of a key generation and a resharing, and a network that reads the words
of the parties and calls the public oracles alone carries a key generation through the tag test to stored shares, then a batch on these shares, its
deposit and a four-round phase to a valid signature, within the budget and the caps. A second such network makes a key in one committee and moves
it to another from T = 2 f old parties, with the sums of the opened messages. These seal their messages through round 6. Then each new party is copied,
the copies take another reply, and both lines store. The three runs hold whatever the values of nonces, seeds, coins of the KEM, tags, pads of the deposit and of the phase, seal streams and
the layer's hashes other than identifiers are. The controls show that the goal can be won at bad oracles and that a changed ciphertext can stop a
process at round 3.

Limits. The witnesses choose the other oracles and the draws, so they bound no chance from below, beyond 0. All parties are honest. The proofs take
the degenerate runs of `Witness/Correct` and `Witness/Runs`: the matrix, the key, the wide integers, the MAC keys of the batch, the products of the deposit and
the opened response are 0, H is constant, all pair keys and hedges are 0, and all ciphertexts are equal. The first network takes 0 for the public part
of the nonce, names the audited candidates and is given the public values of the ready batch. So the signature is one that needs no signer, the
claim rests on its condition that each signer has passed its verdict, and no run tests how a pair key is formed. Keys are made among three parties
with f = 1 at threshold 2. No packed batch and no six-round phase occurs, and no key run takes
the reply to the echo stored. The streams of the resharing are 0, so its masks and its coin are 0, all new shares are equal, and its tag test reads no
block and no tag. The first network sums over the dealers, which is right for key generation only among 2 f + 1 parties. The code is shown to decode
among at most 128 machines, while the caps are met among 256. `Decodes` leaves out the empty messages of a resharing (the echo of round 3, and rounds 5
and 6 of an old party), and the messages of a batch are in `Sealed/Witness`. No run shows the budget failing in a key run, no old party is copied or corrupt, the replies to copies of new parties differ in one unread field alone, and no
signature or forgery stands beside a forked signer. No batch or signature follows a resharing, and no run shows the tag test refusing a false share. The set-up of the first network meets the premises of the bounds for one step at most.
`Witness/FurtherStatement` has a whole classical bound below 1, forgeries with a chance above 0, one of them by the second network under the premises, and a control on the last round of the tag test. The code is not shown to decode for a resharing between two committees of 100, and its decoder, which reads no
task, cannot serve the numbers of machines that the headers price. The control on ciphertexts is a chain of three facts on single steps, and not a whole run. -/
noncomputable section
namespace MoulinHelped.Sealed.Keys
open Classical Finset Function Common Common.Threshold
open MoulinMajority
open MoulinHelped.Sessions (types holding Mac)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
variable {G : Setup} {α : Type}

/-- The caps leave room for 2^54 steps among 256 machines, and the added term is then small. -/
def Roomy : Prop := ∃ G : Setup, G.n = 256 ∧ Room G (2 ^ 54) ∧ Clean.Sizes G (moves (2 ^ 54)) ∧ 0 < G.maxKeys ∧ 0 < G.maxReshares ∧
  addedTerm (.counted (2 ^ 128)) G (own G (2 ^ 54)) (2 ^ 54) ≤ (1 / 2 ^ 120 : ℝ)

/-! ## A code that decodes -/
/-- The coin among the values that a party takes past the commit point of a key generation is short. -/
def Brief (o : OutputShares) : Prop := cut (16, 32) (o .seedCoin) = o .seedCoin
/-- Each message that the steps can send from values that meet B meets P. -/
def EachOn {O Q β : Type} {R : Q → Type} (B : O → Prop) (P : Message G → Prop) : PartySteps G O Q R β → Prop
  | .send m k => (∀ o, B o → P (m.body o)) ∧ ∀ r l, EachOn B P (k r l)
  | .ask _ k => ∀ y, EachOn B P (k y)
  | _ => True
/-- Each result of the steps meets P. -/
def Yields {O Q β : Type} {R : Q → Type} (P : β → Prop) : PartySteps G O Q R β → Prop
  | .done b => P b
  | .send _ k => ∀ r l, Yields P (k r l)
  | .ask _ k => ∀ y, Yields P (k y)
  | .fail => True
/-- Among at most 128 machines some code decodes, and each message of a key run after its deal is narrow. -/
def Decodes : Prop := ∀ G : Setup, G.Ok → G.n ≤ 128 → (∃ (W : Wire G) (dec : _), W.Undoes dec) ∧
  (∀ ρ i, let t : Task G := .keygen ρ; t.Ok → Each Narrow (t.plan.engine t i) ∧ Yields (fun κ => ∀ j o, Brief (κ.out j o)) (t.plan.engine t i) ∧
    ∀ sid no of, EachOn Brief Narrow (keygenFinish t i sid no of)) ∧
  ∀ S key ρ i no, Each Narrow (resharing (.reshare S key ρ : Task G) i key ρ no)

/-! ## A network -/
variable (W : Wire G)
abbrev Net := Prog (Threshold.Move (layered W)) Threshold.Move.Reply
def tell (i : Party G) (run : ℕ) (x : Command (types G Unit) ⊕ Order G) : Net W (Said G) := .ask (.step i run x) fun y => .ret (y.elim {} (·.1))
/-- The order of Sealed/Layer for process p is the same order for process n + p. -/
def shift (n : ℕ) : Sealed.Order G Unit → Order G
  | .start p t s => .start (n + p) t s | .copy p p' => .copy (n + p) (n + p') | .give p x => .give (n + p) (.layer x)
/-- A move of a network of Sealed/Witness. -/
def embed (n : ℕ) : (x : Threshold.Move (Sealed.layered (formOf W))) → Net W x.Reply
  | .oracle z => .ask (.oracle (.inl z)) .ret
  | .step i run x => .ask (.step i run (x.map id (shift n))) fun y => .ret (y.map fun z => ((z.1.word, z.1.mark), z.2))
  | .corrupt _ => pure none
  | .ideal _ x => x.elim
/-- Rounds 1 and 2 of a key generation among all machines. The network hands each party the ciphertexts of the others. -/
def meet (t : Task G) : Net W (Dig × (Party G → Word G)) := do
  let y ← each G.n fun i => tell W i 0 (.inr (.start 0 t (0, 0)))
  let u (i : Party G) : Dig := match (y i).word with | .nonce u => u | _ => 0
  let c (i j : Party G) : Ct := if j = i then 0 else (((others univ j).zip (y j).cts).lookup i).getD 0
  let list ← each G.n fun i => (.ask (.oracle (.inr (.cts (c i)))) .ret : Net W Dig)
  let th ← (do Sealed.point (formOf W) (.hash (.view (← Sealed.point (formOf W) (.hash (.rid t u))) {} list)) : Sealed.Net (formOf W) Dig).via (embed W 0)
  pure (th, ← each G.n fun i => (·.word) <$> tell W i 0 (.inr (.give 0 (.greet u (c i) list))))
/-- A key generation with N rounds up to the commit point, through the tag test and up to the echo stored. -/
def making (dec : Bytes → Inner G) (N : ℕ) : Net W Unit := do
  let t : Task G := .keygen 0; let D := formOf W
  let x ← meet W t
  (do
    let x ← relays D dec t (fun _ => {}) (N + 1) 1 x >>= relay D dec t true {}
    let _ ← relays D dec t (fun _ => {}) 5 0 x : Sealed.Net D Unit).via (embed W 0)
/-- The tables agree on H, ExpandA, the hash of the tie weights, identifiers, run keys, the streams of pairs, of dithers and of wide integers,
and the halves of pair keys. They may differ at all other points. -/
def Akin (o o' : (z : Oracle G) → Oracle.Ans G z) : Prop := ∀ z, (match z with
  | .inl (.inl _) | .inl (.inr (.hash (.rid ..))) | .inl (.inr (.keyed _ (.run ..))) | .inl (.inr (.streams ..)) | .inl (.inr (.dither ..))
  | .inr (.half ..) | .inr (.wide _) => True
  | _ => False) → o' z = o z
/-- The network ends with a share of one key at each machine. -/
def Stores : Prop := ∃ (G : Setup) (W : Wire G) (dec : _) (o : (z : Oracle G) → Oracle.Ans G z) (N : ℕ) (key : KeyInfo), G.Ok ∧ G.corrupt = ∅ ∧
  G.members 0 = univ ∧ 0 < G.n ∧ W.Undoes dec ∧ ∀ o', Akin o o' → ∃ y ∈ (fixed o' ((model W).play G.corrupt fun _ => making W dec N)).support,
    Budget y.2.log ∧ Capped y.2.log ∧ Stored y.2.log key ∧ ∀ i, ((y.2.state i).2.records.lookup key).isSome
/-- The key generation, then the batch, the deposit and the four-round phase of Sealed/Witness on the stored shares. -/
def whole (dec : Bytes → Inner G) (key : KeyInfo) (K : Size) (N N' : ℕ) (extra : ℕ → Broadcast G) (j : Party G) (p : ReadyBatch)
    (r : Request (types G Unit)) : Net W (Option Sig) := do
  making W dec N; (network (formOf W) dec key K N' extra j p r none none).via (embed W 1)
/-- The network ends with a valid signature on the approved message, in a batch with a helper, and each signer has passed its verdict and sent its
fourth message. The same signature on a message that nobody approved wins the game. -/
def Signs : Prop := ∃ (G : Setup) (W : Wire G) (dec : _) (o : (z : Oracle G) → Oracle.Ans G z) (key : KeyInfo) (K : Size) (N N' : ℕ) (extra : _)
  (j : Party G) (p : ReadyBatch) (r : Request (types G Unit)), let t : Task G := .batch univ key K
  G.Ok ∧ G.corrupt = ∅ ∧ W.Undoes dec ∧ (t.holders \ t.signers).Nonempty ∧ r.signers = t.signers ∧ r.share = holding G Unit (formOf W).level [key] key ∧
  ∀ o', Akin o o' → ∃ y ∈ (fixed o' ((model W).play G.corrupt fun _ => whole W dec key K N N' extra j p r)).support, ∃ σ ∈ y.1,
    Budget y.2.log ∧ Capped y.2.log ∧ Stored y.2.log key ∧ Excused y.2.log key r.msg ∧
    (∀ i ∈ t.signers, ∃ a ∈ (y.2.state i).2.procs 1, ∃ b ∈ a.proc.memory.phases 1, b.log.length = 4) ∧
    fixed o' ((layered W).verify y.2.log.pub r.share.key r.msg σ) = .pure True ∧ ∃ msg, fixed o' (forged (key, msg, σ) y.2) = .pure True

/-! ## A network for runs among some of the machines -/
/-- The machines of s take their orders in rising order. -/
def toEach (s : Finset (Party G)) (x : Party G → Order G) : Net W (Party G → Said G) :=
  each G.n fun i => if i ∈ s then tell W i 0 (.inr (x i)) else pure {}
def hashed (x : Hashed G) : Net W Dig := .ask (.oracle (.inl (.inr (.hash x)))) .ret
/-- Rounds 1 and 2 of process p on the task t. Each party gets the ciphertexts that its partners sent to it. -/
def meetOn (p : ℕ) (t : Task G) : Net W (Dig × (Party G → Said G)) := do
  let s := everyone t
  let y ← toEach W s fun _ => .start p t (0, 0)
  let u (i : Party G) : Dig := match (y i).word with | .nonce u => u | _ => 0
  let c (i j : Party G) : Ct := ((((mates j t).sort (· ≤ ·)).zip (y j).cts).lookup i).getD 0
  let list ← each G.n fun i => (.ask (.oracle (.inr (.cts (only (mates i t) (c i))))) .ret : Net W Dig)
  pure (← hashed W (.view (← hashed W (.rid t (only s u))) {} (only s list)), ← toEach W s fun i => .give p (.greet u (c i) list))
/-- The sum of the tags for party i in the sealed words of the other parties of s. -/
def sumIn (s : Finset (Party G)) (w : Party G → Said G) (i : Party G) : Mark :=
  total ((others s i).map fun j => match (w j).word with | .sealed y => (((others s j).zip y.1).lookup i).getD 0 | _ => 0)
/-- The inner message of party i. A sealed one counts only if its zero bytes come out. -/
def openIn (dec : Bytes → Inner G) (s : Finset (Party G)) (x : Dig × (Party G → Said G)) (i : Party G) : Net W (Inner G) := match (x.2 i).word with
  | .deal b .. => pure (b, fun _ => none, 0)
  | .sealed y => .ask (.oracle (.inl (.inr (.cover .view (sumIn s x.2 i) x.1 i)))) fun v =>
      let m := under v y.2.2; .ret (if m.take 48 = List.replicate 48 0 then dec (m.drop 48) else ({}, fun _ => none, 0))
  | _ => pure ({}, fun _ => none, 0)
/-- The common part: the sum over all parties of the run, and the entries of the senders s. -/
def joint (t : Task G) (s : Finset (Party G)) (spread : Bool) (b : Party G → Message G) : Broadcast G :=
  { sum := ∑ j ∈ everyone t, (b j).sum, list := fun j => if j ∈ s ∧ ¬ spread then (b j).entry j else 0 }
/-- The reply r with the list aux in a field that no step of a key run reads. -/
def marked (aux : List ℕ) (r : Broadcast G) : Broadcast G := { r with aux := aux }
/-- The next hash and the reply for each party, from the words of the senders s. -/
def replyOn (dec : Bytes → Inner G) (t : Task G) (s : Finset (Party G)) (spread : Bool) (x : Dig × (Party G → Said G)) (aux : List ℕ := []) :
    Net W (Dig × (Party G → Given G)) := do
  let m ← each G.n (openIn W dec s x)
  let sum (i : Party G) := if (x.2 i).word matches .sealed _ then some (sumIn s x.2 i) else none
  let list ← each G.n fun i => hashed W (.part (handedTo t spread (m · |>.1) i) (fun j => (m j).2.2 i) (sum i))
  let r := marked aux (joint t s spread (m · |>.1))
  pure (← hashed W (.view x.1 r (only s list)), fun i => .layer (.reply r (handedTo t spread (m · |>.1) i) (fun j => (m j).2.2 i) (sum i) list))
/-- One round of process p among all parties of the task. -/
def roundOn (dec : Bytes → Inner G) (p : ℕ) (t : Task G) (spread : Bool) (x : Dig × (Party G → Said G)) : Net W (Dig × (Party G → Said G)) := do
  let z ← replyOn W dec t (everyone t) spread x
  pure (z.1, ← toEach W (everyone t) fun i => .give p (z.2 i))
def roundsOn (dec : Bytes → Inner G) (p : ℕ) (t : Task G) : ℕ → Dig × (Party G → Said G) → Net W (Dig × (Party G → Said G))
  | 0, x => pure x
  | k + 1, x => roundsOn dec p t k x >>= roundOn W dec p t false
/-- Process p of each new party takes the replies to rounds 6, 7 and 8 of a resharing, from the words x of round 6. The first reply holds the number p. -/
def closing (dec : Bytes → Inner G) (t : Task G) (x : Dig × (Party G → Said G)) (p : ℕ) : Net W (Party G → Said G) := do
  let z ← replyOn W dec t (everyone t) false x [p]
  let z ← replyOn W dec t t.receivers false (z.1, ← toEach W t.receivers fun i => .give p (z.2 i))
  let z ← replyOn W dec t t.receivers false (z.1, ← toEach W t.receivers fun i => .give p (z.2 i))
  toEach W t.receivers fun i => .give p (z.2 i)
/-- Committee 0 makes a key, with N rounds up to the commit point, and its parties S move it to committee 1. Each new party is copied after its message of
round 6. The processes and their copies then take replies that differ, and each line goes on to its write. The result holds the words of round 6 and the two
answers to the last replies. -/
def moving (dec : Bytes → Inner G) (N : ℕ) (S : Finset (Party G)) : Net W ((Party G → Said G) × (Party G → Said G) × (Party G → Said G)) := do
  let made ← meetOn W 0 (.keygen 0) >>= roundsOn W dec 0 (.keygen 0) (N + 1) >>= roundOn W dec 0 (.keygen 0) true >>= roundsOn W dec 0 (.keygen 0) 5
  let some key := (List.finRange G.n).findSome? fun i => (made.2 i).stored | pure (fun _ => {}, fun _ => {}, fun _ => {})
  let t : Task G := .reshare S key 1
  let x ← meetOn W 1 t >>= roundsOn W dec 1 t 4
  let _ ← toEach W t.receivers fun _ => .copy 1 2
  pure (x.2, ← closing W dec t x 1, ← closing W dec t x 2)
/-- The key moves from T old parties, where T ≤ 2 f. Each of them has sealed its message of round 6. Each new party has stored under the old key. All have stored twice and are no longer
good, while the budget holds. Old and new shares lie on polynomials of the degrees of their committees with one value at 0. -/
def Hands : Prop := ∃ (G : Setup) (W : Wire G) (dec : _) (o : (z : Oracle G) → Oracle.Ans G z) (N : ℕ) (S : Finset (Party G)) (key key' : KeyInfo) (rid : Dig)
  (c c' : ℕ → Vals), G.Ok ∧ G.corrupt = ∅ ∧ W.Undoes dec ∧ (S ⊆ G.members 0 ∧ #S = G.threshold 0 ∧ #S ≤ 2 * G.f 0) ∧ (G.members 1).Nonempty ∧ key.committee = 0 ∧ key'.committee = 1 ∧
  (key'.keyNo, key'.rho, key'.t) = (key.keyNo, key.rho, key.t) ∧ c 0 = c' 0 ∧ ∀ o', Akin o o' →
  ∃ y ∈ (fixed o' ((model W).play G.corrupt fun _ => moving W dec N S)).support, Budget y.2.log ∧ Capped y.2.log ∧ Stored y.2.log key ∧ Stored y.2.log key' ∧
    (∀ i ∈ S, (y.1.1 i).word matches .sealed _ ∧ (y.1.1 i).mark = some (.reshare S key 1, rid, 4)) ∧
    (∀ i ∈ G.members 0, ((y.2.state i).2.records.lookup key).isSome ∧ ∀ z ∈ (y.2.state i).2.records, z.2.1 = curve (G.f 0) c (G.point i)) ∧
    (∀ i ∈ G.members 1, (y.1.2.1 i).stored = some key' ∧ (y.2.state i).2.records ≠ [] ∧
      ∀ z ∈ (y.2.state i).2.records, (z.1, z.2.1) = (key', curve (G.f 1) c' (G.point i))) ∧
    ∀ i ∈ G.members 1, (y.1.2.2 i).stored = some key' ∧ ¬ Good y.2.log i rid

/-! ## A control -/
/-- The answer of machine i at a fixed table, from the state z of the KEM. -/
def answered (o : (z : Oracle G) → Oracle.Ans G z) (i : Party G) (spare : Party G → Dig) (hedge : Dig) (p : Acts G α) (z : Vault G) : PMF (α × Vault G) :=
  fixed o ((p.via (Wish.real i spare hedge)).serve ((layered W).link (fun _ => False) i) z)
/-- Let two honest parties hold names of their key for one task that differ in the ciphertext from j to i alone. At some table, the sum of the tags that
j sends is then not the sum that party i expects, while with equal names it is. A process that gets a sum other than the expected one drops its run. A process
that takes the reply to round 1 has found the hash of the handed ciphertexts in the list, hashes the list into its view, and names each new key by the
ciphertext sent and the ciphertext handed over. -/
def Changed : Prop := (∃ (G : Setup) (W : Wire G) (o : (z : Oracle G) → Oracle.Ans G z) (z : Vault G) (i j : Party G) (h h' : Handle G) (v : Dig), i ≠ j ∧ h.1 = h'.1 ∧
    h.from j i ≠ h'.from j i ∧ (∀ x ∈ [h, h'], (some i, j, x.from i j) ∈ z.knows ∧ (some j, i, x.from j i) ∈ z.knows) ∧ h.from i j = h'.from i j ∧ ∀ x ∈ [h, h'],
      ∀ y ∈ (answered W o j 0 0 (wish (.old (fun _ => some h) (.close .view v {i, j} false []))) z).support,
      ∀ y' ∈ (answered W o i 0 0 (wish (.old (fun _ => some x) (.due v {i, j} (total y.1.1)))) y.2).support, y'.1 = decide (x = h)) ∧
  (∀ (G : Setup) (W : Wire G) (g : (x : Wish G) → x.Ans) (a : Seat G) i r handed tags sum list, a.proc.depth ≠ 1 →
    (∀ y ∈ sum, g (.old a.ring (.due a.proc.th (tagging a.proc.t a.proc.depth) y)) = false) →
    fixed g (a.reply i W r handed tags sum list) = .pure (some (.nothing, { a with proc.live := false }, none))) ∧
  ∀ (G : Setup) (g : (x : Wish G) → x.Ans) (a : Seat G) i nonces cts list, ∀ y ∈ (fixed g (a.greet i nonces cts list)).support, ∀ z ∈ y, z.2.1.proc.live →
    list i = g (.cts (only (mates i a.proc.t) cts)) ∧ z.2.1.proc.th = g (.old a.ring (.hash (.view z.2.1.proc.rid {} (only (everyone a.proc.t) list)))) ∧
    ∀ j ∈ mates i a.proc.t, ∃ h ∈ z.2.1.ring j, h.1 = a.proc.t ∧ h.from i j = a.sent j ∧ h.from j i = cts j
end MoulinHelped.Sealed.Keys
