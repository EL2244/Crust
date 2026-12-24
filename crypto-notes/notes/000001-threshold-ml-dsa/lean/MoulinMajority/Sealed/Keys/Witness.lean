import MoulinMajority.Sealed.Keys.Statement
import MoulinMajority.Sealed.Witness
/-! # Witnesses and controls for key runs under the sealed layer

The caps leave room, a code of public length decodes each sealed message of a key generation, a resharing and a plain batch, and a
network that reads the words of the parties and calls the public oracles alone carries a key generation to stored shares, then a batch on
these shares and an online phase to a valid signature, within the budget and the caps. A second such network makes a key in one committee
and moves it to another, with the sums of the opened messages, while each new party is copied before it stores. The three runs hold
whatever the values of nonces, seeds, coins, tags, seal streams and the layer's hashes other than identifiers are. The controls show that the goal can
be won at bad oracles and that a changed ciphertext can stop a process at round 3.

Limits. The witnesses choose the other oracles and the draws, so they bound no chance from below, beyond 0. All parties are honest. The
proofs take the degenerate runs of `Witness/Correct` and `Witness/Runs`: the matrix, the key, the wide integers and the opened response
are 0, all pair keys and hedges are 0, and all ciphertexts are equal. So the signature is one that needs no signer, the claim rests on its
condition that each party has sent its last message, and no run tests how a pair key is formed. No key run takes the reply to the echo
stored. The streams of the resharing are 0, so its coin and the new shares are 0, and its test in round 6 reads no place of the key. The first
network sums over the dealers, which is right for key generation only among 2 f + 1 parties. The code is shown to decode among at most 128
machines, while the caps are met among 256. `Decodes` leaves out the empty echo of round 3 of a resharing and does not say that a resharing
gives short coins. No run shows the budget failing in a key run, and no signature or forgery stands beside a forked signer. The control on
ciphertexts is a chain of three facts on single steps, and not a whole run. -/
noncomputable section
namespace MoulinMajority.Sealed.Keys
open Classical Finset Function Common Common.Threshold
open MoulinMajority.Sessions (types holding Mac)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
variable {G : Setup} {α : Type}

/-- The caps leave room for 2^54 steps among 256 machines, and the added term is then small. -/
def Roomy : Prop := ∃ G : Setup, G.n = 256 ∧ Room G (2 ^ 54) ∧ Clean.Sizes G (moves (2 ^ 54)) ∧ 0 < G.maxKeys ∧ 0 < G.maxReshares ∧
  addedTerm (.counted (2 ^ 128)) G (own G (2 ^ 54)) (2 ^ 54) ≤ (1 / 2 ^ 120 : ℝ)

/-! ## A code that decodes -/
/-- As Narrow, with room for sums modulo q. -/
def Slim (b : Message G) : Prop := cut (2 ^ 21, 2 ^ 11) b.sum = b.sum ∧ cut (2 ^ 18, 2 ^ 18) b.toCoordinator = b.toCoordinator ∧
  (∀ j, cut (2 ^ 12, 2 ^ 12) (b.entry j) = b.entry j) ∧ b.deal = 0 ∧ b.covered = 0
def Undoes (W : Wire G) (dec : Bytes → Inner G) : Prop := ∀ t i past (x : Inner G), Slim x.1 → x.1.seeds = (fun _ => none) →
  dec (List.ofFn (W.code t i past x)) = x
/-- The coins among the values that a party takes past the commit point are short. -/
def Brief (o : OutputShares) : Prop := cut (16, 32) (o .seedCoin) = o .seedCoin ∧ cut (16, 32) (o .checkCoin) = o .checkCoin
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
/-- Among at most 128 machines some code decodes, and each message of a key run after its deal is slim. -/
def Decodes : Prop := ∀ G : Setup, G.Ok → G.n ≤ 128 → (∃ (W : Wire G) (dec : _), Undoes W dec) ∧ (∀ b : Message G, Narrow b → Slim b) ∧
  (∀ ρ i, let t : Task G := .keygen ρ; t.Ok → Each Slim (t.plan.engine t i) ∧ Yields (fun κ => ∀ j o, Brief (κ.out j o)) (t.plan.engine t i) ∧
    ∀ sid no of, EachOn Brief Slim (keygenFinish t i sid no of)) ∧
  ∀ S key ρ i no, EachOn Brief Slim (resharing (.reshare S key ρ : Task G) i key ρ no)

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
/-- A key generation with N rounds up to the commit point, up to the echo stored. -/
def making (dec : Bytes → Inner G) (N : ℕ) : Net W Unit := do
  let t : Task G := .keygen 0; let D := formOf W
  let x ← meet W t
  (do
    let x ← relays D dec t (fun _ => {}) (N + 1) 1 x >>= relay D dec t true {}
    let _ ← relay D dec t false {} x : Sealed.Net D Unit).via (embed W 0)
/-- The tables agree on H, ExpandA, the hash of the tie weights, identifiers, run keys, the streams of pairs, of dithers and of wide integers,
and the halves of pair keys. They may differ at all other points. -/
def Akin (o o' : (z : Oracle G) → Oracle.Ans G z) : Prop := ∀ z, (match z with
  | .inl (.inl _) | .inl (.inr (.hash (.rid ..))) | .inl (.inr (.keyed _ (.run ..))) | .inl (.inr (.streams ..)) | .inl (.inr (.dither ..))
  | .inr (.half ..) | .inr (.wide _) => True
  | _ => False) → o' z = o z
/-- The network ends with a share of one key at each machine. -/
def Stores : Prop := ∃ (G : Setup) (W : Wire G) (dec : _) (o : (z : Oracle G) → Oracle.Ans G z) (N : ℕ) (key : KeyInfo), G.Ok ∧ G.corrupt = ∅ ∧
  G.members 0 = univ ∧ 0 < G.n ∧ Undoes W dec ∧ ∀ o', Akin o o' → ∃ y ∈ (fixed o' ((model W).play G.corrupt fun _ => making W dec N)).support,
    Budget y.2.log ∧ Capped y.2.log ∧ Stored y.2.log key ∧ ∀ i, ((y.2.state i).2.records.lookup key).isSome
/-- The key generation, then the batch and the online phase of Sealed/Witness on the stored shares. -/
def whole (dec : Bytes → Inner G) (key : KeyInfo) (N N' : ℕ) (extra : ℕ → Broadcast G) (r : Request (types G Unit)) : Net W (Option Sig) := do
  making W dec N; (network (formOf W) dec key 4 N' extra r none).via (embed W 1)
/-- The network ends with a valid signature on the approved message. The same signature on a message that nobody approved wins the game. -/
def Signs : Prop := ∃ (G : Setup) (W : Wire G) (dec : _) (o : (z : Oracle G) → Oracle.Ans G z) (key : KeyInfo) (N N' : ℕ) (extra : _)
  (r : Request (types G Unit)), G.Ok ∧ G.corrupt = ∅ ∧ 0 < G.n ∧ Undoes W dec ∧ r.share = holding G Unit (formOf W).level [key] key ∧
  ∀ o', Akin o o' → ∃ y ∈ (fixed o' ((model W).play G.corrupt fun _ => whole W dec key N N' extra r)).support, ∃ σ ∈ y.1,
    Budget y.2.log ∧ Capped y.2.log ∧ Stored y.2.log key ∧ Excused y.2.log key r.msg ∧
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
/-- The common part: the sum over the parties of the task, and the entries of the senders s. -/
def joint (t : Task G) (s : Finset (Party G)) (spread : Bool) (b : Party G → Message G) : Broadcast G :=
  { sum := ∑ j ∈ t.parties, (b j).sum, list := fun j => if j ∈ s ∧ ¬ spread then (b j).entry j else 0 }
/-- The next hash and the reply for each party, from the words of the senders s. -/
def replyOn (dec : Bytes → Inner G) (t : Task G) (s : Finset (Party G)) (spread : Bool) (x : Dig × (Party G → Said G)) : Net W (Dig × (Party G → Given G)) := do
  let m ← each G.n (openIn W dec s x)
  let sum (i : Party G) := if (x.2 i).word matches .sealed _ then some (sumIn s x.2 i) else none
  let list ← each G.n fun i => hashed W (.part (handedTo t spread (m · |>.1) i) (fun j => (m j).2.2 i) (sum i))
  let r := joint t s spread (m · |>.1)
  pure (← hashed W (.view x.1 r (only s list)), fun i => .layer (.reply r (handedTo t spread (m · |>.1) i) (fun j => (m j).2.2 i) (sum i) list))
/-- One round of process p among all parties of the task. -/
def roundOn (dec : Bytes → Inner G) (p : ℕ) (t : Task G) (spread : Bool) (x : Dig × (Party G → Said G)) : Net W (Dig × (Party G → Said G)) := do
  let z ← replyOn W dec t (everyone t) spread x
  pure (z.1, ← toEach W (everyone t) fun i => .give p (z.2 i))
def roundsOn (dec : Bytes → Inner G) (p : ℕ) (t : Task G) : ℕ → Dig × (Party G → Said G) → Net W (Dig × (Party G → Said G))
  | 0, x => pure x
  | k + 1, x => roundsOn dec p t k x >>= roundOn W dec p t false
/-- Committee 0 makes a key, with N rounds up to the commit point, and moves it to committee 1. Each new party is copied before the reply to
round 6, and both processes take this reply. The result holds the words of round 6 and the two answers to this reply. -/
def moving (dec : Bytes → Inner G) (N : ℕ) : Net W ((Party G → Said G) × (Party G → Said G) × (Party G → Said G)) := do
  let made ← meetOn W 0 (.keygen 0) >>= roundsOn W dec 0 (.keygen 0) (N + 1) >>= roundOn W dec 0 (.keygen 0) true >>= roundOn W dec 0 (.keygen 0) false
  let some key := (List.finRange G.n).findSome? fun i => (made.2 i).stored | pure (fun _ => {}, fun _ => {}, fun _ => {})
  let t : Task G := .reshare (G.members 0) key 1
  let x ← meetOn W 1 t >>= roundsOn W dec 1 t 4
  let z ← replyOn W dec t (everyone t) false x
  let _ ← toEach W t.receivers fun _ => .copy 1 2
  pure (x.2, ← toEach W t.receivers fun i => .give 1 (z.2 i), ← toEach W t.receivers fun i => .give 2 (z.2 i))
/-- Each old party has sealed its message of round 6. Each new party has stored twice, under the old key, and is no longer good, while the
budget holds. Old and new shares lie on polynomials of the degrees of their committees with one value at 0. -/
def Hands : Prop := ∃ (G : Setup) (W : Wire G) (dec : _) (o : (z : Oracle G) → Oracle.Ans G z) (N : ℕ) (key key' : KeyInfo) (rid : Dig) (c c' : ℕ → Vals),
  G.Ok ∧ G.corrupt = ∅ ∧ Undoes W dec ∧ (G.members 0).Nonempty ∧ (G.members 1).Nonempty ∧ key.committee = 0 ∧ key'.committee = 1 ∧
  (key'.keyNo, key'.rho, key'.t) = (key.keyNo, key.rho, key.t) ∧ c 0 = c' 0 ∧ ∀ o', Akin o o' →
  ∃ y ∈ (fixed o' ((model W).play G.corrupt fun _ => moving W dec N)).support, Budget y.2.log ∧ Capped y.2.log ∧ Stored y.2.log key ∧ Stored y.2.log key' ∧
    (∀ i ∈ G.members 0, (y.1.1 i).word matches .sealed _ ∧ (y.1.1 i).mark = some (.reshare (G.members 0) key 1, rid, 4) ∧
      ∃ κ, (y.2.state i).2.records.lookup key = some (curve (G.f 0) c (G.point i), κ)) ∧
    ∀ i ∈ G.members 1, (y.1.2.1 i).stored = some key' ∧ (y.1.2.2 i).stored = some key' ∧ ¬ Good y.2.log i rid ∧
      (y.2.state i).2.records ≠ [] ∧ ∀ z ∈ (y.2.state i).2.records, (z.1, z.2.1) = (key', curve (G.f 1) c' (G.point i))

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
end MoulinMajority.Sealed.Keys
