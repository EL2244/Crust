import MoulinHelped.Sealed.Statement
import MoulinHelped.Model.Correct
/-! # Witnesses and controls for the sealed layer of helped Moulin

The premises can be met where all signers but one are corrupt, a code of public length decodes each message of a sealed round of a
plain batch and of its deposit, and a network that reads the words of the parties and calls the public oracles carries a batch, the
deposit and a four-round phase to a valid signature within the budget, also beside a copy of the helper and two copies of one signer. The controls show that the goal of the adversary can be
reached within the budget, that the budget can fail, that a false sum stops a process, that a sealed message shows nothing of its bytes
until the stream under the sum of the tags is read, and that a false sum at the place of a verdict gives zeros.

Limits. The witnesses choose the oracles and the draws, so they bound no chance from below, beyond 0. With a protected key the caps
leave room for one step alone, and large caps are met with no key. In the run three honest parties hold a key at 2 of 3, and the batch is
plain. It is the degenerate run of `Witness/Correct`: the matrix, the challenge, the MAC keys, the products of the deposit and the
opened response are 0, and the hash H is constant. The network takes 0 for the public part of the nonce, names the audited candidates
and is given the public values of the ready batch. So the signature is one that needs no signer, and the claim rests on its condition
that each signer has passed its verdict. All pair keys and hedges are 0. Tags, hashes, pads and streams under seals take
any values, and the proof needs the pads of the deposit and of rounds 1, 3 and 4 to cancel. It needs nothing of the sum of round 2. No packed batch, six-round phase or handed tag occurs in it, the one
disclosure is not opened, no party is corrupt, and the caps of `Fits` are not shown for it. No copy of a signer opens a phase
for another message, or goes on after its one step, and since H is constant the second message of a copy answers the same challenge. The forgery tests the goal and not the layer, and no control shows a loss from a fork
of all signers. -/
noncomputable section
namespace MoulinHelped.Sealed
open Classical Finset Function Common Common.Threshold
open MoulinMajority
open MoulinHelped.Sessions (types holding Mac Room asked)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
variable {G : Setup} {V : Type}

/-- The premises hold with room for one step, and the set-up can end with a protected key. All signers but one may be corrupt, its
committee has as many corrupt parties as it bears, and each honest party admits a batch under the key. -/
def Met : Prop := ∃ (G : Setup) (D : Form G Unit) (n₀ M₀ S₀ : ℕ) (o : (z : Oracle G) → Oracle.Ans G z), Fits D n₀ M₀ S₀ (2 ^ 128) 1 ∧
  ∃ y ∈ (fixed o (layered D).setup).support, ∃ key ∈ y.1.1,
    (model D).Protects ⟨y.1, G.corrupt.toList.map .corrupt⟩ true (holding G Unit D.level y.1.1 key) ∧ 0 < G.f key.committee ∧
    G.f key.committee + 1 = G.threshold key.committee ∧
    #(G.members key.committee ∩ G.corrupt) = G.f key.committee ∧
    ∃ K, ∀ j ∈ G.members key.committee \ G.corrupt, Admits j (y.2.1 j).1.1 (.batch (G.members key.committee) key K)
/-- The sizes leave room for 2^56 steps among 128 parties, with a cap of 2^63 runs. The added term is then small, and the runs cost more. -/
def Roomy : Prop := ∃ (G : Setup) (D : Form G Unit), G.n = 128 ∧ G.maxRuns = 2 ^ 63 ∧ Fits D 0 0 0 (2 ^ 128) (2 ^ 56) ∧
  addedTerm (.counted (2 ^ 128)) G (own G (2 ^ 56)) 0 (2 ^ 56) ≤ (1 / 2 ^ 125 : ℝ) ∧ loss G 0 ≤ 1 / 2 ^ 105
/-- Among 128 machines or more, each step costs at least 2^-162 in the loss, whatever the advantages are. This bounds a term of the
bound from below and is no attack. -/
def RunsCost : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) n₀ M₀ S₀ n M (adv : ℕ → ℝ), Fits D n₀ M₀ S₀ n M → 128 ≤ G.n → (∀ κ, 0 ≤ adv κ) →
  M / 2 ^ 162 ≤ loss G adv
/-- At the same sizes, with 2^128 calls in superposition in 2^32 layers and 2^64 classical calls, the two terms are small. -/
def RoomyQuantum : Prop := ∃ (G : Setup) (D : Form G Unit), G.n = 128 ∧ Fits D 0 0 0 (2 ^ 128 + 2 ^ 32 + 2 ^ 64) (2 ^ 56) ∧
  let v := Gains.quantum (2 ^ 128) (2 ^ 32) (2 ^ 64)
  rootTerm v G (own G (2 ^ 56)) (2 ^ 56) ≤ (1 / 2 ^ 98 : ℝ) ∧ addedTerm v G (own G (2 ^ 56)) 0 (2 ^ 56) ≤ (1 / 2 ^ 125 : ℝ)

/-! ## A code that decodes -/
/-- The message has values at the places that a sealed round of a plain batch fills, and at no others. -/
def Narrow (b : Message G) : Prop := cut (2 ^ 21, 2 ^ 16) b.sum = b.sum ∧ cut (2 ^ 18, 2 ^ 18) b.toCoordinator = b.toCoordinator ∧
  (∀ j, cut (2 ^ 12, 2 ^ 12) (b.entry j) = b.entry j) ∧ b.deal = 0 ∧ b.covered = 0
/-- Each message that the steps can send meets P. -/
def Each {O Q β : Type} {R : Q → Type} (P : Message G → Prop) : PartySteps G O Q R β → Prop
  | .send m k => (∀ o, P (m.body o)) ∧ ∀ r l, Each P (k r l)
  | .ask _ k => ∀ y, Each P (k y)
  | _ => True
/-- dec undoes the code on narrow messages. -/
def Wire.Undoes (W : Wire G) (dec : Bytes → Inner G) : Prop := ∀ t i past (x : Inner G), Narrow x.1 → x.1.seeds = (fun _ => none) →
  dec (List.ofFn (W.code t i past x)) = x
/-- Among at most 128 machines some code decodes, and each message of a plain batch after its deal is narrow, up to the deposit. -/
def Decodes : Prop := ∀ G : Setup, G.Ok → G.n ≤ 128 → (∃ (W : Wire G) (dec : _), W.Undoes dec) ∧
  ∀ S key (K : Size) i, let t : Task G := .batch S key K; t.Ok → K.slots = 0 → Each Narrow (t.plan.engine t i) ∧
    (∀ word told, Each Narrow (openMaskedKey t i key word told)) ∧ ∀ p o, Narrow ({ sum := depositShare t i p o } : Message G)

/-! ## A network -/
variable (D : Form G V)
abbrev Net := Prog (Threshold.Move (layered D)) Threshold.Move.Reply
def tell (i : Party G) (run : ℕ) (x : Command (types G V) ⊕ Order G V) : Net D (Word G) := .ask (.step i run x) fun y => .ret (y.elim .nothing (·.1.1))
def point (x : Point G) : Net D x.Ans := .ask (.oracle (.inr x)) .ret
/-- Process p of each machine takes its input. -/
def toAll (p : ℕ) (x : Party G → Input G V) : Net D (Party G → Word G) := each G.n fun i => tell D i 0 (.inr (.give p (x i)))
/-- The sum of the tags for party i in the sealed words w of all others. -/
def sumFor (w : Party G → Word G) (i : Party G) : Mark :=
  total ((others univ i).map fun j => match w j with | .sealed y => (((others univ j).zip y.1).lookup i).getD 0 | _ => 0)
/-- The inner message of party i. A sealed one counts only if its zero bytes come out. -/
def opened (dec : Bytes → Inner G) (th : Dig) (w : Party G → Word G) (i : Party G) : Net D (Inner G) := match w i with
  | .deal b .. => pure (b, fun _ => none, 0)
  | .sealed y => (fun s => let m := under s y.2.2; if m.take 48 = List.replicate 48 0 then dec (m.drop 48) else ({}, fun _ => none, 0)) <$>
      point D (.cover .view (sumFor w i) th i)
  | _ => pure ({}, fun _ => none, 0)
/-- The common part for the messages b, with the further fields of r. -/
def common (t : Task G) (spread : Bool) (b : Party G → Message G) (r : Broadcast G) : Broadcast G :=
  { r with sum := ∑ j ∈ t.dealers.toFinset, (b j).sum, list := fun j => if j ∈ t.parties ∧ ¬ spread then (b j).entry j else 0 }
/-- The private part for party j. -/
def handedTo (t : Task G) (spread : Bool) (b : Party G → Message G) (j : Party G) (k : Bool) (i : Party G) : Vals :=
  if spread then codeword t.f (b i).toCoordinator (G.point j) else (b i).deal k j
/-- One round of the batch: open the words, form the replies with their sums and the list of hashes, and follow the transcript hash. -/
def relay (dec : Bytes → Inner G) (t : Task G) (spread : Bool) (r : Broadcast G) (x : Dig × (Party G → Word G)) : Net D (Dig × (Party G → Word G)) := do
  let m ← each G.n (opened D dec x.1 x.2)
  let sum (i : Party G) := if x.2 i matches .sealed _ then some (sumFor x.2 i) else none
  let list ← each G.n fun i => point D (.hash (.part (handedTo t spread (m · |>.1) i) (fun j => (m j).2.2 i) (sum i)))
  let r := common t spread (m · |>.1) r
  pure (← point D (.hash (.view x.1 r list)), ← toAll D 0 fun i => .reply r (handedTo t spread (m · |>.1) i) (fun j => (m j).2.2 i) (sum i) list)
/-- k rounds from reply n + 1 on. -/
def relays (dec : Bytes → Inner G) (t : Task G) (r : ℕ → Broadcast G) : ℕ → ℕ → Dig × (Party G → Word G) → Net D (Dig × (Party G → Word G))
  | 0, _, x => pure x
  | k + 1, n, x => relay D dec t false (r n) x >>= relays dec t r k (n + 1)
def Word.sum : Word G → Vals | .summed y => y | _ => 0
/-- Oracle code, run by the network. -/
def aloud {α : Type} (p : X α) : Net D α := p.via fun z => .ask (.oracle (.inl z)) .ret
/-- The sum of the words of the signers in the round f, with the share that the network forms from the terms of the helpers. -/
def gathered (t : Task G) (term : Vals) (f : Outgoing G OutputShares) (w : Party G → Word G) : Vals :=
  ∑ i ∈ t.signers, (w i).sum + (f.body (Pi.single .part term)).sum
/-- One round of four. The network follows the steps q of a signer on public values. -/
def onward (t : Task G) (term : Vals) : PostCommit G Unit × (Party G → Word G) → Net D (Vals × PostCommit G Unit × (Party G → Word G))
  | (.send f k, w) => do
    let y := gathered t term f w
    pure (y, ← aloud D (asked (k { sum := y } 0)), ← toAll D 0 fun _ => .sum 0 y)
  | _ => pure (0, .fail, fun _ => .nothing)
/-- The signature of the first attempt, from the sum y of round 1 and the words of round 4, where the public part of the nonce is 0. -/
def finish (t : Task G) (key : KeyInfo) (msg : Bytes) (term y : Vals) : PostCommit G Unit × (Party G → Word G) → X (Option Sig)
  | (.send f _, w) => do
    let A ← call (Ora.a key.rho); let mu ← digest hash (key.pk A) msg
    let wt := enc' 14 fun k : Fin (6 * 256) => (y k).2
    pure ((← pickOffset t.row hash A mu wt).map fun p =>
      Correct.assemble (key.pk A) wt p ((fun k : Fin (5 * 256) => ((gathered t term f w k).1.val : Fq)) + Correct.offset p.k))
  | _ => pure none
/-- Rounds 1 and 2. All machines start process 0 with the same period and source bytes. -/
def greet (t : Task G) : Net D (Dig × (Party G → Dig) × Dig) := do
  let u ← each G.n fun i => (fun | .nonce u => u | _ => 0) <$> tell D i 0 (.inr (.start 0 t (0, 0)))
  let h ← point D (.hash (.part 0 0 none))
  pure (← point D (.hash (.view (← point D (.hash (.rid t u))) {} fun _ => h)), u, h)
/-- The party, if there is one, is copied after round 1. The copy takes the reply to round 1, and then End. -/
def split (u : Party G → Dig) (h : Dig) : Option (Party G) → Net D Unit
  | none => pure ()
  | some i => do
    let _ ← tell D i 0 (.inr (.copy 0 1)); let _ ← tell D i 0 (.inr (.give 1 (.first u fun _ => h))); let _ ← tell D i 0 (.inr (.give 1 .stop))
/-- The signer, if there is one, is copied to the process p. The copy takes the sum of the last round with 1 added to each value modulo q. -/
def probe (t : Task G) (term : Vals) (p : ℕ) : Option (Party G) → PostCommit G Unit × (Party G → Word G) → Net D Unit
  | some i, (.send f _, w) => do
    let _ ← tell D i 0 (.inr (.copy 0 p)); let _ ← tell D i 0 (.inr (.give p (.sum 0 (gathered t term f w + ofQ 1))))
  | _, _ => pure ()
/-- A batch of all machines with N rounds up to the commit point, its load and deposit, the approvals of the request r, and a
four-round phase on the first attempt. The network follows signer j on the public values p of the ready batch. -/
def network (dec : Bytes → Inner G) (key : KeyInfo) (K : Size) (N : ℕ) (extra : ℕ → Broadcast G) (j : Party G) (p : ReadyBatch)
    (r : Request (types G V)) (early late : Option (Party G)) : Net D (Option Sig) := do
  let t : Task G := .batch univ key K
  let (th, u, h) ← greet D t
  split D u h early
  let x ← relays D dec t extra (N - 1) 1 (th, ← toAll D 0 fun _ => .first u fun _ => h)
  let x ← relay D dec t true {} x >>= relay D dec t false {}
  let m ← each G.n (opened D dec x.1 x.2)
  let term := ∑ i ∈ t.holders \ t.signers, (m i).1.sum
  let _ ← each G.n fun i => tell D i 1 (.inl (.sign r))
  let x := (← aloud D (asked (fastSigning t j p [0] r.msg)), ← toAll D 0 fun _ => .fast 0 r)
  probe D t term 3 late x
  let (y, x) ← onward D t term x
  let (_, x) ← onward D t term x
  probe D t term 2 late x
  let (_, x) ← onward D t term x
  aloud D (finish t key r.msg term y x)
/-- Process 0 of machine i has passed its verdict and sent its fourth message. -/
def Released (c : Config (layered D)) (i : Party G) : Prop := ∃ a ∈ (c.state i).2.procs 0, ∃ b ∈ a.memory.phases 1, b.log.length = 4
/-- Process 2 of machine i has ended its phase after three messages. -/
def Refused (c : Config (layered D)) (i : Party G) : Prop := ∃ a ∈ (c.state i).2.procs 2, ∃ b ∈ a.memory.phases 1, b.log.length = 3 ∧ b.wait = none
/-- Process 3 of machine i has sent two messages of its phase, and waits. -/
def Repeated (c : Config (layered D)) (i : Party G) : Prop := ∃ a ∈ (c.state i).2.procs 3, ∃ b ∈ a.memory.phases 1, b.log.length = 2 ∧ b.wait.isSome
/-- The tables agree on H, ExpandA, the hash of the tie weights, the streams of pairs and the streams of dithers. They may differ on all
nonces, seeds, keys, tags, hashes, pads and streams under seals. -/
def Alike (o o' : (z : Oracle G) → Oracle.Ans G z) : Prop := (∀ z, o' (.inl z) = o (.inl z)) ∧
  (∀ k a b, o' (.inr (.streams k a b)) = o (.inr (.streams k a b))) ∧ ∀ x y z i c, o' (.inr (.dither x y z i c)) = o (.inr (.dither x y z i c))
/-- The run ends with a signature on the approved message that Verify accepts under a kept and protected key, within the budget. Each party
holds the ready batch, and each signer has passed its verdict and sent its last message. -/
def Signed (o : (z : Oracle G) → Oracle.Ans G z) (key : KeyInfo) (K : Size) (r : Request (types G V)) (y : Option Sig × Config (layered D)) : Prop :=
  let t : Task G := .batch univ key K
  ∃ σ ∈ y.1, Budget y.2.log ∧ key ∈ y.2.log.pub.1 ∧ (∀ i, ∃ a ∈ (y.2.state i).2.procs 0, ready a.memory) ∧ (∀ i ∈ t.signers, Released D y.2 i) ∧
    r.signers = t.signers ∧ r.share = holding G V D.level y.2.log.pub.1 key ∧ fixed o ((model D).valid y.2.log 4 ⟨r.share, r.msg, σ⟩) = .pure True
/-- The network can end so in a batch with a helper, whatever the values of tags, hashes, pads and streams under seals are. -/
def Signs : Prop := ∃ (G : Setup) (D : Form G Unit) (dec : _) (o : _) (key : KeyInfo) (K : Size) (N : ℕ) (extra : _)
  (j : Party G) (p : ReadyBatch) (r : Request (types G Unit)), let t : Task G := .batch univ key K
  G.Ok ∧ G.corrupt = ∅ ∧ Law.Calls Sessions.startsBatch D.driver 0 ∧ D.wire.Undoes dec ∧ (t.holders \ t.signers).Nonempty ∧ ∀ o', Alike o o' →
  ∃ y ∈ (fixed o' ((model D).play G.corrupt fun _ => network D dec key K N extra j p r none none)).support, Signed D o' key K r y
/-- The same beside three copies, in a committee with f = T - 1. A helper h forks after round 1 of the batch, and its copy sends a sealed disclosure. A
signer i forks twice in the phase. One copy takes a false sum of round 1 and sends a second message of its own on the same attempt. The other
fails its verdict on a false sum of round 3 and sends zeros. The forks are few. -/
def SignsBesideCopies : Prop := ∃ (G : Setup) (D : Form G Unit) (dec : _) (o : _) (key : KeyInfo) (K : Size) (N : ℕ) (extra : _)
  (j : Party G) (p : ReadyBatch) (r : Request (types G Unit)) (h i : Party G), let t : Task G := .batch univ key K
  G.Ok ∧ G.corrupt = ∅ ∧ Law.Calls Sessions.startsBatch D.driver 0 ∧ D.wire.Undoes dec ∧ G.f key.committee + 1 = G.threshold key.committee ∧
  h ∈ t.holders \ t.signers ∧ i ∈ t.signers ∧ ∀ o', Alike o o' →
  ∃ y ∈ (fixed o' ((model D).play G.corrupt fun _ => network D dec key K N extra j p r (some h) (some i))).support,
    Signed D o' key K r y ∧ FewForks D y.2.log ∧ Repeated D y.2 i ∧ Refused D y.2 i ∧
    (∃ z rid n, .step h 0 (.inr (.give 1 .stop)) (.sealed z, some (t, rid, n)) [] ∈ y.2.log.events ∧ ¬ Good y.2.log h rid) ∧
    ∃ x rid n, .step i 0 (.inr (.give 2 x)) (.summed 0, some (t, rid, n)) [] ∈ y.2.log.events ∧ ¬ Good y.2.log i rid

/-! ## Controls -/
/-- Under the premises and beside a corrupt party, an adversary with no call and no step has a chance of a forgery above 0 at each level. It guesses
the answers of H and ExpandA. -/
def Wins : Prop := ∃ (G : Setup) (D : Form G Unit) (n₀ M₀ S₀ : ℕ) (a : Forgery (types G Unit)), Fits D n₀ M₀ S₀ (2 ^ 128) 1 ∧ G.corrupt.Nonempty ∧
  ∀ level, 0 < forgery D level fun _ => pure a
/-- Each machine is copied after round 1, and both processes take the same reply. -/
def forking (t : Task G) : Net D Unit := do
  let (_, u, h) ← greet D t
  let _ ← each G.n fun i => tell D i 0 (.inr (.copy 0 1))
  let _ ← toAll D 0 fun _ => .first u fun _ => h
  let _ ← toAll D 1 fun _ => .first u fun _ => h
/-- Then no signer is good, and the budget fails. -/
def Forks : Prop := ∃ (G : Setup) (D : Form G Unit) (o : (z : Oracle G) → Oracle.Ans G z) (t : Task G), G.Ok ∧ G.corrupt = ∅ ∧
  ∃ y ∈ (fixed o ((model D).play G.corrupt fun _ => forking D t)).support, ¬ Budget y.2.log
/-- After the set-up both parties of a pair hold one key. -/
def KeysMatch : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) o, ∀ y ∈ (fixed o (layered D).setup).support, ∀ i j, (y.2.1 i).1.2.1 j = (y.2.1 j).1.2.1 i
/-- From round 3 on, a reply whose sum is not the sum of the expected tags drops the process, which says nothing. -/
def NeedsSum : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) (o : (z : Oracle G) → Oracle.Ans G z) (a : Proc G) i keys hedge l r handed tags sum list,
  a.depth ≠ 1 → sum ≠ some (total ((others (taggers a.t a.depth) i).map fun j => o (.inr (.keyed (keys j) (.mark .view j i a.th))))) →
  fixed o ((a.reply i D l r handed tags sum list).via (Want.real i keys hedge)) = .pure (some (.nothing, { a with live := false }))
/-- What a party sends for the bytes m it also sends for any other bytes of this length, at a table that differs only in the stream under the
sum of the tags that it expects. -/
def StaysShut : Prop := ∀ (G : Setup) (o : (z : Oracle G) → Oracle.Ans G z) i keys hedge l v s last (m m' : Bytes), m.length = m'.length →
  48 + m.length ≤ 2 ^ 25 → let z : Oracle G := .inr (.cover l (total ((others s i).map fun j => o (.inr (.keyed (keys j) (.mark l j i v))))) v i)
  ∃ y, fixed o ((Want.close l v s last m).real i keys hedge) = fixed (update o z y) ((Want.close l v s last m').real i keys hedge)
/-- Before round 4, a sum that does not cancel the kept share at a place of the signer's verdict gives zeros with no pad, and the phase ends. -/
def NeedsVerdict : Prop := ∀ (G : Setup) (o : (z : Oracle G) → Oracle.Ans G z) (a : Proc G) i (keys : Party G → Dig) hedge k b m x next y s z f next' place,
  a.memory.phases (k + 1) = some b → a.quick k = some m → pool a.memory = some x → b.wait = some next → b.log.head? = some (s, z) →
  let n := sizeOf a.t (attemptsOf b) s.step
  let lane (j : Party G) : Lane := o (.inr (.keyed (keys j) (.pad (a.phase k).2 (Sessions.pairOf i j))))
  let pad : Vals := ((others a.t.signers i).map fun j => if i < j then Moulin.Engine.nth (lane j) else -Moulin.Engine.nth (lane j)).sum
  next { sum := cut n y } 0 = .send f next' → f.step matches .release _ → Owns a.t.signers n i place → (cut n y place).2 + ((m + pad) place).2 ≠ 0 →
  ∃ a' : Proc G, fixed o ((a.sum i k y).via (Want.real i keys hedge)) = .pure (some (.summed 0, a')) ∧ ∀ b' ∈ a'.memory.phases (k + 1), b'.wait = none
end MoulinHelped.Sealed
