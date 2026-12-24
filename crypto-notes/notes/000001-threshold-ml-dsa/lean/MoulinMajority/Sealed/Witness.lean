import MoulinMajority.Sealed.Statement
import MoulinMajority.Model.Correct
/-! # Witnesses and controls for the sealed layer

The premises can be met, a code of public length decodes each message of a sealed round of a plain batch, and a network that reads
the words of the parties and calls the public oracles alone carries a batch and an online phase to a valid signature within the
budget, also beside a copy of one signer. The controls show that the goal of the adversary can be reached within the budget, that the budget can fail, that a false sum stops a process, and that a sealed message shows nothing of its
bytes until the stream under the sum of the tags is read.

Limits. The witnesses choose the oracles and the draws, so they bound no chance from below, beyond 0. With a protected key the caps
leave room for one step alone, and large caps are met with no key. In the run the three parties are honest and the batch is plain. It is
the degenerate run of `Witness/Correct`: the matrix, the key, the nonce modulo q and the opened response are 0, the hash H is constant,
and the network takes 0 for the public part of the nonce and names the audited candidates. So the signature is one that needs no signer,
and the claim rests on its condition that each party has sent its last message. All pair keys and hedges are 0, and the table gives one pair of streams under each run key and one dither under each seed, so the run does not test how these are derived. Tags, hashes and streams under seals
take any values. No packed batch or handed tag occurs in it, the one disclosure is not opened, no party is corrupt, and the caps of `Fits` are
not shown for it. The forgery tests the goal and not the layer, and no control shows a loss from a fork of all signers. `RoomyQuantum`
takes 2^64 classical calls. At 2^128 of them each term for collisions is at least 2^-125, where Table 1 of proofs/resets-moulin-majority.md has 2^-218 in depth 2^32. -/
noncomputable section
namespace MoulinMajority.Sealed
open Classical Finset Function Common Common.Threshold
open MoulinMajority.Sessions (types holding Mac Room)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
variable {G : Setup} {V : Type}

/-- The premises hold with room for one step, and the set-up can end with a protected key. Its committee has as many corrupt parties as
it bears, and each honest party admits a batch under the key. -/
def Met : Prop := ∃ (G : Setup) (D : Form G Unit) (n₀ M₀ S₀ : ℕ) (o : (z : Oracle G) → Oracle.Ans G z), Fits D n₀ M₀ S₀ (2 ^ 128) 1 ∧
  ∃ y ∈ (fixed o (layered D).setup).support, ∃ key ∈ y.1.1,
    (model D).Protects ⟨y.1, G.corrupt.toList.map .corrupt⟩ true (holding G Unit D.level y.1.1 key) ∧ 0 < G.f key.committee ∧
    #(G.members key.committee ∩ G.corrupt) = G.f key.committee ∧
    ∀ j ∈ G.members key.committee \ G.corrupt, Admits j (y.2.1 j).1.1 (.batch (G.members key.committee) key 4)
/-- The sizes leave room for 2^56 steps among 128 parties, and the added term is then small. -/
def Roomy : Prop := ∃ (G : Setup) (D : Form G Unit), G.n = 128 ∧ Fits D 0 0 0 (2 ^ 128) (2 ^ 56) ∧
  addedTerm (.counted (2 ^ 128)) G (own G (2 ^ 56)) (2 ^ 56) ≤ (1 / 2 ^ 190 : ℝ)

/-- At the same sizes, with 2^128 calls in superposition in 2^32 layers and 2^64 classical calls, the two terms are small. -/
def RoomyQuantum : Prop := ∃ (G : Setup) (D : Form G Unit), G.n = 128 ∧ Fits D 0 0 0 (2 ^ 128 + 2 ^ 32 + 2 ^ 64) (2 ^ 56) ∧
  let v := Gains.quantum (2 ^ 128) (2 ^ 32) (2 ^ 64)
  rootTerm v G (own G (2 ^ 56)) (2 ^ 56) ≤ (1 / 2 ^ 98 : ℝ) ∧ addedTerm v G (own G (2 ^ 56)) (2 ^ 56) ≤ (1 / 2 ^ 187 : ℝ)

/-! ## A code that decodes -/
/-- The message has values at the places that a sealed round of a plain batch fills, and at no others. -/
def Narrow (b : Message G) : Prop := cut (2 ^ 21, 0) b.sum = b.sum ∧ cut (2 ^ 18, 2 ^ 18) b.toCoordinator = b.toCoordinator ∧
  (∀ j, cut (2 ^ 12, 2 ^ 12) (b.entry j) = b.entry j) ∧ b.deal = 0 ∧ b.covered = 0
/-- Each message that the steps can send meets P. -/
def Each {O Q β : Type} {R : Q → Type} (P : Message G → Prop) : PartySteps G O Q R β → Prop
  | .send m k => (∀ o, P (m.body o)) ∧ ∀ r l, Each P (k r l)
  | .ask _ k => ∀ y, Each P (k y)
  | _ => True
/-- dec undoes the code on narrow messages. -/
def Wire.Undoes (W : Wire G) (dec : Bytes → Inner G) : Prop := ∀ t i past (x : Inner G), Narrow x.1 → x.1.seeds = (fun _ => none) →
  dec (List.ofFn (W.code t i past x)) = x
/-- Among at most 128 machines some code decodes, and each message of a plain batch after its deal is narrow, up to the end of the load. -/
def Decodes : Prop := ∀ G : Setup, G.Ok → G.n ≤ 128 → (∃ (W : Wire G) (dec : _), W.Undoes dec) ∧
  ∀ S key (K : ℕ) i, let t : Task G := .batch S key K; t.Ok → Each Narrow (t.plan.engine t i) ∧ ∀ word told, Each Narrow (openMaskedKey t i key word told)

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
def Word.body : Word G → Message G | .clear b _ => b | _ => {}
def Word.tags : Word G → Party G → Mac | .clear _ y => y | _ => 0
/-- One round of online phase 0. -/
def pass (t : Task G) (spread : Bool) (w : Party G → Word G) : Net D (Party G → Word G) := toAll D 0 fun j =>
  .online 0 (fun i => if spread then codeword t.f (w i).body.toCoordinator (G.point j) else (w i).body.entry i) fun i => (w i).tags j
/-- The signature of the first attempt, from the words of rounds 2 and 6, where the public part of the nonce is 0. There is none unless
each party has sent its message of round 6 and both lists fit. -/
def finish (t : Task G) (key : KeyInfo) (msg : Bytes) (w₂ w₆ : Party G → Word G) : X (Option Sig) :=
  let line (w : Party G → Word G) := fit G.point t.parties t.f fun i => (w i).body.toCoordinator
  if (∀ i, w₆ i matches .clear ..) ∧ (line w₂).isSome ∧ (line w₆).isSome then do
    let A ← call (Ora.a key.rho); let mu ← digest hash (key.pk A) msg
    let wt := enc' 14 fun k : Fin (6 * 256) => ((line w₂).getD 0 0 k).2
    pure ((← pickOffset t.row hash A mu wt).map fun p =>
      Correct.assemble (key.pk A) wt p ((fun k : Fin (5 * 256) => ((line w₆).getD 0 0 k).2) + Correct.offset p.k))
  else pure none
/-- Rounds 1 and 2. All machines start process 0 with the same period and source bytes. -/
def greet (t : Task G) : Net D (Dig × (Party G → Dig) × Dig) := do
  let u ← each G.n fun i => (fun | .nonce u => u | _ => 0) <$> tell D i 0 (.inr (.start 0 t (0, 0)))
  let h ← point D (.hash (.part 0 0 none))
  pure (← point D (.hash (.view (← point D (.hash (.rid t u))) {} fun _ => h)), u, h)
/-- The party twin, if there is one, is copied after round 1. The copy takes the reply to round 1, and then End. -/
def split (u : Party G → Dig) (h : Dig) : Option (Party G) → Net D Unit
  | none => pure ()
  | some i => do
    let _ ← tell D i 0 (.inr (.copy 0 1)); let _ ← tell D i 0 (.inr (.give 1 (.first u fun _ => h))); let _ ← tell D i 0 (.inr (.give 1 .stop))
/-- From round 2 on: N rounds up to the commit point in all, the load, the approvals of the request r, and an online phase. -/
def onward (dec : Bytes → Inner G) (key : KeyInfo) (K N : ℕ) (extra : ℕ → Broadcast G) (r : Request (types G V)) (x : Dig × (Party G → Word G)) :
    Net D (Option Sig) := do
  let t : Task G := .batch univ key K
  let x ← relays D dec t extra (N - 1) 1 x
  let _ ← relay D dec t true {} x >>= relay D dec t false {}
  let _ ← each G.n fun i => tell D i 1 (.inl (.sign r))
  let w₂ ← toAll D 0 (fun _ => .sign 0 r) >>= pass D t false
  let w₆ ← pass D t true w₂ >>= pass D t false >>= pass D t false >>= pass D t false
  (finish t key r.msg w₂ w₆).via fun z => .ask (.oracle (.inl z)) .ret
/-- A batch of all machines with its online phase. -/
def network (dec : Bytes → Inner G) (key : KeyInfo) (K N : ℕ) (extra : ℕ → Broadcast G) (r : Request (types G V)) (twin : Option (Party G)) :
    Net D (Option Sig) := do
  let (th, u, h) ← greet D (.batch univ key K)
  split D u h twin
  onward D dec key K N extra r (th, ← toAll D 0 fun _ => .first u fun _ => h)
/-- The tables agree on H, ExpandA, the hash of the tie weights, the streams of pairs and the streams of dithers. They may differ on all
nonces, seeds, keys, tags, hashes and streams under seals. -/
def Alike (o o' : (z : Oracle G) → Oracle.Ans G z) : Prop := (∀ z, o' (.inl z) = o (.inl z)) ∧
  (∀ k a b, o' (.inr (.streams k a b)) = o (.inr (.streams k a b))) ∧ ∀ x y z i c, o' (.inr (.dither x y z i c)) = o (.inr (.dither x y z i c))
/-- The run ends with a signature on the approved message that Verify accepts under a kept and protected key, within the budget. -/
def Signed (o : (z : Oracle G) → Oracle.Ans G z) (key : KeyInfo) (r : Request (types G V)) (y : Option Sig × Config (layered D)) : Prop :=
  ∃ σ ∈ y.1, Budget y.2.log ∧ key ∈ y.2.log.pub.1 ∧ r.share = holding G V D.level y.2.log.pub.1 key ∧
    fixed o ((model D).valid y.2.log 4 ⟨r.share, r.msg, σ⟩) = .pure True
/-- The network can end so, whatever the values of tags, hashes and streams under seals are. It gives a signature only if each party
has sent its message of round 6. -/
def Signs : Prop := ∃ (G : Setup) (D : Form G Unit) (dec : _) (o : _) (key : KeyInfo) (N : ℕ) (extra : _) (r : Request (types G Unit)),
  G.Ok ∧ G.corrupt = ∅ ∧ Law.Calls Sessions.startsBatch D.driver 0 ∧ D.wire.Undoes dec ∧ ∀ o', Alike o o' →
  ∃ y ∈ (fixed o' ((model D).play G.corrupt fun _ => network D dec key 4 N extra r none)).support, Signed D o' key r y
/-- The same beside a copy of one signer, which forks in this session and sends a sealed disclosure. -/
def SignsBesideCopy : Prop := ∃ (G : Setup) (D : Form G Unit) (dec : _) (o : _) (key : KeyInfo) (N : ℕ) (extra : _) (r : Request (types G Unit))
  (i : Party G), G.Ok ∧ G.corrupt = ∅ ∧ Law.Calls Sessions.startsBatch D.driver 0 ∧ D.wire.Undoes dec ∧ ∀ o', Alike o o' →
  ∃ y ∈ (fixed o' ((model D).play G.corrupt fun _ => network D dec key 4 N extra r (some i))).support, Signed D o' key r y ∧
    ∃ z t rid n, .step i 0 (.inr (.give 1 .stop)) (.sealed z, some (t, rid, n)) [] ∈ y.2.log.events ∧ ¬ Good y.2.log i rid

/-! ## Controls -/
/-- The chance of a forgery within the budget is above 0 at each level. The claim names no adversary. `Witness/AfterRun` pins the run. -/
def Wins : Prop := ∃ (G : Setup) (D : Form G Unit) (A : Threshold.Adversary (layered D) (Forgery (types G Unit))), G.Ok ∧
  Law.Calls Sessions.startsBatch D.driver 0 ∧ ∀ level, 0 < forgery D level A
/-- Each machine is copied after round 1, and both processes take the same reply. -/
def forking (t : Task G) : Net D Unit := do
  let (_, u, h) ← greet D t
  let _ ← each G.n fun i => tell D i 0 (.inr (.copy 0 1))
  let _ ← toAll D 0 fun _ => .first u fun _ => h
  let _ ← toAll D 1 fun _ => .first u fun _ => h
/-- Then no signer is good, and the budget fails. -/
def Forks : Prop := ∃ (G : Setup) (D : Form G Unit) (o : (z : Oracle G) → Oracle.Ans G z) (t : Task G), G.Ok ∧ G.corrupt = ∅ ∧
  ∃ y ∈ (fixed o ((model D).play G.corrupt fun _ => forking D t)).support, ¬ Budget y.2.log
/-- From round 3 on, a reply whose sum is not the sum of the expected tags drops the process, which says nothing. -/
def NeedsSum : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) (o : (z : Oracle G) → Oracle.Ans G z) (a : Proc G) i keys hedge l r handed tags sum list,
  a.depth ≠ 1 → sum ≠ some (total ((others (taggers a.t a.depth) i).map fun j => o (.inr (.keyed (keys j) (.mark .view j i a.th))))) →
  fixed o ((a.reply i D l r handed tags sum list).via (Want.real i keys hedge)) = .pure (some (.nothing, { a with live := false }))
/-- What a party sends for the bytes m it also sends for any other bytes of this length, at a table that differs only in the stream under the
sum of the tags that it expects. -/
def StaysShut : Prop := ∀ (G : Setup) (o : (z : Oracle G) → Oracle.Ans G z) i keys hedge l v s last (m m' : Bytes), m.length = m'.length →
  48 + m.length ≤ 2 ^ 25 → let z : Oracle G := .inr (.cover l (total ((others s i).map fun j => o (.inr (.keyed (keys j) (.mark l j i v))))) v i)
  ∃ y, fixed o ((Want.close l v s last m).real i keys hedge) = fixed (update o z y) ((Want.close l v s last m').real i keys hedge)
end MoulinMajority.Sealed
