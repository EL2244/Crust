import Refine.MoulinMajority.Statement.CoordinatorRounds
import Refine.MoulinMajority.Witness.Plays
import MoulinMajority.Model.CleanBound
import MoulinMajority.Witness.Spec.NonzeroKey
open Common Shared.Gauss Moulin.Proof MoulinMajority
/-! # The claim on an honest run of the code to a signature -/
noncomputable section
namespace Refine.Moulin
open Classical Finset Shared.Games Moulin.Proof Common moulin_majority
variable {G : MoulinMajority.Setup} (k : MoulinMajority.Kit G) (X : Tables)

/-- The moves of the log, newest first, lead the code's world from w to the last argument. -/
inductive PlaysOn (w : World G) : Log G → World G → Prop
  | none : PlaysOn w [] w
  | step {log w'} (x u) : PlaysOn w log w' → PlaysOn w (⟨x, (World.move k X u x w').1⟩ :: log) (World.move k X u x w').2
/-- The replies to session c, oldest first, each in its two parts and with the message that it got back. -/
def Log.repliesTo (log : Log G) (c : ℕ) : List ((Bytes × Bytes) × Option Bytes) :=
  (log.filterMap fun | ⟨.reply c' y, m⟩ => if c' = c then some (unframe y, m) else none | _ => none).reverse
/-- The reply to party j that the model's coordinator forms from the messages y of round n + 1 of a phase on one attempt. -/
def replyTo (t : MoulinMajority.Task G) (n : ℕ) (y : MoulinMajority.Party G → Bytes) (j : MoulinMajority.Party G) : Bytes × Bytes :=
  let l : MoulinMajority.Link G := { party := j, task := t, parts := [], runBelow := .inr 0, first := 0, keys := 0, n := n, attempts := 1, live := 1, taken := 1 }
  let v := ByteBlame.formReply l (Coordinator.cutAll l fun i => some (y i)) []
  (v.common, v.own j)
/-- Round n + 1 of key generation or of a batch, and the parts of party i's message y in it. -/
def linkAt (t : MoulinMajority.Task G) (n : ℕ) (j : MoulinMajority.Party G) : MoulinMajority.Link G :=
  { party := j, task := t, parts := [], runBelow := .inl 0, first := 0, keys := 0, n := n }
def partsIn (t : MoulinMajority.Task G) (n : ℕ) (i : MoulinMajority.Party G) (y : Bytes) : ByteBlame.Parts G := (Coordinator.partsK (linkAt t n i) i y).getD []
/-- The reply to party j that the model's coordinator, or in key generation the relay, forms from the messages y of that round, with its own bytes word. -/
def replyIn (t : MoulinMajority.Task G) (n : ℕ) (word : Bytes) (y : MoulinMajority.Party G → Bytes) (j : MoulinMajority.Party G) : Bytes × Bytes :=
  let m i := partsIn t n i (y i)
  let v := if n = 0 then Coordinator.formedK (linkAt t n j) m else ByteBlame.formReply (linkAt t n j) m word
  (v.common, v.own j)
/-- Session c is party j's run of the task t. It sends the messages y, and gets N replies, each formed from the messages before it. -/
def Relayed (log : Log G) (w : World G) (t : MoulinMajority.Task G) (N : ℕ) (word : ℕ → Bytes) (y : ℕ → MoulinMajority.Party G → Bytes) (c : ℕ) (j : MoulinMajority.Party G) : Prop :=
  ∃ e ∈ w.sessions[c]?, e.party = j ∧ ⟨.start j e.task, some (y 0 j)⟩ ∈ log ∧
    log.repliesTo c = (List.range N).map fun n => (replyIn t n (word n) (y n) j, some (y (n + 1) j))
/-- The attempt a of the code holds the points v of a nonce, mod q as they are and mod P by slots, and the public image img. -/
def AttemptHolds (a : sign.Attempt) (v : MoulinMajority.Vals) (img : Vec 6 Fq) : Prop :=
  HoldsQ a.mask.val 2816 v ∧ HoldsP (a.statistic.val.take 2816) 2816 (MoulinMajority.ofP fun g => MoulinMajority.slot (fun i => (v i).1) (g / 256) (g % 256)) ∧
    Rust.Below q a.image.val img

/-- At some tables and seeds, each a value that can be drawn, three honest parties at T = N = 3 run key generation and a batch
(before) and then an online phase, on a setup that meets the premises of the bounds for these moves. All calls return.
Key generation and the batch. There are six sessions, with 28 and 19 replies at each party. The model's coordinator, or in key generation the relay of Statement/CoordinatorRounds, forms each
reply from the messages of the round before. In the batch it adds its own strings, and the image of the sum of the rounding
values in the third messages, at the candidates that the audit leaves.
What the code holds before the phase. Each party stores its point of a key s, with s1 and s2 other than 0. Its ready batch
stands on that share, and attempt τ holds its points of a nonce, mod q and mod P, and the public image img. The whole nonce y
lies near x / (2 g), where x is the value mod P. Its image is that of the secret part plus img, and no other such vector has it.
The phase. There is one request, and the model's coordinator forms each reply from the messages of the round before. The last
messages open to the secret part plus c s1, where c is picked on the image of y and has weight 49. With the public part, which
is y1 less the secret part, and the offset they give a signature that the verifier accepts. It refuses the signature on each
other message, and the response less any one or more of its four terms. Against a share of this key, naming s wins the game there, and so does some
signature on a new message, while this signature on m does not.
Limits. The model and the relay form the replies, the model forms the signature, as a value, and the claim leaves out the coordinator's code and its tests.
The public part is fixed by y and is not read from the field public, and no clause states the rejection test. The refusals force a short secret part, while a real
batch deals it uniform mod q. In the proof the winning signature has z = 0 under the constant value of H and needs no key, the
rounding values mod q are 0, so the clause on their image reads 0 = 0, and each party holds s1 and the secret part whole, so the weights are not tested; dithers, tags and pair keys are 0, the KEM hides
nothing, the protocol's hash collides, no hint is used, H is constant but for three points, and the matrix is a multiple of
the identity on five rows, so t1 shows s1 and Verify reads only the parity of a short response. No party is corrupt, and no
chance is bounded from below. -/
def Signs : Prop := System.Platform.numBits = 64 → ∃ (G : MoulinMajority.Setup) (k : MoulinMajority.Kit G) (r : Rest) (d : Drawn) (before phase : Log G) (w₀ w : World G)
    (key : MoulinMajority.KeyInfo) (s y : Pair) (τ : ℕ) (m request : Bytes) (ks ν cz : ℕ → MoulinMajority.Vals) (img : Vec 6 Fq) (made drawn sent : ℕ → MoulinMajority.Party G → Bytes)
    (word : ℕ → Bytes) (p : Moulin.Proof.Pick) (σ : Sig),
  let X := Tables.of k r d; let A := X.ora (.a key.rho); let pk := key.pk A; let row := (G.params key.committee).row
  let at' (c : ℕ → MoulinMajority.Vals) (j : MoulinMajority.Party G) := MoulinMajority.curve (G.f key.committee) c (G.point j)
  let x : Pair := MoulinMajority.both fun i => (ν 0 i).1.valMinAbs; let secret : Vec 5 Fq := fun i => (ν 0 i).2; let opened : Vec 5 Fq := fun i => (cz 0 i).2
  let Near (y : Pair) := MoulinMajority.Correct.Near row.sc1 4 x.1 0 y.1 ∧ MoulinMajority.Correct.Near row.sc2 4 x.2 0 y.2
  let wt := enc' 14 (Common.image A y); let log := phase ++ before; let t : MoulinMajority.Task G := .batch univ key 4
  let rounding (g : ℕ) : Fq := ∑ i, ((partsIn t 2 i (drawn 2 i)).toCoordinator g).2
  let kept := MoulinMajority.candidateOf t { audited := (MoulinMajority.audited (X.gOf "audit" [part request 0, word 2]) t.audits (List.range t.candidates) 0).1 }
  (k.Ok ∧ Laid G ∧ Sized k.K ∧ Reach G log.length ∧ MoulinMajority.Clean.Sizes G (2 * log.length) ∧ (∀ z, d z ∈ (Point.dist z).support)) ∧
  (G.n = 3 ∧ G.members key.committee = univ ∧ G.threshold key.committee = 3 ∧ G.corrupt = ∅) ∧
  (Plays k X before w₀ ∧ PlaysOn k X w₀ phase w ∧ w.broke = false ∧ before.length ≤ 148 ∧ phase.length ≤ 18 ∧ w₀.sessions.length = 6) ∧
  (InRange s ∧ Passes row s ∧ Common.image A s = key.t ∧ s.1 ≠ 0 ∧ s.2 ≠ 0 ∧ ks 0 = MoulinMajority.keyAndGram row s) ∧
  (part request 1 = MoulinMajority.counted [τ] ∧ part request 2 = m ∧ ∀ b r y, ⟨.sign b r, y⟩ ∈ log → r = request) ∧
  word 3 = MoulinMajority.pack [(true, 1536 * 4)] (MoulinMajority.ofQ fun g =>
    Moulin.Engine.nth (MoulinMajority.imageOf A (MoulinMajority.after (2816 * kept (g / 1536)) rounding)) (g % 1536)) ∧
  (∀ j : MoulinMajority.Party G, ∃ a b c, Relayed before w₀ (.keygen key.committee) 28 (fun _ => []) made a j ∧ Relayed before w₀ t 19 word drawn b j ∧
    (∃ e ∈ w₀.sessions[b]?, e.party = j ∧ (∃ x ∈ e.base, x ∈ w₀.shares ∧ x.party = j ∧ World.Reads X x key (at' ks j)) ∧
      ∃ batch a, e.stands = .ready batch ∧ batch.attempts.val[τ]? = some (some a) ∧ AttemptHolds a (at' ν j) img) ∧
    (∃ e ∈ w.sessions[c]?, ∃ z, e.stands = .signs b z) ∧ ⟨.sign b request, some (sent 0 j)⟩ ∈ phase ∧
    phase.repliesTo c = (List.range 5).map (fun n => (replyTo t n (sent n) j, some (sent (n + 1) j))) ∧
    sent 5 j = MoulinMajority.pack [(true, 1280)] (at' cz j)) ∧
  (Near y ∧ Common.image A y = MoulinMajority.imageOf A (fun i => (ν 0 i).2) + img ∧ ∀ y', Near y' → Common.image A y' = Common.image A y → y' = y) ∧
  (MoulinMajority.Correct.Picked X.ora row pk m wt p ∧ #{i | p.c i ≠ 0} = 49 ∧ 523776 < size (centred (scale p.c fun i => ((pk.t1 i).val * 2 ^ 13 : Fq)))) ∧
  (opened = secret + scale p.c (modq s.1) ∧ σ = MoulinMajority.Correct.assemble pk wt p (opened + (modq y.1 - secret) + MoulinMajority.Correct.offset p.k)) ∧
  (MoulinMajority.Correct.Accepted X.ora pk m σ ∧ (∀ m' ≠ m, MoulinMajority.Correct.Refused X.ora pk m' σ.ct σ.z) ∧
    ∀ l ≠ [], l.Sublist [secret, modq y.1 - secret, MoulinMajority.Correct.offset p.k, scale p.c (modq s.1)] → MoulinMajority.Correct.Refused X.ora pk m σ.ct (σ.z - l.sum)) ∧
  (∃ no, (∃ x ∈ w.shares[no]?, ∃ v, World.Reads X x key v) ∧ (∀ b, w.Won X b (.key no s)) ∧ ∃ m' σ', m' ≠ m ∧ w.Won X false (.forged no m' σ')) ∧ ∀ no b, ¬ w.Won X b (.forged no m σ)
end Refine.Moulin
