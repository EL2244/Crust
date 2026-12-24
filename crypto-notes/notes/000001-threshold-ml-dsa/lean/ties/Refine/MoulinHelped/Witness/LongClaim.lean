import Refine.MoulinHelped.Statement.CoordinatorRounds
import Refine.MoulinHelped.Witness.Plays
import MoulinHelped.Model.CleanBound
import MoulinHelped.Witness.Spec.NonzeroKey
open Common Shared.Gauss Moulin.Proof MoulinMajority MoulinHelped
/-! # The claim on an honest six-round phase of the code that reaches a signature -/
noncomputable section
namespace Refine.Helped
open Classical Finset Shared.Games Moulin.Proof Common moulin_majority
variable {G : MoulinHelped.Setup} (k : MoulinHelped.Kit G) (X : Tables)

/-- The moves of the log, newest first, lead the code's world from w to the last argument. -/
inductive PlaysOn (w : World G) : Log G → World G → Prop
  | none : PlaysOn w [] w
  | step {log w'} (x u) : PlaysOn w log w' → PlaysOn w (⟨x, (World.move k X u x w').1⟩ :: log) (World.move k X u x w').2
/-- The replies to session c, oldest first, each in its two parts and with the message that it got back. -/
def Log.repliesTo (log : Log G) (c : ℕ) : List ((Bytes × Bytes) × Option Bytes) :=
  (log.filterMap fun | ⟨.reply c' y, m⟩ => if c' = c then some (unframe y, m) else none | _ => none).reverse
/-- The reply to party j that the model's coordinator forms from the messages y of round n + 1 of a six-round phase on one attempt. -/
def longReply (t : MoulinHelped.Task G) (n : ℕ) (y : MoulinHelped.Party G → Bytes) (j : MoulinHelped.Party G) : Bytes × Bytes :=
  let l : MoulinHelped.Link G := { party := j, task := t, parts := [], runBelow := .inr 0, first := 0, keys := 0, n := n, attempts := 1, live := 1, taken := 1 }
  let v := ByteBlame.formReply l (Coordinator.cutAll l fun i => some (y i)) []
  (v.common, v.own j)
/-- The attempt a of the code holds the points v of a nonce, mod q as they are and mod P by slots, and the public image img. -/
def AttemptHolds (a : sign.Attempt) (v : Vals) (img : Vec 6 Fq) : Prop :=
  HoldsQ a.mask.val 2816 v ∧ HoldsP (a.statistic.val.take 2816) 2816 (ofP fun g => slot (fun i => (v i).1) (g / 256) (g % 256)) ∧
    Rust.Below q a.image.val img

/-- At some tables and seeds, each a value that can be drawn, three honest parties at T = N = 3 run key generation and a batch
(before) and then a six-round phase, on a setup that meets the premises of the bounds for these moves. All calls return.
What the code holds before the phase. Each party stores its point of a key s, with s1 and s2 other than 0. Its ready batch
stands on that share, and attempt τ holds its points of a nonce, mod q and mod P, and the public image img. The whole nonce y
lies near x / (2 g), where x is the value mod P. Its image is that of the secret part plus img, and no other such vector has it.
Each batch refuses the start of a helper.
The phase. There is one request, of kind 2, and after it session c is a six-round phase on the batch b. The model's
coordinator forms each reply from the messages of the round before. The last messages open to the secret part plus c s1,
where c is picked on the image of y and has weight 49. With the public part, which is y1 less the secret part, and the offset
they give a signature that the verifier accepts. It refuses the signature on each other message, and the response less any
one or more of its four terms. Against a share of this key, naming s wins the game there, and so does some
signature on a new message, while this
signature on m does not.
Limits. T = N, so no party is a helper, and no start by help_long passes here. The replies of key generation and of the batch are not tied to the messages, and
the inputs of the rejection test are not read, so the accept bit may rest on false values. The public part is fixed by y
and is not read from the field public or from the coordinator's code, and the model forms the signature, as a value. The
refusals force a short secret part, while a real batch deals it uniform mod q. In the proof the winning signature has z = 0
under the constant value of H and needs no key, and each party holds s1 and the secret part whole, so the weights are not tested;
dithers, the tags of messages and pair keys are 0, the KEM hides nothing, the protocol's hash collides, no hint is used, H is
constant but for three points, and the matrix is a multiple of the identity on five rows, so t1 shows s1 and Verify reads
only the parity of a short response. No party is corrupt, and no chance is bounded from below. -/
def Signs : Prop := System.Platform.numBits = 64 → ∃ (G : MoulinHelped.Setup) (k : MoulinHelped.Kit G) (r : Rest) (d : Drawn) (before requests rounds : Log G) (w₀ w₁ w : World G)
    (key : MoulinHelped.KeyInfo) (s y : Pair) (τ : ℕ) (m request : Bytes) (ks ν cz : ℕ → Vals) (img : Vec 6 Fq) (sent : ℕ → MoulinHelped.Party G → Bytes)
    (p : Moulin.Proof.Pick) (σ : Sig),
  let X := Tables.of k r d; let A := X.ora (.a key.rho); let pk := key.pk A; let row := (G.params key.committee).row
  let at' (c : ℕ → Vals) (j : MoulinHelped.Party G) := curve (G.f key.committee) c (G.point j)
  let x : Pair := MoulinHelped.both fun i => (ν 0 i).1.valMinAbs; let secret : Vec 5 Fq := fun i => (ν 0 i).2; let opened : Vec 5 Fq := fun i => (cz 0 i).2
  let Near (y : Pair) := MoulinHelped.Correct.Near row.sc1 4 x.1 0 y.1 ∧ MoulinHelped.Correct.Near row.sc2 4 x.2 0 y.2
  let wt := enc' 14 (Common.image A y); let log := rounds ++ requests ++ before
  (k.Ok ∧ Laid G ∧ Sized k.K ∧ Reach G log.length ∧ MoulinHelped.Clean.Sizes G (2 * log.length) ∧ (∀ z, d z ∈ (Point.dist z).support)) ∧
  (G.n = 3 ∧ G.members key.committee = univ ∧ G.threshold key.committee = 3 ∧ G.corrupt = ∅) ∧
  (Plays k X before w₀ ∧ PlaysOn k X w₀ requests w₁ ∧ PlaysOn k X w₁ rounds w ∧ w.broke = false) ∧
  (InRange s ∧ Passes row s ∧ Common.image A s = key.t ∧ s.1 ≠ 0 ∧ s.2 ≠ 0 ∧ cut (2944, 1280) (ks 0) = MoulinHelped.keyAndGram row s) ∧
  (part request 1 = MoulinHelped.counted [τ] ∧ part request 2 = m ∧ part request 3 = [2] ∧ ∀ b r y, ⟨.sign b r, y⟩ ∈ log → r = request) ∧
  (∀ j : MoulinHelped.Party G, ∃ b c,
    (∃ e ∈ w₀.sessions[b]?, e.party = j ∧ (∃ x ∈ e.base, x ∈ w₀.shares ∧ x.party = j ∧ World.Reads X x key (at' ks j)) ∧
      ∃ ready a, e.stands = .ready ready ∧ ready.batch.attempts.val[τ]? = some (some a) ∧ AttemptHolds a (at' ν j) img ∧
        ∀ y z, moulin_helped.deposit.Ready.help_long (X := X.ext) ready y z = .ok (.Err .Task, ready)) ∧
    ⟨.sign b request, some (sent 0 j)⟩ ∈ requests ∧ (∃ e ∈ w₁.sessions[c]?, ∃ z, e.stands = .signs b z) ∧
    Log.repliesTo (rounds ++ requests) c = (List.range 5).map (fun n => (longReply (.batch univ key 4) n (sent n) j, some (sent (n + 1) j))) ∧
    sent 5 j = MoulinHelped.pack [(true, 1280)] (at' cz j)) ∧
  (Near y ∧ Common.image A y = MoulinHelped.imageOf A (fun i => (ν 0 i).2) + img ∧ ∀ y', Near y' → Common.image A y' = Common.image A y → y' = y) ∧
  (MoulinHelped.Correct.Picked X.ora row pk m wt p ∧ #{i | p.c i ≠ 0} = 49 ∧ 523776 < size (centred (scale p.c fun i => ((pk.t1 i).val * 2 ^ 13 : Fq)))) ∧
  (opened = secret + scale p.c (modq s.1) ∧ σ = MoulinHelped.Correct.assemble pk wt p (opened + (modq y.1 - secret) + MoulinHelped.Correct.offset p.k)) ∧
  (MoulinHelped.Correct.Accepted X.ora pk m σ ∧ (∀ m' ≠ m, MoulinHelped.Correct.Refused X.ora pk m' σ.ct σ.z) ∧
    ∀ l ≠ [], l.Sublist [secret, modq y.1 - secret, MoulinHelped.Correct.offset p.k, scale p.c (modq s.1)] → MoulinHelped.Correct.Refused X.ora pk m σ.ct (σ.z - l.sum)) ∧
  (∃ no, (∃ x ∈ w.shares[no]?, ∃ v, World.Reads X x key v) ∧ (∀ b, w.Won X b (.key no s)) ∧ ∃ m' σ', m' ≠ m ∧ w.Won X false (.forged no m' σ')) ∧ ∀ no b, ¬ w.Won X b (.forged no m σ)
end Refine.Helped
