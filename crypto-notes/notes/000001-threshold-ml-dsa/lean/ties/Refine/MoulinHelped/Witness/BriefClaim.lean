import Refine.MoulinHelped.Witness.LongClaim
open Common Shared.Gauss Moulin.Proof MoulinMajority
/-! # An honest four-round phase of the code reaches a signature: the claim -/
noncomputable section
namespace Refine.Helped
open Classical Finset Shared.Games Moulin.Proof Common moulin_majority
variable {G : MoulinHelped.Setup} (k : MoulinHelped.Kit G) (X : Tables)

/-- Moves lead from one log and world to another. -/
def Onward : Log G × World G → Log G × World G → Prop :=
  Relation.ReflTransGen fun a b => ∃ x u, b = (⟨x, (World.move k X u x a.2).1⟩ :: a.1, (World.move k X u x a.2).2)
/-- On its way to the log and the world w, the run makes the move x in a world that meets P, and the move shows y. -/
def Made (log : Log G) (w : World G) (x : Call G) (y : x.Reply) (P : World G → Prop) : Prop :=
  ∃ log₁ w₁ u, Plays k X log₁ w₁ ∧ P w₁ ∧ (World.move k X u x w₁).1 = y ∧ Onward k X (⟨x, y⟩ :: log₁, (World.move k X u x w₁).2) (log, w)
/-- Session b is a ready batch of party j on its stored share of the key, whose points of s1 it holds. Its attempt 0 holds
these points of a nonce and of the coin, and this public image. -/
def Carries (b : ℕ) (j : MoulinHelped.Party G) (key : MoulinHelped.KeyInfo) (share nonce coin : Vals) (img : Vec 6 Fq) (w : World G) : Prop :=
  ∃ e ∈ w.sessions[b]?, e.party = j ∧ (∃ x ∈ e.base, x ∈ w.shares ∧ x.party = j ∧ World.Reads X x key share) ∧
    ∃ ready a, e.stands = .ready ready ∧ HoldsQ ready.batch.s1.val 1280 share ∧ ready.batch.attempts.val[0]? = some (some a) ∧
      AttemptHolds a nonce img ∧ HoldsP a.coin.val 121 coin
/-- Session c is a four-round phase on the batch b. On the reply y its call returns Done with the verdict true and the message m. -/
def Accepts (c b : ℕ) (y m : Bytes) (w : World G) : Prop := letI := X.ext
  ∃ e ∈ w.sessions[c]?, ∃ e' ∈ w.sessions[b]?, ∃ s ready v after, e.stands = .briefs b s ∧ e'.stands = .ready ready ∧
    moulin_helped.short.Short.round s ready (slice y) = .ok (.Ok (.Done true v), after) ∧ Rust.bytes v.val = m
/-- The forms of the four messages of a phase on one attempt among three signers. -/
def briefForm : ℕ → MoulinHelped.Form
  | 0 => [(true, 1536)] | 1 => [(false, 1), (true, 8)] | 2 => [(false, 4), (true, 24)] | _ => [(false, 1280)]

/-- At some tables and seeds, each a value that can be drawn, the calls of three honest parties all return, on a setup with
T = N = 3 that meets the premises of the bounds for the moves of the run.
What the code holds. The stored shares lie on polynomials S through a key s with s1 and s2 other than 0, and c t1 2^13
passes 2γ₂ at some place. Party j's batch b j gets the only request of the run, for attempt 0, the message m and four rounds.
At that move it stands on j's share, and the attempt holds points N of a nonce, mod q (the secret part ν) and mod P, points C
of the coin, and the public image img. The whole nonce y lies near x / (2 g), where x is the value mod P. Its image is that
of ν plus img, and no other such vector has it.
The phase. Session c j sends four messages, each reply is the sum of the messages before it, and the last call returns the
verdict true. The first messages sum to the image of ν. The bits of the cells that the opened statistic admits sum to 1,
so the accept bit is 1. The last messages sum to ν + c s1, where c is picked on the image of y and has weight 49. With
the public part, which is y1 less ν, and the offset this is the response of a signature that the verifier accepts. It refuses
the signature on each other message, and the response less any one or more of its four terms. A signer whose verdict fails
sends zeros. The verdicts exclude that run, and the sum, which is not 0, excludes the run in which all three fail.
Limits. No helper deposits a term. The replies of key generation and of the batch are not tied to the messages, and the
inputs of the rejection test are not read, so the accept bit may rest on false values. The public
part is fixed by y and is not read from the field public or from the coordinator's code, and the model forms the signature,
as a value. The refusals ask for short responses, so ν is short, while a real batch deals it uniform mod q. In the proof the
KEM hides nothing, the protocol's hash collides, H is constant but for three points, and the matrix is 511 * 2^13 times the
identity on five rows, so t1 shows s1 and the verifier reads only the parity of a short response. The pads are 0 and each
party holds s1 and ν whole, so the run does not show that terms or pads cancel, and it tests neither the sharing nor the
hints. No party is corrupt, and no chance is bounded from below. -/
def SignsBrief : Prop := System.Platform.numBits = 64 → ∃ (G : MoulinHelped.Setup) (k : MoulinHelped.Kit G) (r : Rest) (d : Drawn) (log : Log G) (w : World G)
    (key : MoulinHelped.KeyInfo) (m sid : Bytes) (b c : MoulinHelped.Party G → ℕ) (S N C : ℕ → Vals) (v : ℕ → MoulinHelped.Party G → Vals) (s y : Pair)
    (img : Vec 6 Fq) (p : Moulin.Proof.Pick) (σ : Sig),
  let X := Tables.of k r d; let A := X.ora (.a key.rho); let pk := key.pk A; let row := (G.params key.committee).row
  let request := MoulinHelped.encode [sid, MoulinHelped.counted [0], m, [1]]; let point (f : ℕ → Vals) (j) := curve (G.f key.committee) f (G.point j)
  let sent (n j) := MoulinHelped.pack (briefForm n) (v n j); let sum (n) := ∑ j, v n j
  let x : Pair := MoulinHelped.both fun i => (N 0 i).1.valMinAbs; let ν : Vec 5 Fq := fun i => (N 0 i).2; let z : Vec 5 Fq := fun i => ((sum 3 i).1.val : Fq)
  let Near (y : Pair) := MoulinHelped.Correct.Near row.sc1 4 x.1 0 y.1 ∧ MoulinHelped.Correct.Near row.sc2 4 x.2 0 y.2
  let secret := MoulinHelped.imageOf A fun i => (N 0 i).2; let wt := enc' 14 (Common.image A y)
  (k.Ok ∧ Laid G ∧ Sized k.K ∧ Reach G log.length ∧ MoulinHelped.Clean.Sizes G (2 * log.length) ∧ ∀ z, d z ∈ (Point.dist z).support) ∧
  (G.n = 3 ∧ G.threshold key.committee = 3 ∧ G.corrupt = ∅) ∧ (Plays k X log w ∧ w.broke = false ∧ ∀ b r y, ⟨.sign b r, y⟩ ∈ log → r = request) ∧
  (InRange s ∧ s.1 ≠ 0 ∧ s.2 ≠ 0 ∧ Common.image A s = key.t ∧ cut (2944, 1280) (S 0) = MoulinHelped.keyAndGram row s) ∧
  (∀ j, Made k X log w (.sign (b j) request) (some (sent 0 j)) (Carries X (b j) j key (point S j) (point N j) (point C j) img) ∧
    ∀ n < 3, ∃ reply, unframe reply = (MoulinHelped.pack (briefForm n) (sum n), []) ∧
      Made k X log w (.reply (c j) reply) (some (sent (n + 1) j)) fun w₁ => n = 2 → Accepts X (c j) (b j) reply (sent 3 j) w₁) ∧
  (Near y ∧ Common.image A y = secret + img ∧ ∀ y', Near y' → Common.image A y' = Common.image A y → y' = y) ∧
  ((∀ i : Fin (6 * 256), (sum 0 i).2 = secret i) ∧ ∑ i ∈ range 120 with Admitted row (sum 1 0).1 i, (C 0 (1 + i)).1 = 1 ∧
    z = ν + scale p.c (modq s.1) ∧ z ≠ 0) ∧
  (MoulinHelped.Correct.Picked X.ora row pk m wt p ∧ #{i | p.c i ≠ 0} = 49 ∧ 523776 < size (centred (scale p.c fun i => ((pk.t1 i).val * 2 ^ 13 : Fq)))) ∧
  σ = MoulinHelped.Correct.assemble pk wt p (z + (modq y.1 - ν) + MoulinHelped.Correct.offset p.k) ∧ MoulinHelped.Correct.Accepted X.ora pk m σ ∧
  (∀ m' ≠ m, MoulinHelped.Correct.Refused X.ora pk m' σ.ct σ.z) ∧
  ∀ l ≠ [], l.Sublist [ν, modq y.1 - ν, MoulinHelped.Correct.offset p.k, scale p.c (modq s.1)] → MoulinHelped.Correct.Refused X.ora pk m σ.ct (σ.z - l.sum)
end Refine.Helped
