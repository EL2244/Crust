import Block.Late.Statement.Sets
import Block.Joined.Statement.Joined
/-! # Blocks with late approval on the lattice engine

The game of `Block.Joined`, where a party notes its release at round 4 as in `Scheme`. This is a form of the late bound in section 6 of
`proofs/block-sessions.md` for row 0, at key sets 5 and 6. The engine, the rules around it, the hand-over of its outputs, the step from toss 1 to the
trusted coin, the translator and the engine's terms are those of that game. So are its lists of what is ideal, what is more or less than the
protocol gives and what is left out, and the limits in the header of `Scheme` hold too. The factor of late approval multiplies the advantage of the
solvers for ML-DSA-65's problems, and not the engine's terms. The engine's solvers run the whole game and decide its goal, which
quantifies over all commitment hashes, requests and holdings. Their work is not counted. `Secure` bounds neither the runs nor the resharings,
and its bound is above 1 from `2^80` runs on, for each adversary. At the sizes of `Figure` the floor is `2^-69` or `2^-66`, whose largest part is the engine's soundness error. That each win
in the game with early notes is a win here is not stated. At the cap on calls `Y` leads (`Block/Range`), and at prices in core-SVP the figure passes 1 near `2^179` calls (estimated). -/
noncomputable section
namespace Block.Late.Joined
open Common Common.Threshold Moulin Classical
open MoulinBlock.Engine (After simulator soundnessError factor)
open MoulinTracked.Signer (Loss bound)
open BlockSigner (Form)
open Block.Joined (Params kit Members Attacker gate face rules admitted tossing isOracle after)
section
variable [p : Params] {Z : Members} {C : Finset ℕ} {R : ℕ} (Q : Caps)

/-- The scheme's answer to a move, with the notes of late approval in the reply and in the log. -/
def answer : (x : Move (Block.scheme Q)) → Config (Block.scheme Q) →
    Prog IdealSigner.Oracle IdealSigner.Oracle.Answer (x.Reply × Config (Block.scheme Q))
  | .step i n x, g => (fun r => r.1.elim r fun y => let l := notes n x (g.state i) y.2
      (some (y.1, l), { r.2 with log := g.log.add (.step i n x y.1 l) })) <$> (Block.model Q).answer (.step i n x) g
  | x, g => (Block.model Q).answer x g
/-- The game after the final check, with these answers to the scheme's moves and the goal of late approval. The calls of the functionality
get the answers `f`. -/
@[reducible] def later (f : (x : (face Q Z C R).Q) → (after Q Z C R).σ →
    Prog IdealSigner.Oracle IdealSigner.Oracle.Answer ((face Q Z C R).R x × (after Q Z C R).σ)) : After (face Q Z C R) (Forgery τ) :=
  { after Q Z C R with
    answer := fun
      | .inl x, w => (fun r => (r.1, (r.2, w.1.2), w.2)) <$> gate Q w.1.2 (answer Q) x w.1.1
      | .inr x, w => f (.inr x) w
    last a w := (decide ·) <$> (Block.model Q).unreleased 4 a w.1.1 }
/-- **The chance of a forgery on a message that is not released**, against the joined protocol. -/
def forgery (n : ℕ) (A : Attacker Q Z C R) : ℝ := ((later Q (after Q Z C R).answer).real (rules n)).chance (admitted A)
/-- The same game with the written draw of `Block.Joined`. -/
abbrev drawn (trusted : Bool) (Z : Members) (C : Finset ℕ) (R : ℕ) := later Q (Block.Joined.drawn Q trusted Z C R).answer
/-- The bound, if `x` bounds the chance in the game of `Scheme`. -/
def total (n : ℕ) (A : Attacker Q Z C R) (x : ℝ) : ℝ := let K := drawn Q false Z C R
  K.trapdoorTerms (rules n) (admitted A) + soundnessError n + factor n * (K.hidingTerms (rules n) (admitted A) + x)
/-- A move of the scheme, as the same move of the scheme with late approval. -/
def toLate : (x : Move (Block.scheme Q)) → Prog (Move (scheme Q)) Move.Reply x.Reply
  | .oracle z => call (Move.oracle (S := scheme Q) z)
  | .step i n x => call (Move.step (S := scheme Q) i n x)
  | .corrupt _ => pure none
  | .ideal c x => call (Move.ideal (S := scheme Q) c x)
/-- The translator around an adversary against the functionality. -/
def translate (B : (face Q Z C R).I → Prog (face Q Z C R).Q (face Q Z C R).R (Forgery τ)) : Adversary (scheme Q) (Forgery τ) :=
  fun i => (Block.Joined.translate Q B i).via (toLate Q)
/-- The engine's simulator with the coin around `A`, under the translator. -/
def reduce (n : ℕ) (A : Attacker Q Z C R) : Adversary (scheme Q) (Forgery τ) :=
  translate Q (Z := Z) (C := C) (R := R) ((tossing Q n).run (admitted A))
end
/-- **Toss 1 becomes the trusted coin**, with no loss. -/
def Tosses : Prop := ∀ [Params] (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ) (A : Attacker Q Z C R),
  (drawn Q false Z C R).ideal.chance ((simulator (rules n)).run (admitted A)) ≤ (drawn Q true Z C R).ideal.chance ((tossing Q n).run (admitted A))
/-- **With a trusted coin, the functionality shows no more than the scheme's preprocessing.** -/
def Translates : Prop := ∀ [Params] (Q : Caps) (Z : Members) (C : Finset ℕ) (R : ℕ) B,
  (drawn Q true Z C R).ideal.chance B ≤ Late.forgery Q C (translate Q B)
/-- **A forger against the joined protocol is a forger against the scheme with late approval**, but for the engine's terms. -/
def ToScheme : Prop := ∀ [Params] (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ) (A : Attacker Q Z C R), Z.Ok C →
  forgery Q n A ≤ total Q n A (Late.forgery Q C (reduce Q n A))
/-- **Calls of the reduction.** It passes each call of an oracle on once, and makes at most one move for each other move. -/
def Counted : Prop := ∀ [Params] (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ) (A : Attacker Q Z C R) k M,
  (∀ i, Law.Calls (isOracle Q) (A i) k) → Sends (isOracle Q) A M →
  (∀ i, Law.Calls Move.isOracle (reduce Q n A i) k) ∧ Sends Move.isOracle (reduce Q n A) M
/-- The claim for an adversary with `k` calls of the oracles and `M` other moves, when the blocks that open toss 1 hold at most `N` attempts in all
and at most `2^60` attempts are requested. -/
def Secure (d : Digit) (N : ℕ) (l : Loss) : Prop := letI := d.params
  ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ) (A : Attacker Q Z C R) α k M, Z.Ok C →
  238 * Q.blocks ≤ N → Q.attempts ≤ 2 ^ 60 → Q.names = 1 → 1 < α → α ≤ 2 ^ 16 →
  (∀ i, Law.Calls (isOracle Q) (A i) k) → Sends (isOracle Q) A M → k + 510 * M ≤ 2 ^ 256 →
  let B := reduce Q n A; let at' (Y : ℝ) := total Q n A (bound l Q.resharings α (Form.late.price d.keySet Y) + Q.extra k M)
  forgery Q n A ≤ at' (lattices d Q C B) ∧ forgery Q n A ≤ at' (forgers d Q C B + hashed k M / 2 ^ 512)
/-- **Down to the engine's LWE problems, and to MLWE and SelfTargetMSIS at the parameters of ML-DSA-65, or to key-only forgery with `t` in
full plus key recovery**, at key sets 5 and 6. -/
def Lines : Prop := (Secure .five (2 ^ 60) ⟨1680, 1.040, 1 / 2 ^ 130⟩ ∧ Secure .five (2 ^ 64) ⟨672, 1.216, 1 / 2 ^ 131⟩) ∧
  Secure .six (2 ^ 60) ⟨1424, 1.071, 1 / 2 ^ 128⟩ ∧ Secure .six (2 ^ 64) ⟨480, 1.339, 1 / 2 ^ 130⟩
/-- The claim at the order `2^12`, with at most `2^r` runs of single parties, `2^22` resharings and `2^180` calls and moves. The last term covers the
soundness error, the floor of `bound` and `Q.extra k M`. -/
def InNumbers (d : Digit) (N : ℕ) (κ e : ℝ) (r : ℕ) (f : ℝ) (E : ℕ) : Prop := letI := d.params
  ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ) (A : Attacker Q Z C R) k M, Z.Ok C → n ≤ 2 ^ r → Q.resharings ≤ 2 ^ 22 →
  238 * Q.blocks ≤ N → Q.attempts ≤ 2 ^ 60 → Q.names = 1 → (∀ i, Law.Calls (isOracle Q) (A i) k) → Sends (isOracle Q) A M →
  k + M ≤ 2 ^ 180 → let K := drawn Q false Z C R
  ∀ Y ∈ [lattices d Q C (reduce Q n A), forgers d Q C (reduce Q n A)], forgery Q n A ≤
    K.trapdoorTerms (rules n) (admitted A) + f * (K.hidingTerms (rules n) (admitted A) + κ * (Y + 1 / 2 ^ 198) ^ e) + 1 / 2 ^ E
/-- **The bound in numbers**, for the four rows of `Lines` in their order. -/
def Figure : Prop :=
  (InNumbers .five (2 ^ 60) 2.71 0.9991 60 1.0001 69 ∧ InNumbers .five (2 ^ 64) 3.17 0.9982 64 1.0012 66) ∧
  InNumbers .six (2 ^ 60) 2.41 0.999 60 1.0001 69 ∧ InNumbers .six (2 ^ 64) 3.03 0.9976 64 1.0012 66
end Block.Late.Joined
