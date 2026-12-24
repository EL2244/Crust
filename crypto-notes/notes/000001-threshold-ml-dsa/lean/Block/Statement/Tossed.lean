import Block.Statement.Composed
import MoulinUnaided.Statement.Tosses
/-! # The coin as a toss by hash commitments

Here the parties toss the coin of a block themselves. Each signer that has joined the session commits to a uniform piece, opens
it on a view that lists its own commitment, tests all openings and reads the coin from a random oracle `G` at the sum of the
pieces modulo `2^512`. The code of these three steps and of `G` is the real form of `MoulinUnaided.Statement.Tosses`. The adversary
hands each party its view and the openings, and calls `G` classically. All else is the scheme of `Scheme`.

This proves one part of the step to the trusted coin in Theorem B′ of `proofs/block-sessions.md`: commitments hide and bind, and the value is written into `G` when
the first honest signer opens. Two parts stay built into the resources: a pass of preprocessing leaves all honest parties
with one coin (`enter` below), and the secret part of the block is uniform given the coin and the past (`Batch.law`). The term for
guesses is quadratic in the calls since it pays for the commitments too, which `proofs/moulin-unaided.md` charges in its term for channels.

*Ideal.* Preprocessing takes a coin once all honest parties of the toss have read it. The name of a session fixes its signers
at the first honest commitment, and a party tosses once under a name, which stand for the hash of the task with fresh
nonces. No term pays for collisions of names or digests, or for guessed tags. Pieces and openings are fresh uniform draws. The
cap on blocks counts the sessions in which the first honest signer opens its piece. This cap and `enter` read the corrupt set
`C`, so they are devices of the game and no code of a party. The real form of the toss does not read `late`.
*More than the protocol gives the adversary.* It picks the parties of a toss with no test, so one honest party may toss alone.
Views need no echo, a read that fails may come again, the task that is named after the toss may have other signers, and a
party that loads the block does not test its coin. *Less:* a read does not show whether it passed. The adversary learns this
from up to 129 calls of `G`, which `q` then counts. *Left out:* what `Scheme` leaves out, copied runs among it, the engine's own uses
of this toss, quantum calls of `G` and work. One call of `G` gives a whole coin, about `2^26` bits on lines, which the reduction draws at
each new call, and it searches its table of `G` at each opening. -/
noncomputable section
namespace Block.Tossed
open Common Common.Threshold Common.Channels Moulin Finset Classical Function
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit Loss bound toLattices toForgery lines18)
open MoulinUnaided.EngineWire
variable [kit : Kit]

/-- 64 bytes, as bits under exclusive or. -/
abbrev Piece := Fin 512 → ZMod 2
@[irreducible] def pieces : ℕ := 2 ^ 512
instance : NeZero pieces := ⟨by unfold pieces; positivity⟩
/-- The binary digits of a number modulo `2^512`. -/
def digits : ZMod pieces ≃ Piece :=
  ((ZMod.finEquiv pieces).symm.toEquiv.trans (finCongr (by unfold pieces; rfl))).trans (finFunctionFinEquiv (m := 2) (n := 512)).symm
/-- The first honest party of `S`, for the corrupt parties `C`. -/
def lead (C S : Finset ℕ) : ℕ := sInf {j | j ∈ S ∧ j ∉ C}
/-- A toss is named by its session and signers, and a view lists a commitment for each party. Only the ideal form of the toss,
which the reduction runs, treats the first honest signer apart. -/
@[reducible] def plan (C : Finset ℕ) : Tosses.Plan where
  S := ℕ × Finset ℕ
  Id := ℕ
  κ := ℕ → Piece × Piece
  M := ZMod pieces
  W := Piece
  Rnd := Piece
  Fp := Piece
  V := kit.Pub
  U := Unit
  enc := digits
  μ := unif _
  ν := .pure ()
  who s := if #s.2 ≤ 128 then s.2 else ∅
  late s := (if #s.2 ≤ 128 then s.2 else ∅).filter (· = lead C s.2)
  seeded _ := False
  list _ k := k
  N := 128
  few s := by split_ifs with h; exacts [h, Nat.zero_le _]
  among _ := filter_subset _ _

/-! ## A party's toss -/
/-- The messages of a toss: commit among the signers `S`, open on the view `k`, and read with the openings `r`. -/
inductive Toss | commit (sid : ℕ) (S : Finset ℕ) | reveal (sid : ℕ) (k : ℕ → Piece × Piece) | read (sid : ℕ) (r : ℕ → Piece)
/-- How far a party has come in the toss of a session. -/
inductive Stage | idle | joined | vowed (S : Finset ℕ) (c : Piece × Piece) | opened (S : Finset ℕ) (k : ℕ → Piece × Piece) | ended
/-- What a party asks the ledger: whether `S` are the signers of the session, whether it may open, and to enter the coin that it read. -/
inductive Keep | bind (sid : ℕ) (S : Finset ℕ) | opens (S : Finset ℕ) | enter (sid : ℕ) (S : Finset ℕ) (v : kit.Pub)
variable (Q : Caps) (C : Finset ℕ)
/-- A step shows a commitment, an opening, or nothing. -/
def toss (i : ℕ) : Toss → (ℕ → Stage) →
    Prog (Tosses.Call (plan C) ⊕ Keep) (Two (Tosses.Call.Ans (plan C)) fun _ => Prop) (Option (Piece × Piece ⊕ Piece) × (ℕ → Stage))
  | .commit sid S, st => match st sid with
    | .joined => if i ∈ S ∧ #S ≤ 128 then .ask (.inr (.bind sid S)) fun ok => if ok then
        .ask (.inl (.commit (sid, S) i)) fun c => pure (some (.inl c), update st sid (.vowed S c)) else pure (none, st)
      else pure (none, st)
    | _ => pure (none, st)
  | .reveal sid k, st => match st sid with
    | .vowed S c => if k i = c then .ask (.inr (.opens S)) fun ok => if ok then
        .ask (.inl (.reveal (sid, S) i k)) fun r => pure (some (.inr r), update st sid (.opened S k)) else pure (none, st)
      else pure (none, st)
    | _ => pure (none, st)
  | .read sid r, st => match st sid with
    | .opened S k => .ask (.inl (.read (sid, S) k r)) fun v => v.elim (pure (none, st)) fun v =>
        .ask (.inr (.enter sid S v.1)) fun _ => pure (none, update st sid .ended)
    | _ => pure (none, st)
/-- A party that notes its token has joined the session, and it joins once. -/
def joins (x : Command τ ⊕ In) (notes : List (Note τ)) (st : ℕ → Stage) : ℕ → Stage := match x with
  | .inl (.other (.coin sid _)) => if .token () ∈ notes ∧ st sid = .idle then update st sid .joined else st
  | _ => st
/-- The signers of each session, the number of tosses that are open, and the coins that the parties entered. -/
structure Ledger where (bound : ℕ → Option (Finset ℕ)) (opened : ℕ) (entered : ℕ → ℕ → Option kit.Pub)
/-- The ledger's answer to the honest party `i`. It adds a coin to the list `l` once all honest signers have entered it. -/
def keep (i : ℕ) : Keep → Ledger × List (ℕ × kit.Pub) → Prop × Ledger × List (ℕ × kit.Pub)
  | .bind sid S, (L, l) => if ∀ S' ∈ L.bound sid, S' = S then (True, { L with bound := update L.bound sid S }, l) else (False, L, l)
  | .opens S, (L, l) => if i ≠ lead C S then (True, L, l) else
      if L.opened < Q.blocks then (True, { L with opened := L.opened + 1 }, l) else (False, L, l)
  | .enter sid S v, (L, l) => let e := update L.entered sid (update (L.entered sid) i v)
      (True, { L with entered := e }, if l.lookup sid = none ∧ ∀ j ∈ S, j ∉ C → e sid j = some v then l ++ [(sid, v)] else l)

/-! ## The scheme -/
abbrev Hashes := Tosses.Call (plan C) ⊕ Oracle
abbrev Hashes.Ans : Hashes C → Type := Two (Tosses.Call.Ans (plan C)) Oracle.Answer
/-- A program on the oracles of `Scheme`. -/
def lift {α : Type} (p : Prog Oracle Oracle.Answer α) : Prog (Hashes C) (Hashes.Ans C) α := p.via fun z => .ask (.inr z) .ret
/-- The resource draws no coin. It shows the coins that the ledger has added. -/
@[reducible] def tossed : Scheme τ (Hashes C) (Hashes.Ans C) where
  In := In ⊕ Toss
  Out := (scheme Q).Out ⊕ Option (Piece × Piece ⊕ Piece)
  State := Machine × (ℕ → Stage)
  Shared := (scheme Q).Shared × Ledger
  Ask := (scheme Q).Ask ⊕ Keep
  Ans := Two (scheme Q).Ans fun _ => Prop
  setup := (fun r => (r.1, fun i => (r.2.1 i, fun _ => .idle), r.2.2, ⟨fun _ => none, 0, fun _ _ => none⟩)) <$> lift C (scheme Q).setup
  card _ i := i
  coins := .pure ()
  step i n x _ s :=
    let plain (y : Command τ ⊕ In) := (fun r => ((.inl r.1.1, r.1.2), r.2, joins y r.1.2 s.2)) <$>
      ((scheme Q).step i n y () s.1).via fun | .inl z => .ask (.inl (.inr z)) .ret | .inr y => .ask (.inr (.inl y)) .ret
    match x with
    | .inl c => plain (.inl c)
    | .inr (.inl y) => plain (.inr y)
    | .inr (.inr t) => (fun r => ((.inr r.1, []), s.1, r.2)) <$>
      (toss C i t s.2).via fun | .inl z => .ask (.inl (.inl z)) .ret | .inr y => .ask (.inr (.inr y)) .ret
  ideal bad caller
    | .inl (.inl (.coin sid)), z => pure (z.1.1.1.coins.lookup sid, z)
    | .inl y, (z, L) => (fun r => (r.1, r.2, L)) <$> lift C ((scheme Q).ideal bad caller y z)
    | .inr y, (((b, s), B), L) => pure <| if ∀ i ∈ caller, bad i then (False, ((b, s), B), L) else
      let r := keep Q C (caller.getD 0) y (L, b.coins); (r.1, (({ b with coins := r.2.2 }, s), B), r.2.1)
  verify pub key msg sig := lift C ((scheme Q).verify pub key msg sig)
/-- The chance of a forgery, in the notion of `forgery`, with `G` as one more random oracle. -/
def tossedForgery (A : Adversary (tossed Q C) (Forgery τ)) : ℝ := let M := capped (tossed Q C) Q
  (wins (Tosses.host true) (.init _) (aside Oracle.law (M.game C (M.unanswered 4) A))).toReal

/-! ## The reduction -/
/-- What it keeps: the parties' stages, the ledger with its coins, and the state of the ideal toss. -/
structure Sim where (stage : ℕ → ℕ → Stage) (kept : Ledger × List (ℕ × kit.Pub)) (z : Tosses.State (plan C))
abbrev Trusted := Prog (Move (scheme Q)) Move.Reply
/-- The ideal toss, whose value is the trusted coin. The reduction asks for it when the first honest signer opens. -/
def tossing (i : ℕ) : (x : Tosses.Call (plan C) ⊕ Keep) → (Ledger × List (ℕ × kit.Pub)) × Tosses.State (plan C) →
    Trusted Q (Two (Tosses.Call.Ans (plan C)) (fun _ => Prop) x × (Ledger × List (ℕ × kit.Pub)) × Tosses.State (plan C))
  | .inl (.reveal s j k), (L, z) => match z.vowed (s, j) with
    | some (c, none) => do
      let v ← call (Move.ideal (S := scheme Q) none (.inl (.coin s.1)))
      (fun r => (r.1, L, r.2)) <$> sample (Tosses.opening s j k c (v.join.getD (Classical.arbitrary _)) () z)
    | _ => (fun r => (r.1, L, r.2)) <$> sample (Tosses.host false (.reveal s j k) z)
  | .inl x, (L, z) => (fun r => (r.1, L, r.2)) <$> sample (Tosses.host false x z)
  | .inr y, (L, z) => pure ((keep Q C i y L).1, (keep Q C i y L).2, z)
/-- It plays `G`, the tosses and the ledger, holds back a name whose coin the ledger has not added, and passes all else on. -/
def simulate : (x : Move (tossed Q C)) → Sim C → Trusted Q (x.Reply × Sim C)
  | .oracle (.inr z), σ => (·, σ) <$> call (Move.oracle (S := scheme Q) z)
  | .oracle (.inl x), σ => (fun r => (r.1, { σ with z := r.2 })) <$> sample (Tosses.host false x σ.z)
  | .corrupt _, σ => pure (none, σ)
  | .step i n (.inl c), σ => (fun r => (r.map (Prod.map .inl id), { σ with
      stage := update σ.stage i (joins (.inl c) (r.elim [] (·.2)) (σ.stage i)) })) <$> call (Move.step (S := scheme Q) i n (.inl c))
  | .step i n (.inr (.inl y)), σ => (fun r => (r.map (Prod.map .inl id), σ)) <$> call (Move.step (S := scheme Q) i n (.inr y))
  | .step i _ (.inr (.inr t)), σ => if i ∈ C then pure (none, σ) else
      (fun r => (some (.inr r.1.1, []), ⟨update σ.stage i r.1.2, r.2.1, r.2.2⟩)) <$> (toss C i t (σ.stage i)).serve (tossing Q C i) (σ.kept, σ.z)
  | .ideal c (.inl (.inl (.name sid t N))), σ => if Prep.Tossed { Prep.empty with coins := σ.kept.2 } sid t then
      (·, σ) <$> call (Move.ideal (S := scheme Q) c (.inl (.name sid t N))) else pure (if ∀ i ∈ c, i ∈ C then some () else none, σ)
  | .ideal c (.inl (.inl (.coin sid))), σ => pure (if ∀ i ∈ c, i ∈ C then some (σ.kept.2.lookup sid) else none, σ)
  | .ideal c (.inl y), σ => (·, σ) <$> call (Move.ideal (S := scheme Q) c y)
  | .ideal c (.inr _), σ => pure (if ∀ i ∈ c, i ∈ C then some False else none, σ)
/-- The forger against the scheme with a trusted coin that the reduction makes of `A`. -/
def toTrusted (A : Adversary (tossed Q C) (Forgery τ)) : Adversary (scheme Q) (Forgery τ) := fun w =>
  Prod.fst <$> (A (w.1, fun i => (w.2 i).map (·, fun _ => .idle))).serve (simulate Q C)
    ⟨fun _ _ => .idle, (⟨fun _ => none, 0, fun _ _ => none⟩, []), .init _⟩

/-! ## The claims -/
/-- The adversary makes `q` calls of `G`, `n` calls of the other oracles and `M` other moves. It does not run the code of an honest
party's toss by itself. The counts hold on all branches of its draws. -/
def Plays (A : Adversary (tossed Q C) (Forgery τ)) (q n M : ℕ) : Prop := ∀ w,
  (A w).Calls (· matches .oracle (.inl (.G _))) q ∧ (A w).Calls (· matches .oracle (.inr _)) n ∧ (A w).Calls (!·.isOracle) M ∧
    (A w).Calls (fun x => x matches .oracle (.inl _) && !(x matches .oracle (.inl (.G _)))) 0
/-- Guessed openings, colliding or late fingerprints, and totals that were read before. -/
def guesses (q M : ℕ) : ℝ := 6 * (q + 130 * M) ^ 2 / 2 ^ 512
/-- **A forger on tossed coins gives one on trusted coins**, with no more calls and moves. -/
def ToTrusted : Prop := ∀ [Kit] Q C A q n M, Plays Q C A q n M → let B := toTrusted Q C A
  tossedForgery Q C A ≤ forgery Q C B + guesses q M ∧ (∀ w, Law.Calls Move.isOracle (B w) n) ∧ Sends Move.isOracle B M
/-- The claim of `Composed` on tossed coins. -/
def Secure (N : ℕ) (l : Loss) : Prop := ∀ Q C A α q n M, kit.m * Q.blocks ≤ N → Q.attempts ≤ 2 ^ 60 → Q.names = 1 → 1 < α → α ≤ 2 ^ 16 →
  Plays Q C A q n M → n + 510 * M ≤ 2 ^ 256 → let B := reduction Q C (toTrusted Q C A)
  tossedForgery Q C A ≤ bound l Q.resharings α (toLattices Q.signer B) + Q.extra n M + guesses q M ∧
  tossedForgery Q C A ≤ bound l Q.resharings α (toForgery Q.signer B + hashed n M / 2 ^ 512) + Q.extra n M + guesses q M
/-- **Blocks of 238 attempts on lines with tossed public signs**, at each of the two sets. -/
def Lines : Prop := (@Secure lines18 (2 ^ 60) ⟨1680, 1.040, 1 / 2 ^ 130⟩ ∧ @Secure lines18 (2 ^ 64) ⟨672, 1.216, 1 / 2 ^ 131⟩) ∧
  @Secure wide18 (2 ^ 60) ⟨1424, 1.071, 1 / 2 ^ 128⟩ ∧ @Secure wide18 (2 ^ 64) ⟨480, 1.339, 1 / 2 ^ 130⟩
/-- **The added term** stays below `2^-149` at `2^180` calls of `G` and `2^72` moves, and below `2^-135` at `2^180` calls and moves. -/
def Small : Prop := ∀ q M, (q ≤ 2 ^ 180 → M ≤ 2 ^ 72 → guesses q M ≤ 1 / 2 ^ 149) ∧ (q + M ≤ 2 ^ 180 → guesses q M ≤ 1 / 2 ^ 135)
/-- The figures of `Composed` on tossed coins. -/
def InNumbers (N : ℕ) (k p : ℝ) (E : ℕ) : Prop := ∀ Q C A q n M, Q.resharings ≤ 2 ^ 22 → kit.m * Q.blocks ≤ N → Q.attempts ≤ 2 ^ 60 →
  Q.names = 1 → Plays Q C A q n M → n + M ≤ 2 ^ 180 → let B := reduction Q C (toTrusted Q C A)
  tossedForgery Q C A ≤ k * (toLattices Q.signer B + 1 / 2 ^ 4000) ^ p + 1.05 / 2 ^ E + Q.extra n M + guesses q M ∧
  tossedForgery Q C A ≤ k * (toForgery Q.signer B + 1 / 2 ^ 300) ^ p + 1.05 / 2 ^ E + Q.extra n M + guesses q M
/-- **In numbers.** -/
def Figure : Prop := (@InNumbers lines18 (2 ^ 60) 1.06 0.9991 130 ∧ @InNumbers lines18 (2 ^ 64) 1.24 0.9982 131) ∧
  @InNumbers wide18 (2 ^ 60) 1.09 0.999 128 ∧ @InNumbers wide18 (2 ^ 64) 1.37 0.9976 130
end Block.Tossed
