import Ml87.ShortLived.Statement.Bound
-- A copy of `ShortLived.Statement.Answered` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # One honest signer: sessions count once asked for, or deciding

The game of `ShortLived.Statement.Game` counts every session that was opened on the message. Here a session counts only once its
response was asked for, or once its charge decided whether another slot was answered. The adversary wins with more distinct
points than sessions that count, so a session that was opened and left gives it no signature unless its charge decided. The
adversary can force that by leaving slots unopened, and it happens unforced once a load is within `worst` of the budget. A party
that charges each left session at `worst`, as Nilas's does, never meets it. A request that is refused at the budget counts too.

Among more points than counted sessions, one is the point of no counted session. It is the point of no session at all, or,
unless two sessions have one point, of one session `i` that was left. `skip i` plays that session itself with a real nonce, so
that its point is not set, and the chain of `ShortLived.Statement.Bound` then runs with the test that some signature lies at a
point that was not set. The guess of `i` puts both lattice terms `cap + 1` times into the bound. `toKey` draws exact
continuous Gaussians, and no count of steps or of finite precision covers it.
SelfTargetMSIS has the verifier's two calls of `H`, and each term pays the step to its published form apart, which `Ml87.Glaze.published` gives for classical solvers and no claim joins here. -/
noncomputable section
namespace ShortLived.Answered
open Common Common.Ladder ShortLived Classical Finset Function
variable (S : Signer)

/-! ## The game -/
/-- The load of the slots up to `k` fits the budget. -/
def Passes (ss : ℕ → Option Session) (k : ℕ) : Prop := ∀ j, load ss k j ≤ S.B * 2 ^ 32
/-- The slots that count after a move. A request for the response of an opened slot `k` adds `k`, and each earlier slot without
whose own charge (with `worst` in its place) the request would have had the other outcome. -/
def counted : Move S.X S.Off → (ℕ → Option Session) → Finset ℕ → Finset ℕ
  | .answer k, ss, D => if ss k = none then D else
      insert k (D ∪ (range k).filter fun i => ¬ (Passes S ss k ↔ Passes S (update ss i none) k))
  | _, _, D => D
/-- The signer's steps, with the slots that count. -/
def step (a : Rho × Mat) (x : Move S.X S.Off) (t : State S × Finset ℕ) : Prg (x.Reply × State S × Finset ℕ) :=
  (fun r => (r.1, r.2, counted S x t.1.sessions t.2)) <$> ShortLived.step S a x t.1
/-- The sessions of the slots in `D`. -/
def within (D : Finset ℕ) (ss : ℕ → Option Session) : ℕ → Option Session := fun k => if k ∈ D then ss k else none
/-- The game: the test of `ShortLived.game` on the sessions that count. -/
def game (𝒜 : Adversary S) : Prg Prop := do
  let a ← sample (unif (Rho × Mat)); let s ← sample S.share
  let r ← (𝒜 a).serve (step S a) (⟨s, none, 0, fun _ => none⟩, ∅)
  winsWith S call a r.1 r.2.1.t (within r.2.2 r.2.1.sessions)
def chance (𝒜 : Adversary S) : ℝ := Pr (game S 𝒜)
/-- The win is wider than that of `ShortLived.game`. -/
def Covers : Prop := ∀ (S : Signer) (𝒜 : Adversary S), ShortLived.chance S 𝒜 ≤ chance S 𝒜

/-! ## The reductions -/
variable {S}
/-- Plays slot `i` itself, and passes all other moves on. It keeps whether the key is fixed and whether slot `i` is open. -/
def skipStep (i : ℕ) (a : Rho × Mat) :
    (x : Move S.X S.Off) → Bool × Bool → Prog (Move S.X S.Off) Move.Reply (x.Reply × Bool × Bool)
  | .hash x, t => (·, t) <$> call (Move.hash x)
  | .key r o, t => (fun y => (y, t.1 || y.isSome, t.2)) <$> call (Move.key r o)
  | .open k msg g o, t => if k ≠ i then (·, t) <$> call (Move.open k msg g o)
      else if t.1 = true ∧ t.2 = false ∧ i < S.cap then do
        let y ← sample S.nonce
        pure (some (S.form (image a.2 (rotP g y))), t.1, true)
      else pure (none, t)
  | .answer k, t => if k ≠ i then (·, t) <$> call (Move.answer k) else pure (none, t)
/-- **The guess** that session `i` is left and holds the point of a signature. At `i = cap` it changes nothing. -/
def skip (i : ℕ) (𝒜 : Adversary S) : Adversary S := fun a => (·.1) <$> (𝒜 a).serve (skipStep i a) (false, false)
/-- All signatures pass under the key, and one lies at a point that the table does not hold. -/
def unsetWith (table : Bytes → Option Out) (a : Rho × Mat) (out : Bytes × List Sig) : Option (Vec 8 Fq) → Prg Prop
  | none => pure False
  | some t => do
    let pk := PK.of a t
    let ok ← out.2.mapM (accepts (look table) 75 pk out.1)
    let ws ← points (look table) pk out.1 out.2
    let mu ← digest (look table) pk out.1
    pure ((∀ b ∈ ok, b) ∧ ∃ w ∈ ws, table (mu ++ w1Encode w) = none)
/-- **The MLWE reduction**: `ShortLived.toKey` with that test. -/
def toKey (W : Widths) (𝒜 : Adversary S) : World.rom.Distinguisher (Vec 8 Fq) := fun a b => do
  let (outs, cs) ← ahead S
  let cs' := kept S cs
  let (ν, hs) ← sample (copied W S.B fun k : Fin S.cap => cs' k)
  let t := b + image a.2 ν
  let p : Fixed := ⟨fun o => (t + o, t), outs, cs, cs', fun k => if h : k < S.cap then hs ⟨k, h⟩ else 0⟩
  let r ← (𝒜 a).serve (simStep S a p) .empty
  unsetWith r.2.table a r.1 (r.2.t.map (·.1))

/-! ## The bound -/
variable (S) (W : Widths) (eS μ : ℝ)
/-- MLWE and SelfTargetMSIS for the guess `i`, with the factors of `ShortLived.Bound`. -/
def latticeAt (i : ℕ) (𝒜 : Adversary S) : ℝ :=
  keyFactor S W eS * World.rom.mlwe87 (toKey W (skip i 𝒜)) + endFactor S W eS * World.rom.stmsis87 (toSis W (skip i 𝒜))
/-- Two sessions with one point, and for each guess the term `set` for the points that the proof sets and the lattice terms. -/
def side (set : ℝ) (𝒜 : Adversary S) : ℝ := S.cap ^ 2 * μ + ∑ i ∈ range (S.cap + 1), (set + latticeAt S W eS i 𝒜)
/-- **The bound**, against an adversary with at most `q` calls of `H` and at most `w` signatures in its output. -/
def Bound : Prop := ∀ (S : Signer) (W : Widths) (eS μ : ℝ), S.Fit W eS μ → ∀ (𝒜 : Adversary S) (q w : ℕ),
  (∀ a, (𝒜 a).Calls Move.isHash q) → (∀ a, Leaves (fun r => r.2.length ≤ w) (𝒜 a)) →
  chance S 𝒜 ≤ side S W eS μ (S.cap * (q + 4 * S.cap + 8 * w + 6) * μ) 𝒜
/-- **The bound under the rules on oracles.** -/
def BoundRules : Prop := ∀ (S : Signer) (W : Widths) (eS μ : ℝ), S.Fit W eS μ → ∀ (𝒜 : Adversary S) (w : ℕ) (v : Rules),
  (∀ a, Leaves (fun r => r.2.length ≤ w) (𝒜 a)) → v.Bounds Move.isHash 𝒜 →
  chance S 𝒜 ≤ side S W eS μ (v.set 1 (4 * S.cap + 8 * w + 6) S.cap (S.cap * μ)) 𝒜
end ShortLived.Answered
