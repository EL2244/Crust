import HelpedWhiteout.Statement.Sessions
import Common.Hops.Statement.Layers
/-! # The reductions and the bound

Each reduction runs the adversary once. `front` turns it into a caller of the honest parties' sessions: it runs the public steps, draws the
keys that corrupt parties hold, answers the protocol's hash on keys from oracles of its own, and adds the pads and masks that corrupt
parties know. The reductions to MLWE and SelfTargetMSIS run that caller against the simulator.

The adversary's calls of the oracles enter through `Common.Gains` alone, which classical adversaries meet with `Gains.counted` and quantum
ones, at their classical shadow, with `Gains.quantum` (`Statement.Quantum` says what the bound then means). Calls are counted, and work is not. The reductions draw exact Gaussians and compare
real numbers, and the one to MLWE keeps a distribution as its state (`Statement.Grid` has its form on integers). SelfTargetMSIS has the
standard's two calls of `H`. The statistical terms are those that this tree proves, and they are larger than the computed ones of proofs/whiteout-helped.md. -/
noncomputable section
namespace HelpedWhiteout
open Common Common.Hop Classical Finset Function
variable {G : Setting} {w : ℕ} {α : Type}

/-! ## From the game to the sessions -/
/-- The front's own oracles: digests of orders, the protocol's hash on a key, and the function of each pair. -/
inductive Side (G : Setting) | order (r : Order G) | keyed (k : Key) (x : Cell G) | cell (x : Cell G)
abbrev Side.Ans : Side G → Type | order _ => Dig | keyed _ x => x.Ans | cell x => x.Ans
def Side.law : (z : Side G) → PMF z.Ans | order _ => unif _ | keyed _ x => x.law | cell x => x.law
abbrev Outer (G : Setting) := Prog (Sessions.Call G ⊕ Side G) (Two Sessions.Call.Reply Side.Ans)
def session (x : Sessions.Call G) : Outer G x.Reply := call (Sum.inl x)
def side (z : Side G) : Outer G z.Ans := call (Sum.inr z)
/-- The answers to the calls of the public part, with the keys `key` and the list of tags that were sent. The hash on the true key of a pair
with a corrupt party is the function of that pair. A tag between honest parties passes only if it was sent. -/
def outer (key : Party G × Party G → Key) : (x : Hook G) → List (Word G) → Outer G (x.Ans × List (Word G))
  | .ask (.h y), s => (·, s) <$> session (.h y)
  | .ask (.com x sd), s => (·, s) <$> session (.com x sd)
  | .ask (.order r), s => (·, s) <$> side (.order r)
  | .ask (.keyed k x), s => (·, s) <$> if Known x.ends ∧ k = key x.ends then side (.cell x) else side (.keyed k x)
  | .lend j β k, s => do
    let o := (← session (.lend j β k)).getD 0
    pure ((o.1, o.2 - (← handsOut (fun x => side (.cell x)) (β.rid, k, j) (β.S ∩ G.C))), s)
  | .commit _ i β k, s => (·.getD 0, s) <$> session (.commit i β k)
  | .reveal _ i β rq, s => (·.getD 0, s) <$> session (.bind i β rq)
  | .answer _ i β rq sd, s => do
    let some (ct, c, z) := (← session (.answer i β rq.k sd)).join | pure (none, s)
    if G.Peak c then
      pure (some (c, z + (← handsIn (fun x => side (.cell x)) ((β.M \ β.S) ∩ G.C) (β.S ∩ G.C) i rq ct)), s)
    else pure (some (c, 0), s)
  | .tag x, s => (·, x :: s) <$> side (.cell (.word x))
  | .check x v, s => (fun u => (u = v ∧ (¬ Known (Cell.word x).ends → x ∈ s), s)) <$> side (.cell (.word x))
def outerLayer (G : Setting) (α : Type) : Layer (Input G) (Hook.Ans (G := G)) α (Sessions.Given G) (Sessions.Call.Reply (G := G)) α where
  σ := (Party G × Party G → Key) × List (Word G)
  Z := Side G
  V := Side.Ans
  ν := Side.law
  first i := (fun key => (⟨i.a, i.t, i.share, fun e => if Known e then key e else 0⟩, key, [])) <$> sample (unif _)
  host x s := (fun r => (r.1, s.1, r.2)) <$> outer s.1 x s.2
  last a _ := pure a
/-- The adversary as a caller of the sessions. -/
def front (𝒜 : Adversary G w) : Sessions.Caller G w := (outerLayer G _).run ((desk fun _ f _ => pure f).run 𝒜)
/-- The difference of `z` between two signatures with one `w₁`, with its image. -/
def twins (i : Input G) (f : Output w) (_ : Mem G) : Code G (Vec 5 Fq × Vec 6 Fq) := do
  let x := (← verified hashH (.of i.a i.t) f).2
  let d := ((List.finRange f.n ×ˢ List.finRange f.n).find? fun e => e.1 ≠ e.2 ∧ (x e.1).2.1 = (x e.2).2.1).elim 0
    fun e => (f.sig e.1).z - (f.sig e.2).z
  pure (d, -i.a.2.app d)
/-- **To MSIS.** It runs the game itself on the given matrix, with oracles of its own. -/
def toMsis (𝒜 : Adversary G w) (a : Rho × Mat) : World.rom.Prog (Vec 5 Fq × Vec 6 Fq) :=
  aside Point.law ((play (sample (dealer a)) real (fun d _ => pure d) ((desk twins).run 𝒜)).via fun z => call (Sum.inr z))

/-! ## The premises -/
/-- The group and the samplers: at most `f < T` corrupt parties, party numbers below `p`, images of 7 bits or more, a first width of 64 or
more, and distributions that are at most `1 + eS` times the exact Gaussians at each point. -/
structure Setting.Fit (G : Setting) (eS : ℝ) : Prop where
  few : #G.C ≤ G.f ∧ G.f < G.T ∧ G.N < G.p
  bits : 7 ≤ G.b ∧ 64 ≤ G.σ1 ∧ 0 ≤ eS
  key : RatioLe (.ofReal (1 + eS)) G.key (gauss₂ G.π1 G.π2)
  piece : RatioLe (.ofReal (1 + eS)) G.piece (gauss₂ G.σ1 G.σ2)
/-- The same, and the premises of the lattice part: the widths `a` that the budget leaves, and the distance `η` of an early image. -/
def Setting.Meets (G : Setting) (eS η a1 a2 : ℝ) : Prop :=
  G.Fit eS ∧ Nonces.Keeps G.row G.π1 G.π2 a1 a2 ∧ Nonces.Even G.row η

/-! ## The bound for the sessions -/
namespace Sessions
/-- The hash calls that the game and the reductions make themselves, for `n` calls of the sessions and `w` signatures. -/
def mine (G : Setting) (n w : ℕ) : ℕ := 4 * (G.N + 1) * (n + 1) + 7 * w
/-- The lattice terms. -/
def lattice (η a1 a2 : ℝ) (n : ℕ) (B : Caller G w) : ℝ :=
  Nonces.terms η a1 a2 n (World.rom.mlwe65 (toKey a1 a2 B)) (World.rom.stmsis65 (toSis B))
/-- All terms, given the lattice terms `x`. From the inside: set points, with `2^-500` for matrices on which a point is likely; the samplers;
hidden openings, pads that are functions of digests, digests met early; collisions of digests and equal openings. Fields in `X` stand
beside a root and vanish for classical callers. -/
def terms (G : Setting) (eS : ℝ) (n w : ℕ) (v : Gains) (x : ℝ) : ℝ :=
  let k := mine G n w; let μ : ℝ := n / 2 ^ 384
  let late := (1 + eS) ^ (n + 1) * (1 / 2 ^ 500 + (√(x + v.freshE 2 k n (1 / 2 ^ 487)) + v.freshX 2 k n (1 / 2 ^ 487)) ^ 2)
  v.collide 1 k (1 / 2 ^ 512) + n ^ 2 / 2 ^ 385 +
    (√(late + v.hideE 1 k μ + v.factor 1 k (2 ^ 512) + (k + 1) * n / 2 ^ 512) + v.hideX 1 k μ) ^ 2
/-- **The sessions are safe** against a caller with `n` calls beside its oracle calls, which gain no more than `v`. -/
def Bound : Prop := ∀ (G : Setting) eS η a1 a2, G.Meets eS η a1 a2 → ∀ (w n : ℕ) (B : Caller G w) (v : Gains),
  Sends Call.isAsk B n → v.Bounds Call.isAsk B → (game G w).chance B ≤ terms G eS n w v (lattice η a1 a2 n B)
end Sessions

/-! ## The bound for the game -/
/-- The calls of the sessions that `qS` moves make, with each move priced as the largest Deal. -/
def requests (G : Setting) (qS : ℕ) : ℕ := (G.most + 1) * qS
/-- MSIS, if two signatures may be output. -/
def twinTerm (𝒜 : Adversary G w) : ℝ := if 1 < w then World.rom.msis65 (toMsis 𝒜) else 0
/-- The terms of the game around those of the sessions `x`: collisions of `μ` and of the digests of orders, equal or foretold nonces, and
under the root guessed tags and hidden pair keys. -/
def terms (G : Setting) (qS w : ℕ) (v : Gains) (x : ℝ) : ℝ :=
  let k := 6 * (qS + 1) + 7 * w
  v.collide 1 k (1 / 2 ^ 512) + qS ^ 2 / 2 ^ 512 + (√(x + G.N * qS / 2 ^ 256 + v.hideE 1 k (1 / 2 ^ 256)) + v.hideX 1 k (1 / 2 ^ 256)) ^ 2
/-- **Unforgeability under gains,** for an adversary with `qS` moves beside its oracle calls. -/
def UnderGains : Prop := ∀ (G : Setting) eS η a1 a2, G.Meets eS η a1 a2 → ∀ (w qS : ℕ) (𝒜 : Adversary G w) (v : Gains),
  Sends Move.isAsk 𝒜 qS → v.Bounds Move.isAsk 𝒜 → let n := requests G qS
  odds 𝒜 Wins ≤ twinTerm 𝒜 +
    terms G qS w v (Sessions.terms G eS n w (v.under (max · 1) (qS + 1)) (Sessions.lattice η a1 a2 n (front 𝒜)))
/-- All hash calls of the adversary, the parties, the verifier and the reductions. -/
def hashes (G : Setting) (q qS w : ℕ) : ℕ := q + Sessions.mine G (requests G qS) w + 6 * (qS + 1)
/-- **Unforgeability** against a classical adversary with `q` oracle calls. -/
def Unforgeable : Prop := ∀ (G : Setting) eS η a1 a2, G.Meets eS η a1 a2 → ∀ (w q qS : ℕ) (𝒜 : Adversary G w),
  Sends Move.isAsk 𝒜 qS → (∀ i, Law.Calls Move.isAsk (𝒜 i) q) → let n := requests G qS; let Q : ℝ := hashes G q qS w
  odds 𝒜 Wins ≤ twinTerm 𝒜 + ((Q + G.N * qS) / 2 ^ 256 + 4 * Q ^ 2 / 2 ^ 512 + 2 * Q * n / 2 ^ 384) +
    (1 + eS) ^ (n + 1) * (1 / 2 ^ 500 + Q * n / 2 ^ 486 + Sessions.lattice η a1 a2 n (front 𝒜))
/-- **The game follows the machine.** A run ends in public states that `Book.Reach` reaches with all rules, except with the chance of the small
terms. So `Counts`, `Shares`, `Knows` and `Caught` of `Statement.Book` hold of the game. -/
def Follows : Prop := ∀ (G : Setting) (w qS : ℕ) (𝒜 : Adversary G w) (v : Gains), Sends Move.isAsk 𝒜 qS → v.Bounds Move.isAsk 𝒜 →
  odds 𝒜 (fun _ _ _ s => ¬ Book.Reach G.board Book.all s) ≤ terms G qS w v 0
/-- **An operator's rule is enough.** At `2 m > N + f + g`, each bound on `Wins` bounds the forgeries in all runs in which at most `g` honest disks are
set back, or in which at most `g` honest parties recover at any time and no old process deals. -/
def Operated : Prop := ∀ (G : Setting) (g w : ℕ) (𝒜 : Adversary G w), G.N + G.f + g < 2 * G.m →
  odds 𝒜 (fun f ok _ s => ok ∧ Injective f.sig ∧ (complete s f.msg).encard < f.n ∧
    (Book.Steady G.board s.log g ∨ Book.Recovers G.board s.log g)) ≤ odds 𝒜 Wins
/-- **The reductions' calls.** For a classical adversary the reductions to MLWE and SelfTargetMSIS call `H` a counted number of times and ask
for at most `n` early images and hints. The front and the simulator answer an oracle call with no draw and no change of state. -/
def Hosts : Prop := ∀ (G : Setting) (w : ℕ),
  (desk (G := G) (w := w) fun _ f _ => pure f).Profile Move.isAsk (· matches .ask _) id ∧
  (outerLayer G (Output w)).Profile (· matches .ask _) Sessions.Call.isAsk (max · 1) ∧
  (∀ (α : Type) E, (Sessions.simulator (G := G) (w := w) (α := α) E).Profile Sessions.Call.isAsk Sum.isLeft (max · 2)) ∧
  ∀ (q qS : ℕ) (𝒜 : Adversary G w), Sends Move.isAsk 𝒜 qS → (∀ i, Law.Calls Move.isAsk (𝒜 i) q) → ∀ a1 a2 a t,
    Law.Calls (fun _ => true) (Sessions.toKey a1 a2 (front 𝒜) a t) (hashes G q qS w) ∧
    Law.Calls (fun _ => true) (Sessions.toSis (front 𝒜) a t) (hashes G q qS w) ∧
    Law.Calls Sum.isRight (Sessions.player Sessions.won (front 𝒜) a.2 t) (requests G qS)
end HelpedWhiteout
