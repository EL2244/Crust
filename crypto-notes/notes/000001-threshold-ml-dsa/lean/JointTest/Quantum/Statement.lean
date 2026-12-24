import JointTest.Statement.Near
import Quantum.Lift.Statement.Gains
import Quantum.Lift.Statement.Lift

/-! # The game on attempts, for an adversary that calls the hash in superposition

The claims of `Statement/Core` and `Statement/Near` count the adversary's calls of the hash. Here the only premise on these calls is a
bound on its gains in the games on oracles (`Common.Gains`). A classical adversary meets it by its count, and a quantum one by its
queries and layers (`Met`). Two terms change: the price of fresh challenge inputs (`fresh`) and that of two messages with one `μ`
(`clash`). `Ends` of the core counts no call, so it holds for quantum adversaries as it stands.

The adversary's calls on attempts are classical, and only the hash is called in superposition. In all else the model and the remarks on
cost are those of the core. `Played` gives the chance in the game by Born's rule. `Solvers` names the circuits of the key-only forger and of
the solvers for the decision problem, MLWE and SelfTargetMSIS, which keep the adversary's queries and layers. `Assembled` joins these parts.

**Limits.**
* No claim on Glaze or Pingo follows from this file alone. `Player` holds no private oracle, and a design reaches `Met`, `Played` and `Assembled` only by
  pointwise code around its adversary (`Quantum.Serve`). Glaze's classical simulator is not such code, since it fills a table at the calls of its own oracles
  and reads pads from it. Glaze's step goes by a layer with private oracles (`Quantum.Lift`), and it uses `Forges` and `Fails` by gains. It stands in
  `Glaze/Game/Quantum`. No claim here carries gains or circuits across `Redraws`.
* The ends are not the published problems. SelfTargetMSIS has two calls of `H`. The step to the form with one oracle costs a strong quantum PRP and
  `4 q` queries with private cells, or `44 q` with none (`Quantum.Cells.oneOracleAlone`). It is void from `2¹²⁷` queries on (`Quantum/Lift/Statement/Ladder`),
  and with no cells near `2¹⁰⁷` at full depth.
  MLWE is at the distribution of the draw, and stands beside a random oracle, which its solver calls in superposition (`Quantum/Lift/Statement/Lattices`).
  The step to MLWE with no oracle costs two terms against a quantum PRF (`Quantum.Borrow.plain`).
* Gates, time and memory are not counted. Each query is compared with the written points, of which `Test.fake` makes 64 for an attempt. This asks
  for a memory that is read in superposition, or for a scan. At `2⁷²` attempts and `2¹⁶` rounds of the loop a solver holds `2⁷⁸` written points
  and keeps its quantum state across some `2⁹⁴` classical calls of its own. At the `2¹⁸` rounds of `Sizes` these pass `2⁹⁶`.
  A scan at each of `2¹²⁸` queries makes `2²⁰⁶` comparisons.
* The figures of `Sizes` are no level of security, since the key-only term leads. -/
noncomputable section
namespace JointTest.Quantum
open Common Common.KeyOnly Classical _root_.Quantum
open scoped ENNReal
variable {T : Test} {α β J : Type}

/-- The adversary gains at most `v` from its calls of the hash, and makes at most `m` calls of the game. -/
def Gained (A : T.Player α) (v : Gains) (m : ℕ) : Prop := v.Bounds Sum.isLeft A ∧ Sends Sum.isLeft A m
/-- What one step of the signer or of the simulator asks for at most: values of the hash at commitment hashes, and attempts. An attempt
costs the game up to 66 calls of the hash. -/
def own (N : Test.Counts) : ℕ := 64 * (N.L + 1) + 1
/-- The price of fresh challenge inputs. A step in root form with the terms `x` and `e` costs at most `e + 2 x + x²`. -/
def fresh (v : Gains) (n : Figures) (N : Test.Counts) (m : ℕ) : ℝ :=
  let c := (66 * own N + 7) * (m + 2); let ε := n.k / 2 ^ 6000; let x := |v.freshX 1 c N.a ε|
  max (v.freshE 1 c N.a ε) 0 + 2 * x + x ^ 2
/-- The price of two messages with one `μ`. It stands beside the key-only term, inside the factors and the power. -/
def clash (v : Gains) (N : Test.Counts) (m : ℕ) : ℝ := max (v.collide 1 (m * (4 * own N) + 3) (1 / 2 ^ 512)) 0 + 1 / 2 ^ 512

/-- **Forgery reduces to key-only forgery.** The letters are those of `ForgesNear`. At `t = T.tilted` and `s = 0` it has the form of
`JointTest.Forges`. -/
def Forges : Prop := ∀ (T : Test) (t : T.Team → T.Entries → Chal → PMF (T.Toss × ℤ)) (s : ℝ) (good : T.Known → Key → Prop)
  (n : Figures) (N : Test.Counts) (deal : PMF (T.Known × Pair)) (pass : T.Known × Pair → Prop) (R : ℝ)
  (A : T.Player (Bytes × Sig)) (v : Gains) (m : ℕ), Test.Meets { T with tilted := t } good n → 0 ≤ s →
  (∀ B e c, Fit c → statDist (t B e c) (T.tilted B e c) ≤ s) → 0 < N.L →
  (deal.toOuterMeasure {d | pass d}).toReal * R = 1 → Gained A v m →
  T.forgery N (given deal pass) A ≤ spoilt (given deal pass) good + fresh v n N m + N.a * n.k ^ n.h * n.tail +
    (n.Z * n.k ^ n.h) ^ N.a * n.M ^ (N.s / n.α) * (loopFactor n N.L ^ N.a * R *
      (keyOnly (deal.map fun d => (T.seen d.1, d.2)) (T.forger N A) + N.a * s + clash v N m)) ^ (1 - 1 / n.α)
/-- **Failure at the pick.** The letters are those of `FailsAtPick`. -/
def Fails : Prop := ∀ (T : Test) (good : T.Known → Key → Prop) (n : Figures) (N : Test.Counts) (deal : PMF (T.Known × Pair))
  (α : Type) (A : T.Player α) (v : Gains) (m : ℕ) (ε : ℝ), T.Meets good n → Gained A v m → 0 ≤ ε →
  (∀ κ k, good κ k → ∀ A, ∃ φ : T.Twist → Chal → ℝ≥0∞, ∀ c, Fit c →
    (∀ tw w, T.failing κ k A (T.watched A) tw c w ≤ .ofReal n.k * inside w * φ tw c) ∧
    mean (T.toss A) (fun ω => φ (T.twist A ω) c) ≤ .ofReal ε) →
  T.reaches N deal (·.FailedAtPick) A ≤ spoilt deal good + fresh v n N m + N.a * n.k ^ 2 * ε

/-! ## Quantum adversaries -/
open Function
/-- An adversary with registers and layers of queries, which gets the open values. -/
abbrev Player (T : Test) (α : Type) := Attacker T.Open (Bytes ⊕ T.Call) (Two (fun _ => Out) T.Reply) α
/-- **Who meets the premise**: an adversary with `q` queries in `d` layers and `h` classical calls of the hash, and a classical one with `q`
calls. Each classical adversary is also a quantum one with no query. -/
def Met : Prop := ∀ (T : Test) (α : Type) (m : ℕ),
  (∀ (A : Player T α) q d h, A.Caps Sum.isLeft 1 q d h → Sends Sum.isLeft A.shadow m → Gained A.shadow (sharp q d h) m) ∧
  ∀ (A : T.Player α) q, A.Calls q m → Gained A (.counted q) m ∧
    ∃ B : Player T α, B.shadow = A ∧ B.Caps Sum.isLeft 1 0 0 q ∧ Sends Sum.isLeft B.shadow m
/-- The game as code around the adversary, which ends with `last` on the result, the key, the last state and the steered messages. -/
def game (T : Test) (N : Test.Counts) (deal : PMF (T.Known × Pair))
    (last : α × Key × ((ℕ → Option T.Slot) × ℕ) × List Bytes → P Prop) : 
    Code T.Open (Two (fun _ : Bytes => Out) T.Reply) α Unit (fun _ : Bytes => Out) Prop where
  σ := (T.Known × Key) × ((ℕ → Option T.Slot) × ℕ) × List Bytes
  first _ := do
    let a ← sample (Common.unif (Rho × Mat)); let d ← sample deal
    pure (T.seen d.1, (d.1, a, d.2), (fun _ => none, 0), [])
  host x s := (fun r => (r.1, s.1, r.2)) <$> hostAll (T.signer s.1.1 (T.seen s.1.1) N (pure s.1.2)) ⟨N.a, 64, 0⟩ s.1.2 x s.2
  last r s := last (r, s.1.2, s.2)
/-- **The chance of the shadow is the chance by Born's rule.** The game answers a call of the hash by that one call. So on tables that are
drawn whole, each chance in the game, that of a forgery among them, is the weight of the branches of the quantum run on which the event holds. -/
def Played : Prop := ∀ (T : Test) N deal (α : Type) (last : α × Key × ((ℕ → Option T.Slot) × ℕ) × List Bytes → P Prop),
  (∀ A, T.play N deal A >>= last = (game T N deal last).run A ()) ∧ Tabled World.rom.env (fun _ => true) ∧
  ∀ (A : Player T α) q d h (M : Mixture World.rom.env fun _ => true), A.Caps Sum.isLeft 1 q d h →
    Pr (T.play N deal A.shadow >>= last) = (∫⁻ ω, ∑' s, (M.part ω).start s * ((A.inside (game T N deal last)).tree ()).form
      (M.part ω).answer (value (M.part ω).answer) (fun r => if r.1 then 1 else 0) A.start s ∂M.μ).toReal
/-- A solver draws the open values and a public key from its own input, runs the key-only forger on them, and ends with `last`. -/
def solver (N : Test.Counts) (pre : J → PMF (T.Open × Public)) (last : Bytes × Sig → Public → P β) (A : T.Player (Bytes × Sig)) (j : J) :
    P β := do let y ← sample (pre j); last (← T.forger N A y.1 y.2) y.2
/-- The same solver as code around the adversary. -/
def solverCode (N : Test.Counts) (pre : J → PMF (T.Open × Public)) (last : Bytes × Sig → Public → P β) :
    Code T.Open (Two (fun _ : Bytes => Out) T.Reply) (Bytes × Sig) J (fun _ : Bytes => Out) β where
  σ := (T.Open × Public) × ((ℕ → Option T.Plan) × ℕ) × List Bytes × Table
  first j := (fun y => (y.1, y, (fun _ => none, 0), [], fun _ => none)) <$> sample (pre j)
  host x s := (fun r => (r.1, s.1, r.2)) <$> simHost (T.bare s.1.1 N) s.1.2 x s.2
  last r s := last r s.1.2
/-- First steps: draw the open values, and keep the challenge as the key or add the image of the known vector to it. -/
def firstKnown (known : PMF J) (k : Public) : PMF (J × Public) := known.map (·, k)
def firstMoved (known : PMF J) (u : J → Pair) (k : Public) : PMF (J × Public) := known.map fun κ => (κ, k.1, k.2 + image k.1.2 (u κ))
/-- Last steps: give the forgery, verify it, or read `μ`, `w₁` and `z` off it. -/
def lastPair (r : Bytes × Sig) (_ : Public) : P (Bytes × Sig) := pure r
def lastCheck (r : Bytes × Sig) (k : Public) : P Prop := accepts call 55 k.pk r.1 r.2
def lastTarget (r : Bytes × Sig) (k : Public) : P World.Target := (fun x => (x.1, x.2.1, r.2.z)) <$> recompute call k.pk r.1 r.2
/-- **The solvers are quantum programs with the adversary's queries and layers.** The code answers a call of the hash by one call or by a
written value, and makes at most `e` calls of its own before the last step. If each slot of the adversary adds one answer or a known value, so does
each slot of the circuit. The same holds for routines of one call, which `Met` and `Played` admit. This part holds for all first and last steps,
so it says something on cost only for the named ones. The named last steps make 0, 4 and 3 calls. The last four lines say that the forger,
the distinguisher, the solver for SelfTargetMSIS and the distinguisher for MLWE of `Ends` have this form, up to the place of a draw. -/
def Solvers : Prop := ∀ (T : Test) (N : Test.Counts), let all (_ : Bytes) := true; let e := (own N + 1) * N.a
  (∀ (J β : Type) (pre : J → PMF (T.Open × Public)) (last : Bytes × Sig → Public → P β), let c := solverCode N pre last
    (∀ A j, solver N pre last A j = c.run A j) ∧
    (∀ (V : Type) (enc : ∀ x, Two (fun _ => Out) T.Reply x → V), Forwards Sum.isLeft all enc (fun x => enc (.inl x)) c.host) ∧
    (∀ (A : T.Player (Bytes × Sig)) j, Law.Spends all (c.first j) 0 fun y _ => Law.Own Sum.isLeft all c.host (A y.1) y.2 e) ∧
    ∀ (A : Player T (Bytes × Sig)) q d h n, (∀ r k, Law.Calls all (last r k) n) →
      let Kept ok := (A.inside c).Within all ok q d (e + h + n) ∧ ∀ j, Same (c.run A.shadow j) ((A.inside c).shadow j)
      (∀ enc, A.Meets Sum.isLeft (Known Sum.isLeft enc) q d h → Kept (Known all fun x => enc (.inl x))) ∧
      (A.Caps Sum.isLeft 1 q d h → Kept (Law.Plain all · 1))) ∧
  (∀ r k, Law.Calls all (lastPair r k) 0 ∧ Law.Calls all (lastCheck r k) 4 ∧ Law.Calls all (lastTarget r k) 3) ∧
  ∀ A : T.Player (Bytes × Sig), let B := T.forger N A
    (∀ o k, Same (B o k) (solver N .pure lastPair A (o, k))) ∧
    (∀ o a t, Same (accepting B o a t) (solver N .pure lastCheck A (o, a, t))) ∧
    (∀ known a t, Same (solving known B a t) (solver N (firstKnown known) lastTarget A (a, t))) ∧
    ∀ known u a t, Same (do let κ ← sample known; accepting B κ a (t + image a.2 (u κ))) (solver N (firstMoved known u) lastCheck A (a, t))
/-- **The parts joined.** For a quantum adversary, the bound of `Forges` holds at the advantages of named circuits. `B₀` is the key-only forger, `B₁`
the distinguisher for the decision problem, which is no named problem, and `B₂` the solver for SelfTargetMSIS. If the key is a draw from `χ` plus a known
vector, the distinguisher `B₃` for MLWE at `χ` takes the place of `B₁`. `Played` reads the left side by Born's rule. `Quantum.Born` reads the runs of `B₁` and
`B₃`. For `B₀` and `B₂` a verifier calls the hash after the circuit, so `Quantum.Around` is needed too. `Counted` gives routines of one call, and counts
classical calls on live branches. An adversary of the usual model keeps `q` and `d` by `Solvers` with `Quantum.Trims` and `Quantum.Pads`, and any other pays
`2 q` queries in `2 d` layers (`Quantum.Unrolls`). -/
def Assembled : Prop := ∀ (T : Test) (t : T.Team → T.Entries → Chal → PMF (T.Toss × ℤ)) (s : ℝ) (good : T.Known → Key → Prop)
  (n : Figures) (N : Test.Counts) (deal : PMF (T.Known × Pair)) (pass : T.Known × Pair → Prop) (R : ℝ)
  (A : Player T (Bytes × Sig)) (q d h m : ℕ), Test.Meets { T with tilted := t } good n → 0 ≤ s →
  (∀ B e c, Fit c → statDist (t B e c) (T.tilted B e c) ≤ s) → 0 < N.L →
  (deal.toOuterMeasure {x | pass x}).toReal * R = 1 → A.Caps Sum.isLeft 1 q d h → Sends Sum.isLeft A.shadow m →
  let v := sharp q d h; let shown := deal.map fun x => (T.seen x.1, x.2); let all (_ : Bytes) := true
  let Bounded (x : ℝ) := T.forgery N (given deal pass) A.shadow ≤ spoilt (given deal pass) good + fresh v n N m + N.a * n.k ^ n.h * n.tail +
    (n.Z * n.k ^ n.h) ^ N.a * n.M ^ (N.s / n.α) * (loopFactor n N.L ^ N.a * R * (x + N.a * s + clash v N m)) ^ (1 - 1 / n.α)
  let Counted {J β : Type} (B : Attacker J Bytes (fun _ => Out) β) (e : ℕ) := B.Within all (Law.Plain all · 1) q d ((own N + 1) * N.a + h + e)
  let B₀ := A.inside (solverCode N .pure lastPair); let B₁ := A.inside (solverCode N .pure lastCheck)
  let B₂ := A.inside (solverCode N (firstKnown (shown.map (·.1))) lastTarget); let p := World.rom.stmsis65 (curry B₂.shadow)
  (Counted B₀ 0 ∧ Counted B₁ 4 ∧ Counted B₂ 3) ∧ Bounded (keyOnly shown (curry B₀.shadow)) ∧
  Bounded (decides shown (fun o a t => B₁.shadow (o, a, t)) + p) ∧
  ∀ (known : PMF T.Open) (χ : PMF Pair) (u : T.Open → Pair), shown = (do let κ ← known; pure (κ, (← χ) + u κ)) →
    let B₃ := A.inside (solverCode N (firstMoved known u) lastCheck)
    Counted B₃ 4 ∧ Bounded (World.rom.mlwe χ (curry B₃.shadow) + p)
/-- **The two terms in numbers**, for `2¹²⁸` queries, `2⁹⁶` classical calls, `2⁸⁰` calls of the game, `2⁷²` attempts and `2¹⁸` rounds of the loop. They
are no level of security. The second term stands inside the factors and the power of `Forges`, beside the key-only term, which leads. By estimate, a
generic search among the `2²²⁵` challenges has a chance near `2⁻³³` in `2⁶⁴` layers, and at full depth it succeeds near `2¹¹³` queries. -/
def Sizes : Prop := ∀ (n : Figures) (N : Test.Counts) (q d h m : ℕ), 0 ≤ n.k → n.k ≤ 2 → N.a ≤ 2 ^ 72 → N.L ≤ 2 ^ 18 → q ≤ 2 ^ 128 →
  d ≤ q → h ≤ 2 ^ 96 → m ≤ 2 ^ 80 → fresh (sharp q d h) n N m ≤ 1 / 2 ^ 2890 ∧ clash (sharp q d h) N m ≤ 1 / 2 ^ 124 ∧
    (d ≤ 2 ^ 64 → clash (sharp q d h) N m ≤ 1 / 2 ^ 186)

end JointTest.Quantum
