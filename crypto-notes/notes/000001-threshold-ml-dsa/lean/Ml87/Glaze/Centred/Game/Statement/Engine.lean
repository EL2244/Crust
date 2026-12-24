import Ml87.Glaze.Centred.Game.Statement.Whole
import Ml87.Glaze.MoulinUnaided.Statement.EngineDrawn
-- A copy of `Glaze.Centred.Game.Statement.Engine` at the constants of ML-DSA-87.
/-! # Glaze with its coins from the lattice engine

Section 7 of specs/glaze.md (*The coins on the engine*) and lemmas L, U, C and 6 of the proof. Honest parties run the code of unaided
Moulin's engine on the layout and program below. When the first honest member `i₀` of a session passes the final check, the shares of all
honest members are stored under a name, and each member takes its own as the coins of that pool. All else is `scheme₃`, or any protocol over its
ideal coins (`Above`). The adversary is
the coordinator and the network of both halves. It is classical, and corruption is static.

*Ideal:* the channels, echoes, tosses and reference string of the engine, as in `MoulinUnaided/Statement/Engine`, with one uniform escrow matrix for
each party from the start. So the terms of lemma F for channels and pair keys are in no claim here, while its term for trapdoors is
(`Statement/EngineWire` has real messages). The network names each pool, and a name serves once, where the specification hashes the last
digest. What `Statement/Whole` lists stays ideal too, but for the coins.
*More than the protocol gives:* a session needs no approval, parties run the first rounds of a refused request, and the adversary names a
share of each coin for the coordinator too.
*The task:* the engine's tasks have no field for a name. A pool is a batch whose number codes the count of blocks, the row and the steering name, which the specification hashes into the name of the task. The program does not read the
batch's count of attempts, so each count that the engine takes (a multiple of 4 up to 32) stands for the 0 of the specification.
*Left out:* other keys beside this one, and the name of the key on coins. Coins name their set and their order, whose row fixes chain and far. The number of a
batch codes no file, so over `scheme₃` only orders with an empty file make a pool here. `Centred/Statement/Dealt` and `Joined` have parties that hold files.
`Witness/Engine` shows a consistent account for each pool. It also shows a relayed session that stores shares of true coins, and
`Witness/EngineSigns` an honest run that signs. No rate is shown.
*The engine's terms:* for `r` runs of single parties and `h` honest parties, `32 N + 2 r (h + 3)` advantages against ring-LWE and module-LWE of the
engine, tails of `2⁻¹³⁵` a run and the exponent `-75.77`. The proof in proofs/glaze.md counts `32 (T - 1) + r (2 (N - T + 1) + 5)`, `2⁻³⁰⁰` and `-75.78`.
*Work* is not counted. The engine's solvers run the parties' code and the written draw `draw`. Each draws a key that passes the dealer's check, in
about `n.R` deals, where that proof pays the factor `R`, so these terms say little for a dealer that seldom passes. The solvers in `Secure` run the
engine's simulator for up to `r` runs. The translator tests `Consistent`, which is a finite computation on the accounts of that simulator alone. -/
noncomputable section
namespace Glaze.Game.OnEngine
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open Moulin (Fp)
open Moulin.Engine (Cell Results Layout Task Setup Account Secrets Crs prior honest)
open MoulinUnaided.Engine (Rest Consistent honestPart)

/-- The engine's formulas, its cells of ciphertexts and its list of tosses. -/
abbrev Form := Moulin.Engine.Form
abbrev Spot := Moulin.Engine.Spot
abbrev Tossed := Moulin.Engine.Tossed

/-! ## The layout -/
/-- The kinds of group: a stack of MAC rows, and four kinds for signs. -/
inductive Kind | row | one | pair | base | five
def Kind.all : List Kind := [row, one, pair, base, five]
/-- The ciphertexts of a group, its pairs by offset, and the units of an attempt for a chain of `n` bits. -/
def Kind.width : Kind → ℕ | row | five => 6 | one | pair => 2 | base => 4
def Kind.pairs : Kind → List (ℕ × ℕ)
  | row => (List.range 9).map fun g => (g % 3, 3 + g / 3)
  | one => [(0, 0), (0, 1)]
  | pair => [(0, 0), (1, 1), (0, 1)]
  | base => [(0, 0), (1, 1), (2, 2), (0, 1), (0, 2), (1, 2), (2, 3)]
  | five => [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5)]
def Kind.units (n : ℕ) : Kind → ℕ | row => 2 | one => n - 1 | pair | base => 1 | five => 3
/-- A sign of an attempt: bit `i` of the chain, or bit `i` of `J` from the lowest. -/
inductive Sign | bit (i : ℕ) | index (i : ℕ)
def signs (n : ℕ) : List Sign := (List.range n).map .bit ++ (List.range 7).map .index
/-- A fresh value of an attempt: the source of a sign, one of its twins, a part of the first or the later key, or a mask of the row. -/
inductive Fresh | source (s : Sign) | twin (s : Sign) (j : ℕ) | key (later : Bool) (l : ℕ) | mask (v : ℕ)
open Sign Fresh
/-- Kind, unit within the attempt and offset within the group. -/
def Sign.unit (n : ℕ) : Sign → Kind × ℕ × ℕ
  | bit i => if i + 2 < n then (.one, i, 0) else (.pair, 0, i + 2 - n)
  | index i => if i < 3 then (.base, 0, i) else if i = 3 then (.one, n - 2, 0) else (.five, i - 4, 0)
def Fresh.unit (n : ℕ) : Fresh → Kind × ℕ × ℕ
  | source s => s.unit n
  | twin s j => ((s.unit n).1, (s.unit n).2.1, if s = index 2 then 3 else 1 + j)
  | key later l => (.row, later.toNat, l)
  | mask v => (.row, v / 3, 3 + v % 3)
/-- What a request fixes beside the signer set: the length of the chain, the attempts and far. -/
structure Request where (n A : ℕ) (far : Fp)
namespace Request
variable (r : Request)
def groups (κ : Kind) : ℕ := (κ.units r.n * r.A + 16383) / 16384
/-- The ciphertexts of the kinds in a list. -/
def span (l : List Kind) : ℕ := (l.map fun κ => r.groups κ * κ.width).sum
/-- The first ciphertext of group `g` of a kind. -/
def first (κ : Kind) (g : ℕ) : ℕ := r.span (Kind.all.takeWhile (· ≠ κ)) + g * κ.width
def pairs : List (ℕ × ℕ) := Kind.all.flatMap fun κ => (List.range (r.groups κ)).flatMap fun g =>
  κ.pairs.map fun p => (r.first κ g + p.1, r.first κ g + p.2)
/-- Ciphertext and slot of a value of attempt `k`. -/
def place (k : ℕ) (x : Fresh) : ℕ × ℕ :=
  let (κ, u, off) := x.unit r.n; let i := k * κ.units r.n + u; (r.first κ (i / 16384) + off, i % 16384)
def spot (k : ℕ) (x : Fresh) : Spot := (.ofNat _ (r.place k x).1, .ofNat _ (r.place k x).2)
/-- The cell of the product of two values. -/
def product (k : ℕ) (x y : Fresh) : Fin 192 × Cell := (.ofNat _ (r.pairs.idxOf ((r.place k x).1, (r.place k y).1)), (r.spot k x).2)
def square (k : ℕ) (s : Sign) : Fin 192 × Cell := r.product k (source s) (source s)
/-- The request is not refused. The specification allows chains of 23 bits, and the rows at this set need at most 20. -/
def Accepted : Prop := 0 < r.A ∧ 3 ≤ r.n ∧ r.n ≤ 22 ∧ r.span Kind.all ≤ 176 ∧ r.pairs.length ≤ 192
end Request

/-! ## The program -/
/-- The root below `P/2`, or 0 if there is none. At most one value fits, and the opened square is public. -/
def root (c : Fp) : Fp := (anyOf fun a : Fp => a ^ 2 = c ∧ 2 * a.val < Moulin.P).getD 0
/-- The coefficient `c_S` of the comb as a polynomial in the signs of `J`. The bits of `S` name the set. -/
def coef (S : ℕ) : Fp := 128⁻¹ * ∑ J ∈ range 128,
  (combIntegers.getD J 0 : Fp) * ∏ i ∈ range 7, if S.testBit i ∧ ¬ J.testBit i then -1 else 1
/-- What the program holds of one attempt: its values, their products, the inverse root of each opened square, and the value that opened
under each mask. -/
structure Wires where (x : Fresh → Form) (xx : Fresh → Fresh → Form) (inv : Sign → Fp) (t : Fresh → Fp)
namespace Wires
variable (w : Wires) (n : ℕ) (far : Fp)
def sign (s : Sign) : Form := w.inv s • w.x (source s)
def both (s s' : Sign) : Form := (w.inv s * w.inv s') • w.xx (source s) (source s')
/-- The sign `s` times the value `y` of which `y - b` opened, for the twin `b` with the number `j`. -/
def times (s : Sign) (j : ℕ) : Form := w.inv s • (w.t (twin s j) • w.x (source s) + w.xx (source s) (twin s j))
/-- The chain after `d` rounds. It starts at `b_(n-2) (1 + b_(n-1) (1 + top))`, and it is `K` after `n - 2` rounds. -/
def chain : ℕ → Form
  | 0 => let q := (1 + (far / (3 * 2 ^ 37) - n)) / 4
    (2⁻¹ + q) • (1 + w.sign (bit (n - 2))) + q • (w.sign (bit (n - 1)) + w.both (bit (n - 2)) (bit (n - 1)))
  | d + 1 => (2⁻¹ : Fp) • (1 + chain d + w.times (bit (n - 3 - d)) 0)
/-- The form in the first three signs of `J`, for the set `T` of the other four. -/
def form (T : ℕ) : Form := ∑ u : Fin 8, coef (T + u) • ![1, w.sign (index 0), w.sign (index 1), w.both (index 0) (index 1),
  w.sign (index 2), w.both (index 0) (index 2), w.both (index 1) (index 2), w.times (index 2) 0] u
/-- The set that leaf `(x, z)` fixes, where sign 3 is out (`b = 0`) or in (`b = 1`). -/
def fixedBy (b x z : ℕ) : ℕ := if b = 0 then 16 * x + 64 * z else 8 + 32 * x + 64 * z
def leaf (b x z : ℕ) : Form := w.form (fixedBy b x z) + w.times (index (5 - b)) (2 * x + z)
def node (b x : ℕ) : Form := w.leaf b x 0 + w.times (index 6) (2 * b + x)
def side (b : ℕ) : Form := w.node b 0 + w.times (index (4 + b)) 4
def E : Form := (3 * 2 ^ 37 : Fp) • w.chain n far (n - 2) + (w.side 0 + w.times (index 3) 0)
/-- The value that opens under each mask. -/
def carried : Fresh → Form
  | twin (bit i) _ => 1 + w.chain n far (n - 3 - i)
  | twin (index 2) _ => w.both (index 0) (index 1)
  | twin (index 3) _ => w.side 1
  | twin (index 6) j => w.leaf (j / 2) (j % 2) 1
  | twin (index i) j => if j = 4 then w.node (i - 4) 1 else w.form (fixedBy (5 - i) (j / 2) (j % 2) + 2 ^ i)
  | key _ l => w.x (key false l)
  | mask _ => w.E n far
  | source _ => 0
/-- Part `l` of the first key times mask `v`. -/
def mac (v l : ℕ) : Form := w.xx (key (3 ≤ v) l) (mask v) + (if 3 ≤ v then w.t (key true l) else 0) • w.x (mask v)
/-- The 23 outputs: `E`, `μ`, `Δ` and the MACs of `E` and `μ`. -/
def output (v : ℕ) : Form := if v = 0 then w.E n far else if v < 5 then w.x (mask v) else if v < 8 then w.x (key false (v - 5)) else
  w.mac ((v - 8) / 3) ((v - 8) % 3) + (if v < 11 then w.t (mask 0) else 0) • w.x (key false ((v - 8) % 3))
end Wires
/-- The masks under which round `s` opens a value of each attempt. -/
def opens (n s : ℕ) : List Fresh :=
  (if s = 0 then (List.range 3).map (key true) else []) ++ (if s + 3 ≤ n then [twin (bit (n - 3 - s)) 0] else []) ++
  [[twin (index 2) 0], (List.range 4).map (twin (index 5)) ++ (List.range 4).map (twin (index 4)), (List.range 4).map (twin (index 6)),
    [twin (index 4) 4, twin (index 5) 4], [twin (index 3) 0]].getD s [] ++ if s = max (n - 2) 5 then [mask 0] else []
namespace Request
variable (r : Request) {G : Setup} (cells : Fin 192 → Cell → Fp)
/-- Attempt `k`, on the opened squares and the values `t` that opened so far. -/
def wires (t : Fresh × ℕ → Fp) (k : ℕ) : Wires where
  x a := Moulin.Engine.one (.inl (r.spot k a))
  xx a b := Moulin.Engine.one (.inr (r.product k a b))
  inv s := (root (uncurry cells (r.square k s)))⁻¹
  t a := t (a, k)
/-- Each round opens its values less their masks. The outputs follow attempt by attempt. -/
def rounds : List (List (Fresh × ℕ)) → (Fresh × ℕ → Fp) → Moulin.Engine.Rounds G (Option Results)
  | [], t => .done (some ⟨[], (List.range (23 * r.A)).map fun i => (r.wires cells t (i / 23)).output r.n r.far (i % 23)⟩)
  | l :: ls, t => .step false false (l.map fun y => let w := r.wires cells t y.2; w.carried r.n r.far y.1 - w.x y.1) fun h =>
      rounds ls fun y => if y ∈ l then h.v.getD (l.idxOf y) 0 else t y
/-- A square that is 0 or no square ends the session. -/
def program : Moulin.Engine.Rounds G (Option Results) :=
  if ∀ k < r.A, ∀ s ∈ signs r.n, root (uncurry cells (r.square k s)) ≠ 0 then
    r.rounds cells ((List.range (max (r.n - 1) 6)).map fun s => opens r.n s ×ˢ List.range r.A) 0
  else .done none
open Classical in
/-- The layout of an accepted request, or one whose program ends at once. A pool deals nothing, so no step reads `base`. -/
def layout (ok : Prop) (G : Setup) : Layout G where
  cts := if ok then r.span Kind.all else 1
  pairs := if ok then r.pairs.map fun p => (.ofNat _ p.1, .ofNat _ p.2) else []
  base p := (0, .ofNat _ (p.elim (·.val) (5895 + ·.val)))
  shown p c := ok ∧ ∃ k < r.A, ∃ s ∈ signs r.n, (p, c) = r.square k s
  run cells _ := if ok then r.program cells else .done none
end Request

/-! ## The joined game -/
variable (Γ : Setting) (C : Finset (Party Γ.ρ)) (R : ℕ)
/-- One committee of `N` parties at the threshold `T`. A session needs `T` or more of them, and a pool has the size of its row. The cap `R` on tosses for dealings serves no pool. -/
abbrev setup : Setup := ⟨Γ.ρ.N, R, 0, 0, 0, C, fun _ => 0, fun j => j + 1, fun _ => Γ.ρ.T⟩
variable {Γ C R}
/-- The order that a number codes: two bytes for the count of blocks, one for the row, and above them the digest of the name, from 1 on. It holds no file. -/
def _root_.Glaze.Game.Order.ofNat (n : ℕ) : Order Γ :=
  ⟨n % 2 ^ 16, n / 2 ^ 16 % 256, if n / 2 ^ 24 = 0 then none else some fun i => Fin.ofNat _ ((n / 2 ^ 24 - 1) / 256 ^ i.val), []⟩
/-- The number of a batch codes the order of its pool. -/
def order (t : Task (setup Γ C R)) : Order Γ := match t.kind with | .batch _ _ B _ => .ofNat B | _ => 0
def Row.request (ρ : Row) (A : ℕ) : Request := ⟨ρ.chain, A, ρ.far⟩
/-- A request reads the row of its order, and is refused unless the set has the size of this row. -/
def layout (t : Task (setup Γ C R)) : Layout (setup Γ C R) :=
  let r := Row.request (Γ.row (order t).row) (order t).size; r.layout (#t.old = (Γ.row (order t).row).T' ∧ r.Accepted) _
/-- The coin of attempt `k` in a list of outputs. -/
def coinAt (y : List Fp) (k : ℕ) : Coin := let y (v : ℕ) : Score := (y.getD (23 * k + v) 0).val
  (y 0, fun j => y (1 + j), fun l => y (5 + l), fun l => y (8 + l), fun j l => y (11 + 3 * j + l))
/-- A protocol over the ideal coins: random oracles, and a scheme whose one resource is that of `scheme₃`. The set-up, the step and the resource of
`S` are not read. -/
structure Above (Γ : Setting) : Type 1 where
  {O : Type} {RO : O → Type} (ν : (z : O) → PMF (RO z)) (S : Scheme (types Γ) O RO)
  setup : Prog O RO ((types Γ).Pub × (Party Γ.ρ → S.State) × Ideal Γ)
  step : Party Γ.ρ → ℕ → Command (types Γ) ⊕ S.In → S.Coins → S.State →
    Prog (O ⊕ Ask₃ Γ) (Two RO (·.1.Ans)) ((S.Out × List (Note (types Γ))) × S.State)
abbrev Above.scheme (P : Above Γ) : Scheme (types Γ) P.O P.RO := { P.S with
  Shared := Ideal Γ, Ask := Ask₃ Γ, Ans x := x.1.Ans, setup := P.setup, step := P.step, ideal bad c x z := sample (ideal₂ bad c x.1 z) }
/-- Glaze itself, whose scheme is `scheme₃`. -/
abbrev glaze (Γ : Setting) : Above Γ where
  ν | .inl _ => Common.unif Out | .inr (.inl (.inl z)) => z.law | .inr (.inl (.inr z)) => z.law | .inr (.inr z) => z.law
  S := scheme₃ Γ
  setup := (scheme₃ Γ).setup
  step := (scheme₃ Γ).step
variable {P : Above Γ} (M : Model P.scheme)
/-- The chance of a forgery over ideal coins, and at most `q` oracle calls and `m` other moves. -/
def advantage (C : Finset (Party Γ.ρ)) (B : Adversary P.scheme (Forgery (types Γ))) : ℝ := M.adv (.random P.ν) C (M.unapproved 0) B
def Moves (q m : ℕ) (B : Adversary P.scheme (Forgery (types Γ))) : Prop :=
  ∀ x, Law.Calls Move.isOracle (B x) q ∧ Law.Calls (!·.isOracle) (B x) m
/-- Stores the shares `u` of a session under a new name. -/
def store (id : B32) (t : Task (setup Γ C R)) (u : ℕ → Party Γ.ρ → Coin) (g : Config P.scheme) : Config P.scheme :=
  match g.shared.coins id, (honest t.old).head? with
  | none, some i₀ => let p : Coins Γ := { set := t.old, order := order t, last := i₀, named := 0, shares := some u }
    { g with shared.coins := update g.shared.coins id (some p) }
  | _, _ => g
variable (C R)
/-- The protocol follows the engine. The adversary has no call of the ideal coins and corrupts nobody later, in each model `M`. -/
@[reducible] def rest : Rest (setup Γ C R) (Forgery (types Γ)) where
  σ := Config P.scheme
  Z := P.O
  Q := Move P.scheme
  I := (types Γ).Pub × (Party Γ.ρ → Option P.S.State)
  W := B32
  T := Unit
  V := P.RO
  R := Move.Reply
  ν := P.ν
  init := (fun x => ((x.1, fun i => if i ∈ C then some (x.2.1 i) else none), ⟨⟨x.1, C.toList.map .corrupt⟩, x.2.1, x.2.2⟩)) <$> P.setup
  answer | .ideal .., g => pure (none, g) | .corrupt _, g => pure (none, g) | x, g => M.answer x g
  takes _ _ := True
  enter id e g := pure ((), store id e.t (fun k i => coinAt (e.shares i) k) g)
  last f g := (decide ·) <$> M.unapproved 0 f g
/-- An adversary gets the reference string, and makes the moves of both halves. -/
abbrev Attacker := (rest C R M).I × Crs (setup Γ C R) →
  Prog (Moulin.Engine.Move (rest C R M).face) Moulin.Engine.Move.Reply (Forgery (types Γ))
variable {M C R}
/-- At most `r` runs of single parties. -/
def rules (r : ℕ) : Moulin.Engine.Rules (setup Γ C R) := ⟨r, layout⟩
/-- **The chance of a forgery on the engine.** -/
def forgery (r : ℕ) (A : Attacker C R M) : ℝ := (((rest C R M).after layout).real (rules r)).chance A

/-! ## From the functionality to the ideal coins -/
/-- The ideal coins that an account names: each member's shares, and those of the coordinator in the place of `i₀`. -/
def named (a : Account (setup Γ C R)) (u : Secrets) (out : Results) : Coins Γ where
  set := a.t.old
  order := order a.t
  last := a.h
  named k j := coinAt (out.held.map fun f => (if j = a.h then Moulin.Engine.part none else Moulin.Engine.share a.t.old j) (a.name u f)) k
/-- The shares of the honest members. -/
def kept (S : Finset (Party Γ.ρ)) (x : ℕ → Party Γ.ρ → Coin) (k : ℕ) (i : Party Γ.ρ) : Coin := if i ∈ S \ C then x k i else 0
/-- The final call of the functionality as a written program, which the engine's solvers run. -/
def draw : MoulinUnaided.Engine.Draw (rest C R M) := fun id a u out g =>
  (fun x => ((), store id a.t (kept (C := C) a.t.old x) g)) <$> sample (named a u out).deal
/-- The translator passes moves on, draws the tosses, tests each account and names its shares to the ideal coins. -/
def translator : (x : (rest C R M).Call) → Tossed (setup Γ C R) →
    Prog (Move P.scheme) Move.Reply ((rest C R M).Reply x × Tossed (setup Γ C R))
  | .inl (.ideal ..), w => pure (none, w)
  | .inl (.corrupt _), w => pure (none, w)
  | .inl x, w => (·, w) <$> call x
  | .inr (none, .toss ρ v), w => if w.length < R then
      (fun g => (some g, (ρ, v, g) :: w)) <$> sample (Common.unif Moulin.Engine.Coin) else pure (none, w)
  | .inr (some id, .final a u out), w => if Consistent layout w a u out then let p := named a u out
      (fun _ => (some (), w)) <$> call (Move.ideal (S := P.scheme) none ⟨.make id p.set p.order p.last p.named, rfl⟩) else pure (none, w)
  | .inr (some _, .toss ..), w => pure (none, w)
  | .inr (none, .final ..), w => pure (none, w)
def translate (B : (rest C R M).I → Prog (rest C R M).Call (rest C R M).Reply (Forgery (types Γ))) :
    Adversary P.scheme (Forgery (types Γ)) := fun i => Prod.fst <$> (B i).serve translator []
variable (r : ℕ) (A : Attacker C R M)
/-- The adversary over ideal coins: the engine's simulator around `A`, under the translator. -/
def reduce : Adversary P.scheme (Forgery (types Γ)) :=
  translate ((Moulin.Engine.simulator (F := (rest C R M).face) (rules r)).run A)
/-- The bound, if `x` bounds the chance over ideal coins. -/
def total (x : ℝ) : ℝ := let K := (draw (M := M)).after layout
  K.trapdoorTerms (rules r) A + Moulin.Engine.soundnessError r + Moulin.Engine.factor r * (K.hidingTerms (rules r) A + x)
def isOracle : Moulin.Engine.Move (rest C R M).face → Bool | .base (.inl (.oracle _)) => true | _ => false
def Counted (q m : ℕ) : Prop := ∀ x, Law.Calls isOracle (A x) q ∧ Law.Calls (!isOracle ·) (A x) m

/-! ## The claims -/
/-- **Lemma L.** The layout of each task meets all that the engine's bound asks. That bound is a step of the proofs here (`MoulinUnaided/Proof`), and no claim. -/
def Fits : Prop := ∀ Γ C R (t : Task (setup Γ C R)), t.Ok → (layout t).Fits t
/-- On each row, pools of up to 32,768 attempts are accepted, and an accepted pool has fewer than `2¹⁶`. -/
def Room : Prop := ∀ ρ ∈ rows, ∀ A, (0 < A → A ≤ 32768 → (Row.request ρ A).Accepted) ∧ ((Row.request ρ A).Accepted → A < 2 ^ 16)
/-- **Lemmas U and 6 (b).** On a consistent account, the redraw gives the outputs of the attempts independent values of `Row.values`. -/
def Values : Prop := ∀ Γ C R w (a : Account (setup Γ C R)) u out, Consistent layout w a u out →
  (given prior (a.Agrees u)).map (fun u' (k : Fin (order a.t).size) => coinAt (out.held.map fun f => f.on (a.L.exact u'.1) + f.2) k) =
    each _ fun _ => Row.values (Setting.row Γ (order a.t).row)
/-- **Lemma 6 (c).** It gives the honest members what the ideal coins deal for the named shares. -/
def Gives : Prop := ∀ Γ C R w (a : Account (setup Γ C R)) u out, Consistent layout w a u out →
  (given prior (a.Agrees u)).map (fun u' k i => coinAt ((honestPart (a.entry u' out)).shares i) k) =
    (named a u out).deal.map (kept (C := C) a.t.old)
/-- **The functionality shows no more than the ideal coins.** -/
def Translates : Prop := ∀ Γ (P : Above Γ) (M : Model P.scheme) C R B, Γ.ρ ∈ rows → Γ.Δ.OnRows →
  ((rest C R M).after layout).ideal.chance B ≤ advantage M C (translate B)
/-- **Lemma C, with the terms of the engine's bound.** A forger on the engine is a forger over ideal coins, but for the engine's terms and factor. The reduction makes no more
oracle calls and no more other moves. -/
def ToCoins : Prop := ∀ Γ (P : Above Γ) (M : Model P.scheme) C R r (A : Attacker C R M), Γ.ρ ∈ rows → Γ.Δ.OnRows → #C < Γ.ρ.T →
  forgery r A ≤ total r A (advantage M C (reduce r A)) ∧ ∀ q m, Counted A q m → Moves q m (reduce r A)
/-- The key-only forger and the bound of `Unforgeable`, for a forger `A` over ideal coins. -/
def solver {Γ : Setting} (C : Finset (Party Γ.ρ)) (n : Numbers) (Qr : ℕ) (U : PieceSet Γ.ρ) (j) (A : Adversary (scheme₃ Γ) (Forgery (types Γ))) :=
  forger n.extracted.realized C U j (realize C n.Qa n.Qs Qr (extracting C n.Qa n.Qs Qr A))
def bound (n : Numbers) (Qr N : ℕ) (x : ℝ) : ℝ := let n' := n.extracted; let Q : ℝ := n'.realized.calls
  proofLoss n N + poolLoss n' Qr N + 9.2 * n.Qa / 2 ^ 169 + 2⁻¹ ^ 285 + 3 * Q ^ 2 / 2 ^ 513 + 46 * Q / 2 ^ 256 +
    2 ^ (0.41 : ℝ) * n.R * max (2⁻¹ ^ 192) (x + n.Qa * n.spill + (Q + 2 ^ 102) ^ 2 / 2 ^ 513)
/-- **Unforgeability on the engine**, with the bound of `Unforgeable` inside the engine's terms. -/
def Secure : Prop := ∀ (Γ : Setting) C R (n : Numbers) Qr r (U : PieceSet Γ.ρ) j (A : Attacker (P := glaze Γ) C R (model₃ Γ n.Qa n.Qs Qr)),
  Γ.Specified n → C ⊆ U.1 → Counted A n.q n.qM → let B := solver C n Qr U j (reduce r A)
  forgery r A ≤ total r A (bound n Qr Γ.ρ.N (hardness U B)) ∧
  ∀ o k, Law.Calls (fun _ => true) (B o k) (n.extracted.realized.calls + (64 * (n.L + 1) + 2) * n.Qa)
/-- The join, with the claim over ideal coins as a hypothesis. -/
def Joined : Prop := Unforgeable → Secure
/-- At `2⁶⁴` runs the engine's terms that are no advantages stay under `2⁻⁶⁶`, and its factor under 1.0003. -/
def Small : Prop := ∀ r ≤ 2 ^ 64, ∀ N ≤ 128, Moulin.Engine.factor r ≤ 1.0003 ∧
  (N : ℕ) / 2 ^ 294 + Moulin.Engine.soundnessError r + Moulin.Engine.factor r * (r * 2 ^ (-135 : ℝ)) ≤ 1 / 2 ^ 66

end Glaze.Game.OnEngine
