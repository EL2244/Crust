import Ml87.Glaze.MoulinUnaided.Proof.EngineDrawnSpec
import Ml87.Glaze.Joined.Statement.Early
import Ml87.Glaze.Joined.Statement.Extract
-- A copy of `Glaze.Joined.Statement.Engine` at the constants of ML-DSA-87.
/-! # The joined form with its pool inside a session of the lattice engine

Section 6 of specs/glaze-joined.md, and lemmas A5 and A6 of proofs/glaze-joined.md. Honest parties run the code of unaided Moulin's engine on the layout and
program below. After the rounds for the coins the program
has three more rounds. List and Toss open nothing, and Link opens the links on the columns that the reply to Toss carries. A party answers these three rounds itself, with the values that it has
tested, so its digest holds them, and toss 2 of the final check opens after them. The session `engine` puts this under each protocol over sessions (`scheme₂`, `scheme₃`). The adversary is the coordinator
and the network of both halves. It is classical, and corruption is static.

*Ideal:* the channels, echoes, tosses and reference string of the engine, as in `MoulinUnaided/Statement/Engine`, with one uniform escrow matrix for each party from the start. So the terms of lemma A6 for
channels and pair keys are in no claim here. The network names each pool. A name serves one task, and a run serves one name, where the specification hashes task and nonces.
*More than the protocol gives:* a session needs no approval, and the adversary names a share of each value for the coordinator too.
*The task* is a batch whose number codes the count of blocks, the row and the steering name. Listed fields travel under a flat code (`Flat`), with one element for each byte or residue and a mark for each entry, and the reply to Link holds the whole view of the party again.
*The shares* of a party at List are read off its waiting run, by the message that it would send at Link on five choices of the columns.
*The engine's terms* are those of `Centred/Game/Statement/Engine`: for `r` runs of single parties and `h` honest parties, `32 N + 2 r (h + 3)` advantages against ring-LWE and module-LWE of the engine,
where Lemmas F and C of proofs/glaze.md, which Lemma A6 of proofs/glaze-joined.md takes over, count `32 (T - 1) + r (2 m + 5)`. The count `r` is free of the
caps on attempts, and `Statement/Secure` gives its size.
*Work* is not counted. The solvers run the parties' code over the board, and each draws a key that passes the dealer's check, in about `n.R` deals.
`Statement/Driver` has an honest network under which a pool becomes ready. -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical
open Finset hiding image
open Moulin (Fp)
open Moulin.Engine (Cell Results Layout Task Setup Account Secrets Crs World Outputs Face Got prior honest)
open MoulinUnaided.Engine (Rest Consistent honestPart)

/-- The engine's formulas and its cells of ciphertexts. -/
abbrev Form := Moulin.Engine.Form
abbrev Spot := Moulin.Engine.Spot

/-! ## The layout -/
/-- The kinds of group, in the order of Table 5. -/
inductive Kind | plain | one | pair | base | upper | four
def Kind.all : List Kind := [plain, one, pair, base, upper, four]
/-- The ciphertexts of a group, its pairs by offset, and the units of a coin, for a chain of `n` bits and a comb of 128 points (`w`) or 64. -/
def Kind.width (w : Bool) : Kind → ℕ | plain => 1 | one | pair => 2 | base => 4 | upper => if w then 6 else 4 | four => 5
def Kind.pairs (w : Bool) : Kind → List (ℕ × ℕ)
  | plain => [] | one => [(0, 0), (0, 1)] | pair => [(0, 0), (1, 1), (0, 1)] | base => [(0, 0), (1, 1), (2, 2), (0, 1), (0, 2), (1, 2), (2, 3)]
  | κ => (List.range (κ.width w)).map (0, ·)
def Kind.units (n : ℕ) (w : Bool) : Kind → ℕ | plain | pair | base => 1 | one => n - 1 | upper => 2 | four => w.toNat
/-- A sign of a coin: bit `i` of the chain, or bit `i` of the index of the comb from the lowest. -/
inductive Sign | bit (i : ℕ) | index (i : ℕ)
def signs (n : ℕ) (w : Bool) : List Sign := (List.range n).map .bit ++ (List.range (6 + w.toNat)).map .index
/-- A fresh value of a coin: the source of a sign, one of its twins, or the plain value in the slot of the coin, which holds `-μ`. -/
inductive Fresh | source (s : Sign) | twin (s : Sign) (j : ℕ) | mask
open Sign Fresh
/-- Kind, unit within the coin and offset within the group. -/
def unitOf (n : ℕ) : Sign → Kind × ℕ × ℕ
  | bit i => if i + 2 < n then (.one, i, 0) else (.pair, 0, i + 2 - n)
  | index i => if i < 3 then (.base, 0, i) else if i = 3 then (.one, n - 2, 0) else if i < 6 then (.upper, i - 4, 0) else (.four, 0, 0)
def Fresh.unit (n : ℕ) : Fresh → Kind × ℕ × ℕ
  | source s => unitOf n s
  | twin s j => ((unitOf n s).1, (unitOf n s).2.1, if s = index 2 then 3 else 1 + j)
  | mask => (.plain, 0, 0)
/-- What a request fixes beside the signer set: the length of the chain, the quartets, far, and the comb. -/
structure Request where (n G : ℕ) (far : Fp) (w : Bool)
namespace Request
variable (r : Request)
/-- The coins, four for each quartet. -/
def A : ℕ := 4 * r.G
def groups (κ : Kind) : ℕ := (κ.units r.n r.w * r.A + 16383) / 16384
def span (l : List Kind) : ℕ := (l.map fun κ => r.groups κ * κ.width r.w).sum
/-- The first ciphertext of group `g` of a kind. -/
def first (κ : Kind) (g : ℕ) : ℕ := r.span (Kind.all.takeWhile (· ≠ κ)) + g * κ.width r.w
def pairs : List (ℕ × ℕ) := Kind.all.flatMap fun κ => (List.range (r.groups κ)).flatMap fun g => (κ.pairs r.w).map fun p => (r.first κ g + p.1, r.first κ g + p.2)
/-- Ciphertext and slot of a value of coin `k`. -/
def place (k : ℕ) (x : Fresh) : ℕ × ℕ := let (κ, u, off) := x.unit r.n; let i := k * κ.units r.n r.w + u; (r.first κ (i / 16384) + off, i % 16384)
def spot (k : ℕ) (x : Fresh) : Spot := (.ofNat _ (r.place k x).1, .ofNat _ (r.place k x).2)
/-- The cell of the product of two values. -/
def product (k : ℕ) (x y : Fresh) : Fin 192 × Cell := (.ofNat _ (r.pairs.idxOf ((r.place k x).1, (r.place k y).1)), (r.spot k x).2)
def square (k : ℕ) (s : Sign) : Fin 192 × Cell := r.product k (source s) (source s)
/-- The request is not refused. -/
def Accepted : Prop := 0 < r.G ∧ 3 ≤ r.n ∧ r.n ≤ 23 ∧ r.span Kind.all ≤ 176 ∧ r.pairs.length ≤ 192
/-- `R`, the rounds before List. -/
def R : ℕ := max (r.n - 2) (4 + r.w.toNat)
end Request

/-! ## The program -/
/-- The root below `P/2`, or 0 if there is none. At most one value fits, and the opened square is public. -/
def root (c : Fp) : Fp := (anyOf fun a : Fp => a ^ 2 = c ∧ 2 * a.val < Moulin.P).getD 0
/-- The coefficient `c_S` of the comb as a polynomial in the signs of its index. The bits of `S` name the set. -/
def coef (w : Bool) (S : ℕ) : Fp := let m := 6 + w.toNat
  (2 ^ m)⁻¹ * ∑ J ∈ range (2 ^ m), ((if w then combIntegers else shortComb).getD J 0 : Fp) * ∏ i ∈ range m, if S.testBit i ∧ ¬ J.testBit i then -1 else 1
/-- What the program holds of one coin: its values, their products, the inverse root of each opened square, and the value that opened under each twin. -/
structure Wires where (x : Fresh → Form) (xx : Fresh → Fresh → Form) (inv : Sign → Fp) (t : Fresh → Fp)
namespace Wires
variable (v : Wires) (n : ℕ) (far : Fp) (w : Bool)
def sign (s : Sign) : Form := v.inv s • v.x (source s)
def both (s s' : Sign) : Form := (v.inv s * v.inv s') • v.xx (source s) (source s')
/-- The sign `s` times the value `y` of which `y - b` opened, for the twin `b` with the number `j`. -/
def times (s : Sign) (j : ℕ) : Form := v.inv s • (v.t (twin s j) • v.x (source s) + v.xx (source s) (twin s j))
/-- The chain after `d` rounds. It is `K` after `n - 2` rounds. -/
def chain : ℕ → Form
  | 0 => let q := (1 + (far / (3 * 2 ^ 37) - n)) / 4
    (2⁻¹ + q) • (1 + v.sign (bit (n - 2))) + q • (v.sign (bit (n - 1)) + v.both (bit (n - 2)) (bit (n - 1)))
  | d + 1 => (2⁻¹ : Fp) • (1 + chain d + v.times (bit (n - 3 - d)) 0)
/-- `F_A`, the form in the first three signs of the index, for the set `A` of the others. -/
def form (A : ℕ) : Form := ∑ u : Fin 8, coef w (A + u) • ![1, v.sign (index 0), v.sign (index 1), v.both (index 0) (index 1),
  v.sign (index 2), v.both (index 0) (index 2), v.both (index 1) (index 2), v.times (index 2) 0] u
/-- The set of round 1 for `b` and the twin `j`. -/
def fixedBy (b j : ℕ) : ℕ := 8 * b + 2 ^ (4 + b) * (j / 2 ^ w.toNat) + if w then 64 * (j % 2) else 0
def leaf (b j : ℕ) : Form := v.form w (fixedBy w b j) + v.times (index (5 - b)) j
def node (b x : ℕ) : Form := if w then v.leaf w b (2 * x) + v.times (index 6) (2 * b + x) else v.leaf w b x
def side (b : ℕ) : Form := v.node w b 0 + v.times (index (4 + b)) (2 ^ (1 + w.toNat))
def E : Form := (3 * 2 ^ 37 : Fp) • v.chain n far (n - 2) + (v.side w 0 + v.times (index 3) 0)
/-- The value that opens under each twin. -/
def carried : Fresh → Form
  | twin (bit i) _ => 1 + v.chain n far (n - 3 - i)
  | twin (index 2) _ => v.both (index 0) (index 1)
  | twin (index 3) _ => v.side w 1
  | twin (index 6) j => v.leaf w (j / 2) (2 * (j % 2) + 1)
  | twin (index i) j => if j = 2 ^ (1 + w.toNat) then v.node w (i - 4) 1 else v.form w (fixedBy w (5 - i) j + 2 ^ i)
  | _ => 0
end Wires
/-- The twins under which round `s` opens a value of each coin. -/
def opens (n : ℕ) (w : Bool) (s : ℕ) : List Fresh := let m := 2 ^ (1 + w.toNat)
  (if s + 3 ≤ n then [twin (bit (n - 3 - s)) 0] else []) ++
  ([[twin (index 2) 0], (List.range m).map (twin (index 5)) ++ (List.range m).map (twin (index 4))] ++ (if w then [(List.range 4).map (twin (index 6))] else []) ++
    [[twin (index 4) m, twin (index 5) m], [twin (index 3) 0]]).getD s []
namespace Request
variable (r : Request) {G : Setup} (cells : Fin 192 → Cell → Fp)
/-- Coin `k`, on the opened squares and the values `t` that opened so far. -/
def wires (t : Fresh × ℕ → Fp) (k : ℕ) : Wires where
  x a := Moulin.Engine.one (.inl (r.spot k a))
  xx a b := Moulin.Engine.one (.inr (r.product k a b))
  inv s := (root (uncurry cells (r.square k s)))⁻¹
  t a := t (a, k)
/-- The outputs: coin `k` at place `2 k`, and the mask `μ` of slot `k` after it. -/
def held (t : Fresh × ℕ → Fp) : List Form := (List.range (2 * r.A)).map fun i =>
  if i % 2 = 0 then (r.wires cells t (i / 2)).E r.n r.far r.w else -(r.wires cells t (i / 2)).x mask
/-- The links `μ_(g,j) + ∑ λ'_(p,j) E_(4g+p)` at the places `4 g + j`, where `lam` begins with the columns. -/
def links (t : Fresh × ℕ → Fp) (lam : List Fp) : List Form := (List.range r.A).map fun k =>
  ∑ p ∈ range 4, lam.getD (4 * p + k % 4) 0 • (r.wires cells t (k / 4 * 4 + p)).E r.n r.far r.w - (r.wires cells t k).x mask
/-- The values that opened so far, after a round on the list `l` with the reply `v`. -/
def note (l : List (Fresh × ℕ)) (v : List Fp) (t : Fresh × ℕ → Fp) (y : Fresh × ℕ) : Fp := if y ∈ l then v.getD (l.idxOf y) 0 else t y
/-- Each round opens its values less their twins. Then come List, Toss and Link. What the reply to Link holds beyond the links is the public output. -/
def rounds : List (List (Fresh × ℕ)) → (Fresh × ℕ → Fp) → Moulin.Engine.Rounds G (Option Results)
  | [], t => .step false false [] fun _ => .step false false [] fun h => .step false false (r.links cells t h.v) fun h' => .done (some ⟨h'.v.drop r.A, r.held cells t⟩)
  | l :: ls, t => .step false false (l.map fun y => let v := r.wires cells t y.2; v.carried r.n r.far r.w y.1 - v.x y.1) fun h => rounds ls (note l h.v t)
def plan : List (List (Fresh × ℕ)) := (List.range r.R).map fun s => opens r.n r.w s ×ˢ List.range r.A
/-- A square that is 0 or no square ends the session. -/
def program : Moulin.Engine.Rounds G (Option Results) :=
  if ∀ k < r.A, ∀ s ∈ signs r.n r.w, root (uncurry cells (r.square k s)) ≠ 0 then r.rounds cells r.plan 0 else .done none
open Classical in
/-- The layout of an accepted request, or one whose program ends at once. A pool deals nothing, so no step reads `base`. -/
def layout (ok : Prop) (G : Setup) : Layout G where
  cts := if ok then r.span Kind.all else 1
  pairs := if ok then r.pairs.map fun p => (.ofNat _ p.1, .ofNat _ p.2) else []
  base p := (0, .ofNat _ (p.elim (·.val) (5895 + ·.val)))
  shown p c := ok ∧ ∃ k < r.A, ∃ s ∈ signs r.n r.w, (p, c) = r.square k s
  run cells _ := if ok then r.program cells else .done none
end Request

/-! ## The engine as a session -/
/-- The engine's cap on tosses for dealings. It serves no pool, and it is 0 but on real messages, where the engine's theorem asks for a cap above the count of messages. -/
class Cap where (R : ℕ)
instance : Cap := ⟨0⟩
section
variable [Cap] (Γ : Setting) (C : Finset (Party Γ.ρ))
/-- One committee of `N` parties at the threshold `T`. No session deals. -/
abbrev setup : Setup := ⟨Γ.ρ.N, Cap.R, 0, 0, 0, C, fun _ => 0, fun j => j + 1, fun _ => Γ.ρ.T⟩
variable {Γ C}
/-- The order that a task codes: two bytes for the count of blocks, one for the row, and the digest of the name above them. -/
def order (t : Task (setup Γ C)) : Order Γ := match t.kind with
  | .batch _ _ n _ => ⟨n % 2 ^ 16, n / 2 ^ 16 % 256, fun i => Fin.ofNat _ (n / 2 ^ 24 / 256 ^ i.val), []⟩ | _ => 0
def request (B : Order Γ) : Request := ⟨B.line.chain, B.quartets, B.line.far, B.line.comb ≠ 64⟩
/-- A task is served if its set has the size of its row and its layout is within the caps. -/
def Served (t : Task (setup Γ C)) : Prop := #t.old = (order t).line.T' ∧ (request (order t)).Accepted
def layout (t : Task (setup Γ C)) : Layout (setup Γ C) := (request (order t)).layout (Served t) _
/-- At most `r` runs of single parties. -/
def rules (r : ℕ) : Moulin.Engine.Rules (setup Γ C) := ⟨r, layout⟩
/-- The change between the two names of the field. -/
def up (x : Score) : Fp := x.val
def down (x : Fp) : Score := x.val
/-- A flat code for public values, with its parser, which returns the value and what is left. -/
class Flat (α : Type) where (put : α → List Fp) (get : List Fp → Option (α × List Fp))
export Flat (put get)
/-- A byte or a residue is one element. -/
instance : Flat (Fin 256) := ⟨fun x => [x.val], fun | x :: l => if h : x.val < 256 then some (⟨x.val, h⟩, l) else none | [] => none⟩
instance : Flat Score := ⟨fun x => [up x], fun | x :: l => some (down x, l) | [] => none⟩
section
variable {α β : Type} [Flat α] [Flat β]
instance : Flat (α × β) := ⟨fun x => put x.1 ++ put x.2, fun l => do let (a, l) ← get l; let (b, l) ← get l; pure ((a, b), l)⟩
/-- An option has a mark in front, and so has each entry of a list. -/
instance : Flat (Option α) := ⟨fun x => x.elim [0] (1 :: put ·), fun | x :: l => if x = 0 then some (none, l) else (get l).map (Prod.map some id) | [] => none⟩
def Flat.many : ℕ → List Fp → Option (List α × List Fp)
  | k + 1, x :: l => if x = 0 then some ([], l) else do let (a, l) ← get l; let (as, l) ← many k l; pure (a :: as, l)
  | _, _ => none
instance : Flat (List α) := ⟨fun x => x.flatMap (1 :: put ·) ++ [0], fun l => Flat.many l.length l⟩
def Flat.each : (n : ℕ) → List Fp → Option ((Fin n → α) × List Fp)
  | 0, l => some (Fin.elim0, l)
  | n + 1, l => do let (a, l) ← get l; let (f, l) ← each n l; pure (Fin.cons a f, l)
instance {n : ℕ} : Flat (Fin n → α) := ⟨fun f => (List.ofFn f).flatMap put, Flat.each n⟩
end
instance : Flat Listed := ⟨fun x => put (x.nodes, x.key, x.commit), fun l => (get l).map (Prod.map (fun x : _ × _ × _ => ⟨x.1, x.2.1, x.2.2⟩) id)⟩
instance : Flat (Transcript Γ) := ⟨fun x => put (x.lines, x.secrets, x.lam, x.links, x.ties), fun l => (get l).map (Prod.map (fun x : _ × _ × _ × _ × _ => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2⟩) id)⟩
def code {α : Type} [Flat α] (x : α) : List Fp := put x
/-- The columns as sixteen values. -/
def columns (lam : Columns) : List Fp := (List.range 16).map fun i => up (lam (Fin.ofNat _ (i / 4)) (Fin.ofNat _ i))
/-- The values with which a member answers List, Toss and Link. -/
def said : Run Γ → List Fp
  | .seal id lines => code (id, lines)
  | .open _ secrets lam => columns lam ++ code secrets
  | .vouch id v => v.links.flatMap (fun l => List.ofFn (up ∘ l)) ++ code (id, v)
  | _ => []
/-- The quartets in a list of outputs. -/
def quartetAt (y : List Fp) (g : ℕ) : Quartet := (fun p => down (y.getD (2 * (4 * g + p)) 0), fun j => down (y.getD (2 * (4 * g + j) + 1) 0))
/-- The next message of a run, and the code that waits for the reply. -/
def next {G : Setup} {β : Type} : Moulin.Engine.PartyProg G β → Option (Moulin.Engine.Sent G × (Got G → Moulin.Engine.PartyProg G β)) | .ask (.send m) k => some (m, k) | _ => none
/-- What a run that waits at List would send at Link on the columns `lam`. -/
def probe (a : Moulin.Engine.Run (setup Γ C)) (lam : Columns) : List Fp :=
  let got (v : List Fp) : Got (setup Γ C) := ⟨{ vals := v }, 0, 0, (0, 0, 1, 0), 0, none⟩
  (do let k ← a.wait; let m ← next (k.2 (got [])).run; let m ← next (m.2 (got (columns lam))); pure m.1.body.vals).getD []
/-- The shares of such a run. -/
def shares (a : Moulin.Engine.Run (setup Γ C)) (g : ℕ) : Quartet :=
  (fun p => down ((probe a (Pi.single p 1)).getD (4 * g) 0 - (probe a 0).getD (4 * g) 0), fun j => down ((probe a 0).getD (4 * g + j) 0))
/-- The replies that a run has taken past the rounds for the coins. It waits at List, Toss or Link for 0, 1 or 2. -/
def past (d : Moulin.Engine.Digest (setup Γ C)) : ℤ := d.2.length - (3 + (request (order d.1)).R)
/-- The moves of the engine's game that serve here. -/
inductive Act (G : Setup)
  | start (j : Moulin.Engine.Party G) (t : Task G) | reply (c : ℕ) (x : Moulin.Engine.Common G) (held : Fin 192 → Cell → Fp)
  | coin (e : Moulin.Engine.Echo) (d : Moulin.Engine.Digest G) | pass (c : ℕ) | look
abbrev Act.Reply {G : Setup} : Act G → Type
  | start .. | reply .. => Moulin.Engine.Seen G | coin .. => Option (Moulin.Engine.Coins G × Moulin.Engine.Coin) | pass _ => Option Unit
  | look => List (Moulin.Engine.Party G × Moulin.Engine.Digest G × Option Moulin.Engine.Echo)
/-- The move in the game with the face `F`. -/
def Act.on {G : Setup} {F : Face G} (v : F.W) : (x : Act G) → Prog (Moulin.Engine.Move F) Moulin.Engine.Move.Reply x.Reply
  | start j t => call (R := Moulin.Engine.Move.Reply) (.start j t) | reply c x held => call (R := Moulin.Engine.Move.Reply) (.reply c x held 0)
  | coin e d => call (R := Moulin.Engine.Move.Reply) (.coin e d) | pass c => (·.map fun _ => ()) <$> call (R := Moulin.Engine.Move.Reply) (.pass c v)
  | look => call (R := Moulin.Engine.Move.Reply) .look
/-- The calls of the network: the reference string, the engine's moves, and a seat for run `c` under a name. -/
inductive Net (Γ : Setting) (C : Finset (Party Γ.ρ))
  | crs | start (j : Party Γ.ρ) (S : Finset (Party Γ.ρ)) (n : ℕ) | reply (c : ℕ) (x : Moulin.Engine.Common (setup Γ C)) (held : Fin 192 → Cell → Fp)
  | coin (e : Moulin.Engine.Echo) (d : Moulin.Engine.Digest (setup Γ C)) | pass (c : ℕ) | seat (id : Sid) (c : ℕ)
abbrev Net.Reply : Net Γ C → Type
  | crs => Option (Crs (setup Γ C)) | start .. | reply .. => Moulin.Engine.Seen (setup Γ C) | coin .. => Option (Moulin.Engine.Coins (setup Γ C) × Moulin.Engine.Coin)
  | pass _ => Option Unit | seat .. => Bool
/-- The public record beside the engine: the runs that wait at List with no seat, the task of each name, and the run of each member. -/
structure Desk (Γ : Setting) (C : Finset (Party Γ.ρ)) where
  (ready : Finset ℕ := ∅) (task : Sid → Option (Task (setup Γ C)) := fun _ => none) (seat : Sid × Party Γ.ρ → Option ℕ := fun _ => none)
/-- A new seat: name, member, run and task. -/
abbrev Seat (Γ : Setting) (C : Finset (Party Γ.ρ)) := Sid × Party Γ.ρ × ℕ × Task (setup Γ C)
abbrev Carried (Γ : Setting) (C : Finset (Party Γ.ρ)) := Prog (Act (setup Γ C) ⊕ Seat Γ C) (Two Act.Reply fun _ => Unit)
/-- How a call of the network reaches the engine's game. A reply at List, Toss or Link is refused, and a new seat is announced. -/
def Net.carry (s : Crs (setup Γ C)) : (x : Net Γ C) → Desk Γ C → Carried Γ C (x.Reply × Desk Γ C) :=
  let act (x : Act (setup Γ C)) : Carried Γ C x.Reply := call (R := Two Act.Reply fun _ => Unit) (.inl x)
  fun
  | .crs, z => pure (some s, z)
  | .start j S n, z => (·, z) <$> act (.start j ⟨.batch S 0 n 4⟩)
  | .coin e d, z => (·, z) <$> act (.coin e d)
  | .pass c, z => (·, z) <$> act (.pass c)
  | .reply c x held, z => do
    (← act .look)[c]?.elim (pure (none, z)) fun a => if past a.2.1 ∈ Set.Icc 0 2 then pure (none, z) else
      (fun y => (y, if y.isSome ∧ past a.2.1 = -1 then { z with ready := insert c z.ready } else z)) <$> act (.reply c x held)
  | .seat id c, z => do
    (← act .look)[c]?.elim (pure (false, z)) fun a => if c ∈ z.ready ∧ z.seat (id, a.1) = none ∧ (∀ t ∈ z.task id, t = a.2.1.1) ∧ Served a.2.1.1 then
      (fun _ => (true, ⟨z.ready.erase c, update z.task id a.2.1.1, update z.seat (id, a.1) c⟩)) <$> call (R := Two Act.Reply fun _ => Unit) (.inr (id, a.1, c, a.2.1.1))
    else pure (false, z)
/-- The move by which a member answers its own run. -/
def feed (c : ℕ) (x : Run Γ) : Act (setup Γ C) := .reply c ⟨{ vals := said x }, fun _ => .inr 0, fun _ => [], 0⟩ 0
/-- The engine's game with nothing above it but a store of outputs. -/
abbrev bare (G : Setup) : Face G := ⟨Empty, Unit, Unit, Unit, fun _ => Unit, fun _ => False, fun _ x => .ret (match x with | .toss .. => none | .final .. => none)⟩
abbrev Played (G : Setup) := World G × List (Outputs G)
/-- One move of the real game. -/
def play (r : ℕ) (s : Crs (setup Γ C)) (x : Act (setup Γ C)) (z : Played (setup Γ C)) : PMF (x.Reply × Played (setup Γ C)) :=
  (lawWith (fun | .base y, _ => y.elim | .draw exact l, u => (l.pmf exact).map (·, u) | .enter _ e, u => pure (some (), u ++ [e]))
    ((x.on (F := bare _) ()).serve (fun y w => ofCoins (Moulin.Engine.answer (rules r) s (Moulin.Engine.real (rules r) s) y w)) z.1) z.2).map fun y => (y.1.1, y.1.2, y.2)
/-- The calls that each member made after it took its shares. -/
abbrev Spoken (Γ : Setting) := Sid × Party Γ.ρ → Option (List (Run Γ))
variable (Γ C) in
/-- **The engine as a session**, with at most `r` runs of single parties and the corrupt parties `C`, whose calls it refuses. A member passes if a session passed on its own view. -/
abbrev engine (r : ℕ) : Session Γ where
  State := Crs (setup Γ C) × Desk Γ C × Spoken Γ × Played (setup Γ C)
  Net := Net Γ C
  Reply := Net.Reply
  start := (fixed (fun _ => ()) (Moulin.Engine.draws Moulin.Engine.crs : Closed _)).map (·, {}, fun _ => none, ⟨[], [], [], []⟩, [])
  late := false
  net _ x z := (lawWith (fun | .inl y, u => play r z.1 y u | .inr _, u => pure ((), u)) (x.carry z.1 z.2.1) z.2.2.2).map fun y => (y.1.1, z.1, y.1.2, z.2.2.1, y.2)
  own _ i x z := if i ∈ C then pure (x.refuse, z) else
    let say (id : Sid) (n : ℕ) : PMF (Unit × _) := (do pure (← z.2.1.seat (id, i), ← z.2.2.1 (id, i)) : Option _).elim (pure ((), z)) fun (c, l) =>
      if l.length = n then (play r z.1 (feed c x) z.2.2.2).map fun y => ((), z.1, z.2.1, update z.2.2.1 (id, i) (some (l ++ [x])), y.2) else pure ((), z)
    match x with
    | .take id S B => pure ((do pure (← z.2.1.task id, ← z.2.2.2.1.runs[← z.2.1.seat (id, i)]?) : Option _).elim (none, z) fun (t, a) =>
        if t.old = S ∧ order t = B ∧ z.2.2.1 (id, i) = none then (some (shares a), z.1, z.2.1, update z.2.2.1 (id, i) (some []), z.2.2.2) else (none, z))
    | .seal id _ => say id 0 | .open id .. => say id 1 | .vouch id _ => say id 2
    | .passed id => pure (do
        let l ← z.2.2.1 (id, i); let e ← z.2.2.2.2.find? fun e => ∃ v, l[2]? = some (.vouch id v) ∧ e.told = code (id, v); pure (quartetAt (e.shares i)), z)

/-! ## The protocol that follows, in the form of the engine's theorem -/
variable {τ : Testing}
/-- The name and the view that a public output codes. -/
def decode (told : List Fp) : Option (Sid × Transcript Γ) := (get told).map (·.1)
/-- The state of the game over the late session, with the shares `u` in the session that the public output names. -/
def store (told : List Fp) (u : Transcript Γ → PMF (Party Γ.ρ → ℕ → Quartet)) (g : Config (scheme₂ Γ τ (late Γ))) : PMF (Config (scheme₂ Γ τ (late Γ))) :=
  (do let y ← decode told; pure (y, ← g.shared.1 y.1) : Option _).elim (pure g) fun (y, p) =>
    if p.shares = none then (u y.2).map fun x => { g with shared := (update g.shared.1 y.1 (some { p with shares := some x }), g.shared.2) } else pure g
variable (C τ) (n : Numbers) in
/-- The parties run their code for late shares. Outputs enter at the pass, and the network has no call `finish`. -/
@[reducible] def rest : Rest (setup Γ C) (Forgery (types Γ)) where
  σ := Config (scheme₂ Γ τ (late Γ))
  Z := Bytes ⊕ Ora Γ ⊕ Ora₂ Γ
  Q := Move (scheme₂ Γ τ (late Γ))
  I := (types Γ).Pub × (Party Γ.ρ → Option (State₂ Γ))
  W := Unit
  T := Unit
  V := Hashes₂ Γ
  R := Move.Reply
  ν | .inl _ => Common.unif Out | .inr (.inl z) => z.law | .inr (.inr z) => z.law
  init := (fun x => ((x.1, fun i => if i ∈ C then some (x.2.1 i) else none), ⟨⟨x.1, C.toList.map .corrupt⟩, x.2.1, x.2.2⟩)) <$> (scheme₂ Γ τ (late Γ)).setup
  answer | .ideal _ (.inl (.finish ..)), g => pure (none, g) | x, g => (model₂ Γ τ (late Γ) n.Qa n.Qs).answer x g
  takes _ _ := True
  enter _ e g := ((), ·) <$> sample (store e.told (fun _ => pure fun i => quartetAt (e.shares i)) g)
  last f g := (decide ·) <$> (model₂ Γ τ (late Γ) n.Qa n.Qs).unapproved 0 f g
/-- The shares that an account names for the honest members, and the part that they do not hold. -/
def named (a : Account (setup Γ C)) (u : Secrets) (out : Results) (j : Party Γ.ρ) : ℕ → Quartet :=
  if j ∈ a.t.old \ C then quartetAt (out.held.map fun f => Moulin.Engine.share a.t.old j (a.name u f)) else 0
def outside (a : Account (setup Γ C)) (u : Secrets) (out : Results) : ℕ → Quartet :=
  quartetAt (out.held.map fun f => Moulin.Engine.part none (a.name u f) + ∑ j ∈ a.t.old ∩ C, Moulin.Engine.share a.t.old j (a.name u f))
/-- The shares that the late session deals on such names. -/
def dealt (a : Account (setup Γ C)) (u : Secrets) (out : Results) (v : Transcript Γ) : PMF (Party Γ.ρ → ℕ → Quartet) :=
  let p : Late Γ := { set := a.t.old, order := order a.t, last := a.h }; (p.values v).map (p.dealt (· ∈ C) (outside a u out) (named a u out))
/-- The links that an account opened, and the columns that their formulas read. The view `v` fits if it has the same. -/
def Matches (a : Account (setup Γ C)) (out : Results) (v : Transcript Γ) : Prop := ∀ g < (order a.t).quartets, ∀ j : Fin 4,
  (a.seen.reverse.take (4 * (order a.t).quartets)).reverse[4 * g + j]? =
    some (out.held.getD (2 * (4 * g + j) + 1) 0 + ∑ p : Fin 4, up (v.lam p j) • out.held.getD (2 * (4 * g + p)) 0, up (v.links.getD g 0 j))
variable (C τ) (n : Numbers) in
/-- The final call of the functionality as a written program, which the engine's solvers run. On a view that does not fit the account it redraws as the functionality does. No honest member holds such a view. -/
def draw : MoulinUnaided.Engine.Draw (rest C τ n) := fun _ a u out g => ((), ·) <$> sample (store out.told (fun v => if Matches a out v then dealt a u out v else
  (given prior (a.Agrees u)).map fun u' i => quartetAt ((honestPart (a.entry u' out)).shares i)) g)

/-! ## The reductions -/
/-- The calls that a member made to the late session, in their order. -/
def spoken (p : Late Γ) (id : Sid) (i : Party Γ.ρ) : List (Run Γ) :=
  ((p.lines i).map (.seal id)).toList ++ ((p.opened i).map fun x => .open id x.1 x.2).toList ++ ((p.vouched i).map (.vouch id)).toList
/-- The links in a message. -/
def linksIn (y : List Fp) (G : ℕ) : List Four := (List.range G).map fun g j => down (y.getD (4 * g + j) 0)
/-- The desk, and for each member the count of calls that reached its run, with the message of the run at Link. -/
abbrev Coupled (Γ : Setting) (C : Finset (Party Γ.ρ)) := Desk Γ C × (Sid × Party Γ.ρ → ℕ × Option (List Four))
abbrev Both (Γ : Setting) (C : Finset (Party Γ.ρ)) : (Act (setup Γ C) ⊕ Seat Γ C) ⊕ Late.Net Γ → Type := Two (Two Act.Reply fun _ => Unit) Late.Net.Reply
variable (r : ℕ)
/-- Answers the calls of the network to the engine with shares kept back, by moves of the engine's game and calls of the late session. A seat makes the session and admits the member. A member's calls
are fed to its run when the network asks. -/
def couple (s : Crs (setup Γ C)) : (x : (deferred (engine Γ C r)).Net) → Coupled Γ C → Prog _ (Both Γ C) ((deferred (engine Γ C r)).Reply x × Coupled Γ C)
  | .inl x, z => (fun y => (y.1, y.2, z.2)) <$> (x.carry s z.1).via fun
    | .inl y => call (R := Both Γ C) (.inl (.inl y))
    | .inr y => do
      (honest y.2.2.2.old).head?.elim (pure ()) fun i₀ => call (R := Both Γ C) (.inr (.make y.1 y.2.2.2.old (order y.2.2.2) i₀))
      call (R := Both Γ C) (.inr (.admit y.1 {y.2.1})); call (R := Both Γ C) (.inl (.inr y))
  | .inr y, z => do
    let seen : Option (Late Γ) ← call (R := Both Γ C) (.inr (.look y.1))
    (do pure (← seen, ← z.1.seat y) : Option _).elim (pure (none, z)) fun (p, c) => do
      let l := spoken p y.1 y.2
      let kept ← (l.drop (z.2 y).1).foldlM (fun kept x => do
        let m : Moulin.Engine.Seen _ ← call (R := Both Γ C) (.inl (.inl (feed c x)))
        pure (if x matches .open .. then m.map (linksIn ·.1.vals p.order.quartets) else kept)) (z.2 y).2
      pure (kept, z.1, update z.2 y (l.length, kept))
variable {r} {n : Numbers}
/-- The adversary in the engine's theorem. -/
def coupled (B : Adversary (scheme₂ Γ τ (deferred (engine Γ C r))) (Forgery (types Γ))) (x : (rest C τ n).I × Crs (setup Γ C)) :
    Prog (Moulin.Engine.Move (rest C τ n).face) Moulin.Engine.Move.Reply (Forgery (types Γ)) :=
  let move (y : Move (scheme₂ Γ τ (late Γ))) : Prog (Moulin.Engine.Move (rest C τ n).face) Moulin.Engine.Move.Reply y.Reply :=
    (·.getD (match y with | .oracle z => ((rest C τ n).ν z).support_nonempty.some | .step .. | .ideal .. | .corrupt _ => none)) <$>
      call (R := Moulin.Engine.Move.Reply) (Moulin.Engine.Move.base (F := (rest C τ n).face) (.inl y))
  Prod.fst <$> (B x.1).serve (relaying C move (fun y z => (couple r x.2 y z).via fun
    | .inl (.inl y) => y.on () | .inl (.inr _) => pure () | .inr y => (·.getD y.refuse) <$> move (.ideal none (.inl y))) fun _ y z => (y.refuse, z)) ({}, fun _ => (0, none))
/-- The values of the outputs on the secrets that the simulator reads for the run `a` of the first honest member. -/
def truth (r : ℕ) (s : Crs (setup Γ C)) (a : Moulin.Engine.Run (setup Γ C)) : ℕ → Quartet :=
  let q := request (order a.dg.1); let D := Moulin.Engine.scene (rules r) s a.dg.1; let l := a.dg.2.reverse
  let val := D.values (Sum.elim (fun y => Moulin.Engine.cell (D.phase a.x y.1) y.2) 0) (a.parts (rules r) s)
  let t := (q.plan.zip ((l.drop 3).map (·.body.vals))).foldl (fun t x => Request.note x.1 x.2 t) 0
  quartetAt ((q.held (l[2]?.elim 0 (·.body.cells)) t).map fun f => f.on val + f.2)
/-- The engine's game with the functionality above it. -/
abbrev boxed (G : Setup) : Face G := ⟨Moulin.Engine.IdealCall G, Unit, Unit, Unit, (·.Reply Unit), fun _ => False, fun _ x => Coin.call x⟩
/-- The runs of the simulator, and for each seat the shares of the member with the values that its run gives. -/
abbrev Watched (Γ : Setting) (C : Finset (Party Γ.ρ)) := World (setup Γ C) × (Sid × Party Γ.ρ → (ℕ → Quartet) × (ℕ → Quartet))
/-- The engine's simulator below `couple`. At each seat it names the values less the shares of the honest members, and its final call finishes the late session. -/
def watching (r : ℕ) (s : Crs (setup Γ C)) (π : Moulin.Engine.Trapdoor (setup Γ C)) :
    (x : (Act (setup Γ C) ⊕ Seat Γ C) ⊕ Late.Net Γ) → Watched Γ C → Prog (Late.Net Γ) Late.Net.Reply (Both Γ C x × Watched Γ C)
  | .inl (.inl x), z => (fun y => (y.1, y.2, z.2)) <$>
    ((x.on (F := boxed _) ()).serve (fun y w => ofCoins (Moulin.Engine.answer (rules r) s (Moulin.Engine.hybrid (rules r) s π r) y w)) z.1).via fun
      | .base (.final a u out) => if Consistent layout [] a u out then
          (decode (Γ := Γ) out.told).elim (pure (some ())) fun y => some <$> call (R := Late.Net.Reply) (.finish y.1 (named a u out)) else pure none
      | .base (.toss ..) => pure none | .draw exact l => sample (l.pmf exact) | .enter .. => pure none
  | .inl (.inr (id, i, c, t)), z => do
    let u := update z.2 (id, i) (z.1.runs[c]?.elim 0 fun a => (shares a, truth r s a))
    call (R := Late.Net.Reply) (.name id ((honest t.old).head?.elim 0 (fun i₀ => (u (id, i₀)).2) - ∑ l ∈ t.old \ C, (u (id, l)).1))
    pure ((), z.1, u)
  | .inr x, z => (·, z) <$> call x
variable (C r) in
/-- The relay from the engine to the late session. It plants the trapdoors and runs the simulator. -/
def simulating : Relay (deferred (engine Γ C r)) where
  State := (Crs (setup Γ C) × Moulin.Engine.Trapdoor (setup Γ C)) × Coupled Γ C × Watched Γ C
  start := (lawWith (fun | .base y, _ => y.elim | .draw exact l, u => (l.pmf exact).map (·, u) | .enter .., u => pure (none, u))
    (ofCoins (do pure (← Moulin.Engine.crs, ← Moulin.Engine.trapdoor) : Moulin.Engine.Mid (bare _) _)) ()).map fun y =>
      ((y.1.1.withTrapdoor y.1.2, y.1.2), ({}, fun _ => (0, none)), ⟨[], [], [], []⟩, 0)
  net x z := (fun y => (y.1.1, z.1, y.1.2, y.2)) <$> (couple r z.1.1 x z.2.1).serve (watching r z.1.1 z.1.2) z.2.2
  own _ x z := (x.refuse, z)
variable (A : Adversary (scheme₂ Γ τ (engine Γ C r)) (Forgery (types Γ)))
/-- The adversary beside the late session. -/
def reduce : Adversary (scheme₂ Γ τ (late Γ)) (Forgery (types Γ)) := (simulating C r).run C (defer A)
variable (n) in
/-- The bound, if `x` bounds the chance over the late session. -/
def total (x : ℝ) : ℝ := let K := (draw C τ n).after layout; let B := coupled (n := n) (defer A)
  K.trapdoorTerms (rules r) B + Moulin.Engine.soundnessError r + Moulin.Engine.factor r * (K.hidingTerms (rules r) B + x)
end

/-! ## The claims -/
/-- **Lemma A5, on the layout.** The layout of each task meets all that the engine's bound asks. -/
def Fits : Prop := ∀ [Cap] Γ C (t : Task (setup Γ C)), t.Ok → (layout t).Fits t
/-- On each line pools of up to 49,152 attempts are accepted, and an accepted pool has fewer than `2¹⁷`. A full layout has the ciphertexts and pairs of Table 3 of proofs/glaze-joined.md. -/
def Room : Prop := ∀ L ∈ lines, ∀ G, let r : Request := ⟨L.chain, G, L.far, L.comb ≠ 64⟩
  (0 < G → 4 * G ≤ 49152 → r.Accepted) ∧ (r.Accepted → 4 * G < 2 ^ 17) ∧
  (G = 4096 → (r.span Kind.all, r.pairs.length) = if r.w then (2 * r.n + 22, 2 * r.n + 25) else (2 * r.n + 13, 2 * r.n + 16))
/-- **Lemma A5, on the program, and A7 (b).** On a consistent account the redraw gives independent coins of the row, solves each link for its mask, and gives
the honest members what the late session deals. -/
def Gives : Prop := ∀ [Cap] Γ C (a : Account (setup Γ C)) u out v, Γ.OnLines → Consistent layout [] a u out → Matches a out v →
  (given prior (a.Agrees u)).map (fun u' i => quartetAt ((honestPart (a.entry u' out)).shares i)) = dealt a u out v
/-- **Lemma A6, with the terms of the engine's bound.** A forger on the engine is a forger over the late session, but for the engine's terms and factor. -/
def ToSession : Prop := ∀ Γ τ C r (n : Numbers) (A : Adversary (scheme₂ Γ τ (engine Γ C r)) (Forgery (types Γ))), Γ.OnLines → #C < Γ.ρ.T →
  advantage₂ n C A ≤ total n A (advantage₂ n C (reduce A)) ∧ (Counted₂ n A → Counted₂ n.delayed (reduce A))
/-- **A name serves one order**, as the claim on the argument asks of a session. -/
def Ordered : Prop := ∀ Γ C r, (engine Γ C r).OneOrder
/-- At `2⁶⁴` runs the engine's terms that are no advantages stay under `2⁻⁶⁶`, and its factor under 1.0003. -/
def Small : Prop := ∀ r ≤ 2 ^ 64, ∀ N ≤ 128, Moulin.Engine.factor r ≤ 1.0003 ∧
  (N : ℕ) / 2 ^ 294 + Moulin.Engine.soundnessError r + Moulin.Engine.factor r * (r * 2 ^ (-135 : ℝ)) ≤ 1 / 2 ^ 66

end Glaze.Game.Joined.OnEngine
