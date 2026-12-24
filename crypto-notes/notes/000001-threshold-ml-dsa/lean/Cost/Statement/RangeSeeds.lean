import Cost.Statement.RangeKeys
import RangeKeys.Statement.DrawBack
/-! # Range keys with seeds and scores, with counted reductions

`RangeKeys.Statement.Full` adds seeds, masks and scores to the base game (lean/RangeKeys/Statement/Game.lean), and `toBase` plays them. Here the game has the specification's sampler
(`Sampler.dealing`), and each program of `Cost.Statement.RangeKeys` runs under a program for `toBase`. At a request for shares of seeds, the program
draws for each spare lot uniform blocks among those that give its vector. It does so in the manner of `Sampler.back`, from tables of counts that it
computes at the start, on the library's exact draw below a bound of up to 641 bits. So the draw adds no term here. On coins it is exact in expected
time alone, and no term pays for cutting it off. These requests are dear and have a cap of their own.

The other limits and premises of `Cost.Statement.RangeKeys` stay, and those of the game are added. Seeds, masks and coefficients are fresh coins. The
specification expands seeds and masks from a fresh seed of 64 bytes and a lasting secret of 32, and coefficients from secrets of 32 bytes. A guess of
one 32-byte secret is not counted: it gains `2^-128` at `2^128` classical calls, above the term for precision, and `2^-62` at `2^128` quantum calls in `2^64` layers. Weights are named once for each dealing. `G_draw` answers by parsed values, so the bytes that
spell an opening are neither drawn nor priced. Lists, shapes and digests as names are not counted here. `G_draw` is one more further oracle
(`More.draw`), under the same premise of a keyed sponge. Its answer is priced as three streams: the blocks of the first part, those of the second, and
the opening, which is cut from its stream as a pad modulo `q` is. That the toll also covers laying out its 1.65 million bits is a premise. The toll
has four spare permutations, so at one step a bit the premise holds from about `g = 2^18.7`. At `g = 2^13` it is 50 times short, and the price of an answer
would rise by 0.2 bits. The specification holds one stream, in another order and with the blocks that have weights alone. All four kinds of solver read a table of the seeds
shown, in superposition too. The witnesses win by an identity secret, and no control shows that a lattice term is needed. -/
noncomputable section
set_option synthInstance.maxSize 8000
namespace Cost.Range.Seeds
open Classical Common RangeKeys Val Circuit Shape Cost.Ladder Finset
open ShortLived (rows)
open RangeKeys.Sampler (Blocks dealing)
open Cost.Nilas (entries depth below)
open Data (code)
variable {G : Setting} {X : Full.Dealing G} {F : Form} {k : ℕ}

/-! ## Codes -/
/-- The dealing of a form, with `k` repeats of the test of degree. -/
abbrev deals (F : Form) (k : ℕ) : Full.Dealing F.G := dealing F.G F.r k
/-- Weights are coded by their matrix: the masks that they give each entry of a seed, an opening and a vector. -/
def matrix (φ : Full.Weights G X) (b : Lot G) : (Fin 17 → Full.Mask X) × (Fin 17 → Full.Mask X) × (Fin (5 * 256) → Full.Mask X) :=
  (fun i => φ (Pi.single b (Pi.single i 1, 0)), fun i => φ (Pi.single b (0, Pi.single i 1, 0)), fun i => φ (Pi.single b (0, 0, Pi.single i 1)))
instance : Data (Full.Weights G X) := ⟨fun φ => code (matrix φ)⟩
instance : Data (Full.Move G X) := ⟨fun
  | .base x => code (0, x) | .draw e σ => code (1, e, σ) | .points κ i => code (2, κ, i) | .seeds κ l => code (3, Move.ask κ l .spares) | .scores κ i φ => code (4, κ, i, φ)⟩
instance {r} : Data (dealing G r k).Bits := inferInstanceAs (Data Blocks)
instance [Data X.Bits] [Data G.Γ.Sig] : ∀ x : Full.Move G X, Data x.Reply := fun x => by cases x <;> infer_instance
instance : ∀ x : Full.Move G X, Nonempty x.Reply := fun x => by cases x <;> infer_instance
def Neat : Full.Move G X → Prop | .base x => Range.Neat x | _ => True
def isSeeds : Full.Move G X → Bool | .seeds .. => true | _ => false
/-- The caps of lean/Cost/Statement/RangeKeys.lean, and `c` requests for shares of seeds. -/
structure Caps extends Range.Caps where (c : ℕ)
/-- The adversary keeps these caps, with tidy deals. -/
def Capped (A : Full.Adversary F.G (deals F k)) (x : Caps) : Prop := Full.Asks A x.qS x.m ∧ ∀ i, Law.Calls isSeeds (A i) x.c ∧
  Law.Calls (fun y => !y.isHash && (x.w < (code y).size ∨ ¬ Neat y)) (A i) 0 ∧ Leaves (fun f => (code f).size ≤ x.o) (A i)
/-- The further oracles of lean/Cost/Statement/RangeKeys.lean, and `G_draw`. -/
inductive More (G : Setting) | side (z : Side G) | draw (e : Label G) (σ : Fin 17 → Fq)
abbrev More.Ans : More G → Type | side z => z.Ans | draw .. => Blocks × (Fin 17 → Fq)
def More.law : (z : More G) → PMF z.Ans | side z => z.law | draw .. => unif _
instance : Data (More G) := ⟨fun | .side z => code z | .draw e σ => code (3, e, σ)⟩
instance : ∀ z : More G, Data z.Ans := fun z => by cases z <;> infer_instance
abbrev Plain (G : Setting) := Two (fun _ : Bytes => Out) (More.Ans (G := G))
abbrev Signs (G : Setting) := Two (Plain G) fun _ : Bytes => Option Sig

/-! ## The costs -/
/-- An answer of `G_draw` is charged 1,480 more permutations. It needs 1,478 in all. -/
def longer (g : ℕ) (v : Val) : ℕ := if v.fst = num 1 ∧ v.snd.fst = num 3 then 1480 * g else long g v
def signed (g : ℕ) (ζ : ℕ → ℕ) (v : Val) : ℕ := if v.fst = num 1 then ζ v.size else longer g v.snd
/-- An answer of `G_draw`, a cell that is empty or holds one, and the table of such cells beside a state of the form `φ`. -/
def drawn : Shape := node (node (entries 1280 (entries 5 (bits 129))) (entries 1536 (entries 4 (bits 129)))) (entries 17 (bits 23))
def seeded : Shape := cell 0 (known (num 1)) drawn
def atop (φ : Shape) : Shape := node (node (table (num 0) seeded) (known (num 0))) φ
/-- The entries of the three streams, up to the last that is read, and the permutations for them. -/
def reach (d : Need) : ℕ × ℕ × ℕ := (depth 1280 d.fst.fst, depth 1536 d.fst.snd, depth 17 d.snd)
def streams (m : ℕ × ℕ × ℕ) : ℕ := blocks' 640 m.1 + blocks' 512 m.2.1 + blocks m.2.2
/-- The function `G_draw`, and no other call. -/
def drawLent : Lent where
  out j t := match j, t.left, t.right.left with | none, known (.num 1), known (.num 3) => some drawn | _, _, _ => none
  squeeze _ _ _ d := streams (reach d)
  fee _ _ u d := u.reads d + 2 ^ 15 * blocks (reach d).2.2
/-- The units for a query of `G_draw`: one read of a cell, one call, and wires. -/
def drawUnits (a g : ℕ) (m : ℕ × ℕ × ℕ) : ℕ := let w := 662 * m.1 + 530 * m.2.1 + 26 * m.2.2
  (1230 + w + 2 * a) * a + g * max 1 (streams m) + 2 ^ 15 * blocks m.2.2 + 4 * w + 125000
section
variable {Q' : Type} (R' : Q' → Type) [Data Q'] [∀ x, Data (R' x)] (g : ℕ) (E : Library) (M : Reduction) (φ : Shape)
/-- A query of `H` (kind 0) or `G` (kind 1) goes on unchanged, under the tags that `tag` adds, for 32 units beside the price of that call. -/
def Passes (tag : Shape → Shape) (s : Val) : Prop := ∀ j < 2,
  (∀ v, ∃ w n, (tag (below j (known v))).Holds w ∧ n ≤ w.size + 32 ∧ run E M.ans (pair (pair (num 0) (pair (num j) v)) s) = .ask (.inl w) fun r => .ret (r, n)) ∧
  ∀ (Λ : Lent) a t, ∀ x ∈ called Λ g none (tag (below j t)), Wired Λ a g M (atop (known (num 0))) (node (known (num 0)) (node (known (num j)) t)) (fun d => (x.back d).1 + 32) s
variable (F k) in
/-- What all solvers meet, in states of the form `atop φ`: the price of a classical query, the units for `G_draw` (under the lent function `Λ`), the bits
that the copies hold (`room` beside a cell for each lot), and the bits that a move within the caps writes, bounded alike for all moves. A classical query
of `G_draw` is charged its whole answer, about 1,500 times a call of one block. -/
def Seeded (Λ : Lent) (room : ℕ) (x : Caps) (s : Val) : Prop :=
  M.Quick (Full.Move.Reply (G := F.G) (X := deals F k)) R' E Full.Move.isHash (2 ^ 21) (2 ^ 21)
    (fun y => toll g ((code y).size + 16) + 6 * (code y).size + 2 ^ 16 + 16 + if (code y).fst = num 1 then 1482 * g else if (code y).snd.fst = num 1 then 64 * g else 0) s ∧
  (∀ a, Wired Λ a g M (atop φ) commitQuery (fun d => drawUnits a g (reach d)) s) ∧
  Stays R' E (2 ^ 21) (room + (F.U * F.N * F.Λ + 1) * 2 ^ 22) (fun _ => ((F.N + 2) * F.Λ + 2 ^ 8) * 2 ^ 24) M (atop φ)
    {y : Full.Move F.G (deals F k) | ¬ y.isHash ∧ (code y).size ≤ x.w ∧ Neat y} s
variable (F k) in
/-- The lattice solvers also read the tables of lean/Cost/Statement/RangeKeys.lean. -/
def Reads (x : Caps) (s : Val) : Prop := let φ := tables F.r.b
  Seeded F k R' g E M φ drawLent ((F.n + 1) * cellBits + (F.U * F.N * F.Λ + 1) * 2 ^ 18) x s ∧
  (∀ a ℓ, Wired hashLent a g M (atop φ) (node (known (num 0)) (hashQuery ℓ).right) (fun d => lookUnits a g ℓ (d.cut 2050) + 32) s) ∧
  KeptTable E g M (atop φ) (.comp .fst (.comp .fst .snd)) (fun y => code (.base (.hash y) : Full.Move F.G (deals F k))) s ∧
  ∀ a, Wired (sideLent F.r.b) a g M (atop φ) (node (known (num 0)) commitQuery) (fun d => commitUnits F.r.b a g (depth 1536 d.snd.fst) (depth 1536 d.snd.snd) + 16) s
variable (I' α' : Type) [Data I'] [Data α'] [Nonempty α']
abbrev around : Layer ((Rho × Mat) × Keys F.G) (Full.Move.Reply (G := F.G) (X := deals F k)) (Forgery F.G) I' R' α' := M.layer E Full.Move.isHash
variable (F) in
/-- The steps of lean/Cost/Statement/RangeKeys.lean, the tables of counts, the work of the layer at each move, and the draws of blocks for all spare lots of a request. -/
def steps (x : Caps) : ℕ := Range.steps F g x.toCaps + 2 ^ 48 + 2 * x.o + x.qS * (F.Λ * 2 ^ 32 + 2 ^ 30 + 2 ^ 7 * x.w) + x.c * (F.N * F.Λ * 2 ^ 39)
/-- `Range.Runs`, with replies from below of `2^21` bits. -/
def Runs (A : Full.Adversary F.G (deals F k)) (T : ℕ) (o : Q' → Bool) (n : ℕ) (ok : Val → Prop) : Prop :=
  M.Costs I' α' R' E Full.Move.isHash (2 ^ 21) ((F.N + 1) * (F.Λ + 2) * 2 ^ 18) A (2 ^ 18) T ok ∧
  Law.Pointwise Full.Move.isHash (Sum.elim o fun _ => false) n (around (F := F) (k := k) R' E M I' α').host
end
/-- The function `Λ` for calls under the tag 0, which the forgers put before each call of an oracle. -/
def tagged (Λ : Lent) : Lent := ⟨fun j t => if t.left = known (num 0) then Λ.out j t.right else none, fun j t => Λ.squeeze j t.right, fun j t => Λ.fee j t.right⟩

/-! ## The claim -/
variable (S : Family F) (g : ℕ) (A : Full.Adversary F.G (deals F k)) (x : Caps)
/-- The costs of all programs, as in `Range.Costed`. -/
def Costed : Prop := let E := library g (longer g); let T := steps F g x; let bare := known (num 0)
  (∀ i, ∀ ζ, Monotone ζ → let E := library g (signed g ζ)
    Runs (Signs F.G) E (S.euf i) Instance (Bytes × Sig) A (T + x.qS * ζ (x.w + 3)) Sum.isLeft 1 fun s =>
      Seeded F k (Signs F.G) g E (S.euf i) bare (tagged drawLent) 0 x s ∧ Passes g E (S.euf i) (Shape.node bare) s) ∧
  (Runs (Plain F.G) E S.msis (Rho × Mat) (Vec 5 Fq × Vec 6 Fq) A T (fun _ => true) 1 fun s =>
    Seeded F k (Plain F.G) g E S.msis bare drawLent 0 x s ∧ Passes g E S.msis id s) ∧
  ∀ τ, Runs (Plain F.G) E (S.key τ) Instance Prop A T (fun _ => true) 2 (Reads F k (Plain F.G) g E (S.key τ) x) ∧
    Runs (Plain F.G) E (S.sis τ) Instance World.Target A T (fun _ => true) 2 (Reads F k (Plain F.G) g E (S.sis τ) x)
/-- The terms of `Range.outside` and `Range.lattice`, with `G_draw` among the further oracles. -/
def outside : ℝ := let W := World.romWith (More.law (G := F.G))
  ∑ i ∈ F.Cᶜ, W.euf65 false F.L ((around (Signs F.G) (library g (signed g 0)) (S.euf i) Instance (Bytes × Sig)).run A) +
    if x.m ≤ 1 then 0 else W.msis65 ((around (Plain F.G) (library g (longer g)) S.msis (Rho × Mat) _).run A)
def lattice (τ : Fin F.U) : ℝ := let W := World.romWith (More.law (G := F.G)); let E := library g (longer g)
  W.mlwe65 (fun a t => (around (Plain F.G) E (S.key τ) Instance Prop).run A (a, t)) +
    W.stmsis65 fun a t => (around (Plain F.G) E (S.sis τ) Instance _).run A (a, t)
/-- **Range keys with seeds and scores.** At the rows, with at most `f` corrupt parties, up to 16 repeats and capped moves with tidy deals, programs of at most
`2^25` symbols stand in the bound of `Full.Unforgeable`, at the factor 1.004 and with `1.004 · 2^-199` for each session. Two lots a dealer make the bound on
values for the adversary reach `2^21` bits. -/
def Unforgeable : Prop := ∀ (F : Form) k, F.Ok → 2 ≤ F.Λ → k ≤ 16 → #F.C ≤ F.G.f → ∃ S : Family F,
  (∀ i, (S.euf i).size ≤ 2 ^ 22) ∧ S.msis.size ≤ 2 ^ 22 ∧ (∀ τ, (S.key τ).size ≤ 2 ^ 25 ∧ (S.sis τ).size ≤ 2 ^ 25) ∧
  ∀ g x (A : Full.Adversary F.G (deals F k)), Capped A x → Costed S g A x ∧ ∀ v : Rules, v.Bounds Full.Move.isHash A →
    let c := F.G.extra (2 * F.L + 4) x.qS x.m
    Full.chance A Ending.Forged ≤ Full.lift F.G v (outside S g A x + F.G.lift v c (∑ τ, ((v.under (max · 2) c).set 1 (4 * F.n + 8 * x.m + 4) F.n
      (F.n * (16 / 2 ^ 1000)) + 1.004 * (lattice S g A τ + 1 / 2 ^ 199))))
/-- Take the caps of `Range.Steps`, but moves of `2^33` bits, which hold any weights for `2^13` lots and 16 repeats. The game answers a request for seeds again
and again, so all `2^64` moves may be such requests, and each program then takes under `2^124` steps. An adversary that sends `2^47` of them, one for each of 128
parties in `2^40` sessions, is met in under `2^118` steps, but no claim carries other adversaries to this cap. At 207 lots and moves of `2^26` bits, as in the
specification's defaults for 128 parties and 8 repeats, the figures are `2^118` and `2^113`. At `2^40` sessions the copies hold under `2^83` bits, at over `2^11` bits a slot.
Under the rule of `Range.Steps` the sum over these sessions is about `2^(163 - λ)` for each solver (`2^(157.4 - λ)` at `2^47` requests). If that rule holds for the
square of the advantage alone, the sum is void up to `λ = 203`. At `λ = 203.8` it is about `2^-40.8` under the first reading and `2^-0.4` under the second.
The draw back is charged at each request, not once for each lot. Runs do not depend on `g`, so a solver makes under `2^95` calls of its own (steps over `g` at
`g = 2^40`). In superposition (`Lifts`) the linear term of the uncounted step to the published SelfTargetMSIS then sums to about `2^-21` at `2^40` sessions, and passes 1
at `2^64`. For classical adversaries these calls cost about `2^-120`. -/
def Steps : Prop := ∀ F : Form, F.Ok → F.L ≤ 1000 → (∀ g ≤ 2 ^ 20, steps F g ⟨⟨2 ^ 64, 2 ^ 33, 2 ^ 13, 2 ^ 29⟩, 2 ^ 64⟩ ≤ 2 ^ 124 ∧
    steps F g ⟨⟨2 ^ 64, 2 ^ 33, 2 ^ 13, 2 ^ 29⟩, 2 ^ 47⟩ ≤ 2 ^ 118 ∧ (F.Λ ≤ 207 → steps F g ⟨⟨2 ^ 64, 2 ^ 26, 2 ^ 13, 2 ^ 29⟩, 2 ^ 64⟩ ≤ 2 ^ 118 ∧
      steps F g ⟨⟨2 ^ 64, 2 ^ 26, 2 ^ 13, 2 ^ 29⟩, 2 ^ 47⟩ ≤ 2 ^ 113)) ∧
  steps F (2 ^ 40) ⟨⟨2 ^ 64, 2 ^ 33, 2 ^ 13, 2 ^ 29⟩, 2 ^ 64⟩ ≤ 2 ^ 95 * 2 ^ 40 ∧
  (F.U ≤ 2 ^ 40 → (F.n + 1) * cellBits + (F.U * F.N * F.Λ + 1) * 2 ^ 18 + (F.U * F.N * F.Λ + 1) * 2 ^ 22 ≤ 2 ^ 83) ∧
  ∀ k ≤ 16, ∀ κ i φ, (code (.scores κ i φ : Full.Move F.G (deals F k))).size ≤ 2 ^ 33
/-- **The factor on a query** in superposition, at a permutation of 148,000 units, addresses of 73 bits (up to `2^40` sessions) and names of 64 bits. A query
of `G_draw` fits one block. In the specification's order one block of 128 bits reaches an entry. With two passes of the routine, adversary and solver then
pay at most 22.3 times a call that reads no opening (about 22.7 at names of 64 bytes), and 8.1 times one that reads the opening, which comes after 663
permutations or more. For calls that squeeze whole entries in the order of this file, which no code runs, the factors are 12.1, and 7.2 with no opening.
The depth of a read is fixed at the query, and later squeezes from a kept state are not counted: if the solver lays out the whole answer at the first
call, one permutation of the adversary costs up to 4,691 times as much. The other factors are those of `Range.Factor`: in the lattice solvers 12.5 on `G` and 5.4 on
a query of `H` that is absorbed anew (`Ladder.FactorKept` for kept states), and 3.001 on a query that is passed on, for which kept states are not counted. A
cheaper permutation gives larger factors. -/
def Factor : Prop := (∀ m m', let own := 148000 * max 1 ((128 * (m + m') + 960) / 1088); 10 * (own + 2 * drawUnits 73 148000 (m, m', 0)) ≤ 223 * own) ∧
  (∀ m ≤ 1280, ∀ m' ≤ 1536, ∀ o ≤ 17, let u := 2 * drawUnits 73 148000 (m, m', o); 10 * (148000 * 663 + u) ≤ 81 * (148000 * 663) ∧ 148000 + u ≤ 4691 * 148000) ∧
  (∀ m : ℕ × ℕ × ℕ, let own := 148000 * max 1 ((640 * m.1 + 512 * m.2.1 + 23 * m.2.2 + 1087) / 1088); let f := 10 * (own + 2 * drawUnits 73 148000 m)
    m.2.2 ≤ 17 → f ≤ 121 * own ∧ (m.2.2 = 0 → f ≤ 72 * own)) ∧
  (∀ r ∈ rows, ∀ m m', let own := 148000 * ((512 + 24 * m + r.b * m' + 1087) / 1088); 10 * (own + 2 * (commitUnits r.b 73 148000 m m' + 16)) ≤ 125 * own) ∧
  (∀ n, ∀ r ≤ 2050, let own := 148000 * (8 * n / 1088 + max 1 ((r + 1086) / 1088)); 10 * (own + 2 * (lookUnits 73 148000 (8 * n) r + 32)) ≤ 54 * own) ∧
  ∀ p ≥ 148000, 1000 * (p + 2 * (p + 32)) ≤ 3001 * p
/-- The shapes of queries hold their codes, and the lent shapes hold the answers. -/
def Shapes : Prop := ∀ (F : Form) k, F.Ok → ∀ E, drawLent.Fits (Plain F.G) E (2 ^ 21) ∧ (tagged drawLent).Fits (Signs F.G) E (2 ^ 21) ∧
  (sideLent F.r.b).Fits (Plain F.G) E (2 ^ 21) ∧ hashLent.Fits (Plain F.G) E (2 ^ 21) ∧ (∀ e σ, commitQuery.Holds (code (.draw e σ : Full.Move F.G (deals F k)))) ∧
  ∀ t (y : Move F.G), t.Holds (code y) → (Shape.node (known (num 0)) t).Holds (code (.base y : Full.Move F.G (deals F k)))
/-- The codes are one to one (on moves with tidy deals), and answers fit the bound of `Runs`. `Range.Codes` covers inputs, signatures and forgeries. -/
def Codes : Prop := ∀ (F : Form) k, F.Ok → Set.InjOn (code (α := Full.Move F.G (deals F k))) {y | Neat y} ∧
  (∀ y : Full.Move F.G (deals F k), Function.Injective (code (α := y.Reply))) ∧ Function.Injective (code (α := More F.G)) ∧
  (∀ z, Function.Injective (code (α := Signs F.G z))) ∧ ∀ z (y : Plain F.G z), (code y).size ≤ 2 ^ 21
/-- A forger with further oracles is a forger with `H` alone, which draws their answers. -/
def Forgers : Prop := ∀ (G : Setting) L (B : Instance → Prog _ (Signs G) (Bytes × Sig)),
  (World.romWith (More.law (G := G))).euf65 false L B = World.rom.euf65 false L fun pk => aside More.law ((B pk).via fun
    | .inl (.inl y) => call (R := Two (Two _ _) More.Ans) (.inl (.inl y)) | .inl (.inr z) => call (R := Two (Two _ _) More.Ans) (.inr z)
    | .inr m => call (R := Two (Two _ fun _ => Option Sig) More.Ans) (.inl (.inr m)))
/-- **Quantum adversaries**, as in `Range.Lifts`. -/
def Lifts : Prop := ∀ (F : Form) (k : ℕ) (Q' I' α' : Type) (R' : Q' → Type) [Data Q'] [∀ x, Data (R' x)] [Data I'] [Data α'] [Nonempty α'] (M : Reduction)
  (A : Quantum.Attacker ((Rho × Mat) × Keys F.G) (Full.Move F.G (deals F k)) Full.Move.Reply (Forgery F.G)) more o m ok (g T j q d h : ℕ) (i : I'),
  0 < g → (code i).size ≤ 2 ^ 18 → A.Caps Full.Move.isHash j q d h → let E := library g more; Runs R' E M I' α' A.shadow T o m ok → let n := T / g + m * h
    Superposed.Lifted α' R' E M Full.Move.isHash A i o m j q d ∧ Superposed.Lives α' R' E (2 ^ 21) (fun _ => true) M Full.Move.isHash A i ok n ∧
    Superposed.Unrolls α' R' E (2 ^ 21) (Sum.elim o fun _ => false) M Full.Move.isHash A i (2 * (j * m) * q) (2 * (j * m) * d) n
end Cost.Range.Seeds
