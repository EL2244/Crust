import Cost.Statement.Nilas
import RangeKeys.Statement.Rows
/-! # Range keys, with counted reductions

`RangeKeys.Reduces` and the bound for one signer carry a forgery to forged vouches, MSIS, and one MLWE and one SelfTargetMSIS term for each
session. Here all these reductions are programs of the step machine, at the rows of the specification with ML-DSA-65 identity keys. The
programs depend on the row, the sizes, the corrupt set, the prefix of vouches and the guess, so hardness is against programs with advice of
their length. They are fixed before the price of the hash and the adversary. In the proof they play all honest parties, draw the coins of honest
dealers, and run the programs of `Cost.Statement.ShortKeys` for the guessed session. So the bound pays `1.004 · 2^-199` for finite precision at each session.

The game is the base game of `RangeKeys.Statement.Game`: static corruption, ideal channels, fresh coins in place of seeds, one list of parties,
random oracles, a drawn matrix and identity keys on ideal draws. The prefix of vouches is a constant that is fixed before the keys, where the
specification hashes the list. Deals are finite lists (`Tidy`), and no claim carries an adversary with other deals over. The further layers for seeds,
lists, shapes and digests as names need claims of their own (digests need `2^512` names, and here there are under `2^64`). SelfTargetMSIS has the form with two calls of `H`. The step to its published form is not
counted, and each session pays it: about `2^-87` in all at `2^40` sessions and `2^128` classical calls, and `2^-63` at `2^64` sessions. For the
published problem this term leads, and not the one for precision. In superposition it is void near `2^113` queries at `2^40` sessions
(`2^111` in the usual model), adds a term for a strong pseudorandom permutation, and is stated for solvers that call `H` alone, so it is not joined to these.
The only count of the solvers' own calls is their steps over `g` (`Lifts`). Runs do not depend on `g`, so the count is its limit as `g` grows, about `2^94` at the caps
of `Steps`. There the linear term of the step sums to about `2^-22` at `2^40` sessions, and passes 1 at `2^64`.

**Premises.** The solvers call random functions beside `H` (`Side`): the commitment hash `G`, or the two functions of the proof that stand for it.
They are further oracles of the solver's world, which change no advantage (`Common.Ladder.SideOracles`, and `Forgers` below), and each call pays
for the blocks of its answer. That a keyed sponge stands for them, and for `H` in the solvers of MLWE and MSIS, whose plain problems have no
oracle, is a premise with no term, in superposition too. The two parts of a pad are two streams, and a part modulo `q` is cut from its stream
as in `Cost.Statement.Nilas`. The premises of `Cost.Statement.Circuit` hold here too. -/
noncomputable section
set_option synthInstance.maxSize 8000
namespace Cost.Range
open Classical Common RangeKeys Val Circuit Shape Cost.Ladder Finset
open ShortLived (Row rows)
open _root_.Nilas (stock)
open Cost.Nilas (entries depth below)
open Data (code)

/-! ## The setting and its codes -/
/-- A row, the sizes of `Setting`, the corrupt set and the prefix of vouches. Here `n` is the number of nonces for a key (`L` in `Setting`), and `L` is the
number of passes of the identity keys' signer. -/
structure Form where (r : Row) (N U n Λ ks ny L : ℕ) (C : Finset (Fin N)) (pre : Bytes)
abbrev Form.G (F : Form) : Setting :=
  ⟨F.N, F.U, F.n, F.r.B, F.Λ, F.ks, F.ny, F.r.b, F.r.R, F.C, F.r.share, F.r.nonce, stock F.L, fun pk terms => F.pre ++ pk.encode ++ terms⟩
/-- The ranges that the programs serve. The specification's prefix, a context and a digest, has 82 bytes. -/
def Form.Ok (F : Form) : Prop := F.r ∈ rows ∧ 1 ≤ F.N ∧ F.N ≤ 128 ∧ F.U < 2 ^ 64 ∧ F.n ≤ F.r.cap ∧ F.Λ ≤ 2 ^ 13 ∧ F.ks ≤ 2 ^ 13 ∧ F.ny < 2 ^ 13 ∧
  F.L < 2 ^ 16 ∧ F.pre.length ≤ 90
variable {G : Setting}
instance {n : ℕ} : Data (Finset (Fin n)) := ⟨fun s => code fun i => decide (i ∈ s)⟩
instance : Data PK := ⟨fun k => code (k.rho, k.A, k.t1)⟩
/-- A deal lists the kept lots of each dealer up to place `ny`. A tidy deal repeats the last one from there on, so its code tells all of it. -/
def listed (d : Deal G) : Party G → Fin (G.ny + 1) → Lot G := fun i n => d.kept i n
instance : Data (Deal G) := ⟨fun d => code (d.counted, d.cm, d.key, listed d)⟩
def Tidy (d : Deal G) : Prop := ∀ i n, G.ny ≤ n → d.kept i n = d.kept i G.ny
instance : Data (Plan G) := ⟨fun π => code (π.deal, π.r, (π.P : _ → _), (π.K : _ → _), π.sum)⟩
instance : Data (Ask G) := ⟨fun
  | .deal => code (0, ()) | .take i => code (1, i) | .give i cm => code (2, i, cm) | .echoDeal d => code (3, d) | .spares => code (4, ())
  | .echoPlan π => code (5, π) | .openKey => code (6, ()) | .vouch ops terms => code (7, ops, terms) | .request v msg sum => code (8, v, msg, sum)
  | .open v => code (9, v) | .answer v ops => code (10, v, ops)⟩
instance : Data (Move G) := ⟨fun
  | .hash x => code (0, x) | .commit e op => code (1, e, op) | .ask κ l x => code (2, κ, l, x) | .sign i m => code (3, i, m)⟩
/-- The deal in the move, if it has one, is tidy. -/
def Neat : Move G → Prop | .ask _ _ (.echoDeal d) => Tidy d | .ask _ _ (.echoPlan π) => Tidy π.deal | _ => True
instance : ∀ x : Ask G, Data x.Value := fun x => by cases x <;> infer_instance
variable {F : Form}
instance [Data G.Γ.Sig] : ∀ x : Move G, Data x.Reply
  | .hash _ => inferInstanceAs (Data Out) | .commit .. => inferInstanceAs (Data (Dig × Cover G))
  | .ask _ _ x => inferInstanceAs (Data (Option x.Value)) | .sign .. => inferInstanceAs (Data (Option G.Γ.Sig))
instance : ∀ x : Move G, Nonempty x.Reply | .hash _ | .commit .. => inferInstance | .ask .. | .sign .. => ⟨none⟩
instance : Nonempty (Keys F.G) := ⟨fun _ => (default : Instance)⟩
instance instDataForgery [Data G.Γ.Sig] : Data (Forgery G) := ⟨fun f => code (f.pk, f.terms, (f.who : _ → _), f.vouches, f.msg, f.sigs)⟩
/-- The caps: `qS` moves of `w` bits beside the queries, with tidy deals, and an output of `o` bits with `m` signatures. -/
structure Caps where (qS w m o : ℕ)
def Capped (A : Adversary F.G) (x : Caps) : Prop := Asks A x.qS x.m ∧ ∀ i,
  Law.Calls (fun y => !y.isHash && (x.w < (code y).size ∨ ¬ Neat y)) (A i) 0 ∧ Leaves (fun f => (code f).size ≤ x.o) (A i)
/-- The further oracles: digests of openings, pads of digests, and `G`. -/
inductive Side (G : Setting) | cm (e : Label G) (op : Fin 17 → Fq) | pad (e : Label G) (d : Dig) | g (e : Label G) (op : Fin 17 → Fq)
abbrev Side.Ans : Side G → Type | cm .. => Dig | pad .. => Cover G | g .. => Dig × Cover G
def Side.law : (z : Side G) → PMF z.Ans | cm .. => unif _ | pad .. => unif _ | g .. => unif _
instance : Data (Side G) := ⟨fun | .cm e op => code (0, e, op) | .g e op => code (1, e, op) | .pad e d => code (2, e, d)⟩
instance : ∀ z : Side G, Data z.Ans := fun z => by cases z <;> infer_instance
/-- The calls below: `H` with these oracles, and the same with a signing oracle. -/
abbrev Plain (G : Setting) := Two (fun _ : Bytes => Out) (Side.Ans (G := G))
abbrev Signs (G : Setting) := Two (Plain G) fun _ : Bytes => Option Sig

/-! ## The costs -/
/-- A call of `j` bits pays for the permutations that absorb it and squeeze 2,050 bits. -/
def toll (g j : ℕ) : ℕ := g * (j / 1088 + 2)
/-- The library of the ladder. A call `v` below pays its toll and `more v`. The programs of the proof do not call the machine's private oracle. -/
def library (g : ℕ) (more : Val → ℕ) : Library := { (Cost.Nilas.prices g).library with
  toll := fun | .inl v => toll g v.size + more v | .inr z => toll g z.2.size }
/-- An answer with a pad is charged 61 more permutations (it needs 57 in all). That they also cover the classical work of cutting it into entries is a
premise, which is tight at `g = 2^13`. Beside a signing oracle, a request of `j` bits pays `ζ j`. -/
def long (g : ℕ) (v : Val) : ℕ := if v.fst = num 1 ∧ v.snd.fst ≠ num 0 then 61 * g else 0
def signed (g : ℕ) (ζ : ℕ → ℕ) (v : Val) : ℕ := if v.fst = num 1 then ζ v.size else long g v.snd
/-- The two parts of a pad, and a cell that is empty or holds a digest and a pad. -/
def cover (b : ℕ) : Shape := node (entries 1536 (bits 23)) (entries 1536 (bits b))
def padded (b : ℕ) : Shape := cell 0 (known (num 1)) (node (bits 513) (cover b))
/-- The state of a lattice solver: the table of `H`, the cells of the lots shown, and classical data. -/
def tables (b : ℕ) : Shape := node form (node (node (table (num 0) (padded b)) (known (num 0))) (known (num 0)))
/-- A query of `G`: a session, a dealer, a lot and an opening. -/
def commitQuery : Shape := node (known (num 1)) (node (node (bits 64) (node (bits 7) (bits 13))) (entries 17 (bits 23)))
/-- The permutations for `m` entries of the part modulo `q`, with its spare block, and for `m'` entries of `b` bits. -/
def blocks (m : ℕ) : ℕ := if m = 0 then 0 else (25 * m + 1087) / 1088 + 1
def blocks' (b m' : ℕ) : ℕ := (b * m' + 1087) / 1088
/-- The functions for digests and pads, and no other call. Each part of a pad is squeezed in order, up to the last entry that is read. -/
def sideLent (b : ℕ) : Lent where
  out j t := match j, t.left, t.right.left with
    | none, known (.num 1), known (.num 0) => some (bits 513) | none, known (.num 1), known (.num 2) => some (cover b) | _, _, _ => none
  squeeze _ t _ d := match t.right.left with | known (.num 2) => blocks (depth 1536 d.fst) + blocks' b (depth 1536 d.snd) | _ => 1
  fee _ t u d := u.reads d + match t.right.left with | known (.num 2) => 2 ^ 15 * blocks (depth 1536 d.fst) | _ => 0
/-- The units for a query of `G` that reads `m` and `m'` entries of the two parts: one read of a cell at a key of under 700 wires, two calls, and wires. -/
def commitUnits (b a g m m' : ℕ) : ℕ := (1230 + 26 * m + (b + 3) * m' + 2 * a) * a + g * (1 + max 1 (blocks m + blocks' b m')) +
  2 ^ 15 * blocks m + 4 * (26 * m + (b + 3) * m') + 2 ^ 15
section
variable {Q' : Type} (R' : Q' → Type) [Data Q'] [∀ x, Data (R' x)] (g : ℕ) (E : Library) (M : Reduction)
/-- A query of `H` (kind 0) or `G` (kind 1) goes on unchanged, as one call below, under the tags that `tag` adds. In superposition it costs 16 units
beside the price of that call. -/
def Passes (tag : Shape → Shape) (s : Val) : Prop := ∀ j < 2,
  (∀ v, ∃ w k, (tag (below j (known v))).Holds w ∧ k ≤ w.size + 16 ∧ run E M.ans (pair (pair (num j) v) s) = .ask (.inl w) fun r => .ret (r, k)) ∧
  ∀ (Λ : Lent) a t, ∀ x ∈ called Λ g none (tag (below j t)), Wired Λ a g M (known (num 0)) (node (known (num j)) t) (fun d => (x.back d).1 + 16) s
variable (F) in
/-- A classical query of `ℓ` bits costs at most a toll on `ℓ + 16` bits and `6 ℓ + 2^16` steps, and a query of `G` 64 permutations more. At
`g = 2^13` adversary and program so pay up to 12.8 times a call of `H` of one block, and 75.4 times a call of `G` whose digest alone is read, in all programs. To charge a
classical query the units of the circuits is a further premise. -/
def Quickly (s : Val) : Prop := M.Quick (Move.Reply (G := F.G)) R' E Move.isHash (2 ^ 17) (2 ^ 17)
  (fun y => toll g ((code y).size + 16) + 6 * (code y).size + 2 ^ 16 + if (code y).fst = num 1 then 64 * g else 0) s
variable (F) in
/-- The lattice solvers read tables: the prices of queries, the bits that the copies hold (a cell for each nonce and for each lot), and the bits
that a move within the caps writes to them. -/
def Reads (x : Caps) (s : Val) : Prop := Quickly F R' g E M s ∧
  (∀ a ℓ, Wired hashLent a g M (tables F.r.b) (hashQuery ℓ).right (fun d => lookUnits a g ℓ (d.cut 2050) + 16) s) ∧
  KeptTable E g M (tables F.r.b) (.comp .fst .fst) (fun y => code (.hash y : Move F.G)) s ∧
  (∀ a, Wired (sideLent F.r.b) a g M (tables F.r.b) commitQuery
    (fun d => commitUnits F.r.b a g (depth 1536 d.snd.fst) (depth 1536 d.snd.snd)) s) ∧
  Stays R' E (2 ^ 17) ((F.n + 1) * cellBits + (F.U * F.N * F.Λ + 1) * 2 ^ 18) (fun _ => ((F.N + 2) * F.Λ + 2 ^ 8) * 2 ^ 19) M (tables F.r.b)
    {y : Move F.G | ¬ y.isHash ∧ (code y).size ≤ x.w ∧ Neat y} s
variable (I' α' : Type) [Data I'] [Data α'] [Nonempty α']
abbrev around : Layer ((Rho × Mat) × Keys F.G) (Move.Reply (G := F.G)) (Forgery F.G) I' R' α' := M.layer E Move.isHash
variable (F) in
/-- The steps of each program: the one signer and the identity keys, the moves, and the last step with its pairs of signatures. -/
def steps (x : Caps) : ℕ := 2 ^ 42 + F.n * 2 ^ 36 + 2 ^ 14 * toll g (2 ^ 11) + F.N * 2 ^ 31 +
  x.qS * ((F.N + 8) * F.Λ * 2 ^ 33 + 2 ^ 42 + F.L * (2 ^ 31 + 2 ^ 6 * toll g (2 ^ 13)) + ((F.N + 2) * F.Λ + 2 ^ 8) * (2 ^ 10 * g) +
    2 ^ 7 * toll g (x.w + 2 ^ 19) + 2 ^ 14 * x.w) +
  (x.m + 1) ^ 2 * (2 ^ 31 + 2 ^ 9 * x.o + 2 ^ 4 * toll g (x.o + 2 ^ 19))
/-- Around `A`, on inputs of `2^18` bits and replies from below of `2^17` bits, the program takes at most `T` steps, each state meets `ok`, and a query
makes at most `k` calls, all of oracles that `o` marks. What the program hands to `A` has at most `(N + 1)(Λ + 2) 2^18` bits, about `2^38` at most. This is the
only bound on a reply to a move other than a query, so the adversary's cost is read at its worst over such replies of that length. `Quickly` bounds the answer to a query by `2^17` bits. -/
def Runs (A : Adversary F.G) (T : ℕ) (o : Q' → Bool) (k : ℕ) (ok : Val → Prop) : Prop :=
  M.Costs I' α' R' E Move.isHash (2 ^ 17) ((F.N + 1) * (F.Λ + 2) * 2 ^ 18) A (2 ^ 18) T ok ∧
  Law.Pointwise Move.isHash (Sum.elim o fun _ => false) k (around (F := F) R' E M I' α').host
end

/-! ## The claim -/
/-- One forger for each party, one solver of MSIS, and for each session one solver of MLWE and one of SelfTargetMSIS. -/
structure Family (F : Form) where (euf : Fin F.N → Reduction) (msis : Reduction) (key sis : Fin F.U → Reduction)
variable (S : Family F) (g : ℕ) (A : Adversary F.G) (x : Caps)
/-- The costs of all programs. For each price `ζ` that does not fall with the length of a request, a forger pays as for `qS` requests of `w + 3` bits, so it makes no more and no longer ones. -/
def Costed : Prop := let E := library g (long g); let T := steps F g x
  (∀ i, ∀ ζ, Monotone ζ → let E := library g (signed g ζ)
    Runs (Signs F.G) E (S.euf i) Instance (Bytes × Sig) A (T + x.qS * ζ (x.w + 3)) Sum.isLeft 1 fun s =>
      Quickly F (Signs F.G) g E (S.euf i) s ∧ Passes g E (S.euf i) (node (known (num 0))) s) ∧
  (Runs (Plain F.G) E S.msis (Rho × Mat) (Vec 5 Fq × Vec 6 Fq) A T (fun _ => true) 1 fun s =>
    Quickly F (Plain F.G) g E S.msis s ∧ Passes g E S.msis id s) ∧
  ∀ τ, Runs (Plain F.G) E (S.key τ) Instance Prop A T (fun _ => true) 2 (Reads F (Plain F.G) g E (S.key τ) x) ∧
    Runs (Plain F.G) E (S.sis τ) Instance World.Target A T (fun _ => true) 2 (Reads F (Plain F.G) g E (S.sis τ) x)
/-- The forged vouches, and MSIS if two signatures may be output. -/
def outside : ℝ := let W := World.romWith (Side.law (G := F.G))
  ∑ i ∈ F.Cᶜ, W.euf65 false F.L ((around (Signs F.G) (library g (signed g 0)) (S.euf i) Instance (Bytes × Sig)).run A) +
    if x.m ≤ 1 then 0 else W.msis65 ((around (Plain F.G) (library g (long g)) S.msis (Rho × Mat) _).run A)
/-- MLWE and SelfTargetMSIS for the session `τ`. -/
def lattice (τ : Fin F.U) : ℝ := let W := World.romWith (Side.law (G := F.G)); let E := library g (long g)
  W.mlwe65 (fun a t => (around (Plain F.G) E (S.key τ) Instance Prop).run A (a, t)) +
    W.stmsis65 fun a t => (around (Plain F.G) E (S.sis τ) Instance _).run A (a, t)
/-- **Range keys.** With at most `f` corrupt parties, programs of at most `2^25` symbols stand in the bound, for adversaries whose deals are tidy. The adversary's queries enter through the
rules `v` alone, so it may be classical or the shadow of a quantum adversary (`Common.Hop.RulesMeet` and `Lifts`). -/
def Unforgeable : Prop := ∀ F : Form, F.Ok → #F.C ≤ F.G.f → ∃ S : Family F,
  (∀ i, (S.euf i).size ≤ 2 ^ 20) ∧ S.msis.size ≤ 2 ^ 20 ∧ (∀ τ, (S.key τ).size ≤ 2 ^ 25 ∧ (S.sis τ).size ≤ 2 ^ 25) ∧
  ∀ g x (A : Adversary F.G), Capped A x → Costed S g A x ∧ ∀ v : Rules, v.Bounds Move.isHash A → let c := F.G.extra (2 * F.L + 4) x.qS x.m
    chance A Ending.Forged ≤ outside S g A x + F.G.lift v c (∑ τ, ((v.under (max · 2) c).set 1 (4 * F.n + 8 * x.m + 4) F.n (F.n * (16 / 2 ^ 1000)) +
      1.004 * (lattice S g A τ + 1 / 2 ^ 199)))
/-- Take a permutation priced at up to `2^20` steps, 1,000 passes, `2^64` moves of `2^30` bits (a deal of 128 dealers with `2^13` lots each), and 8,192
signatures in `2^29` bits. Each program then takes under `2^118` steps, in all ranges of `Form.Ok`, and under `2^113` for 25 parties with `2^10` lots
and moves of `2^24` bits. Each query is priced apart. Every move is charged as the dearest one, which opens all spare lots of a session. At `2^40`
sessions the copies hold under `2^79` bits, at over `2^11` bits a slot, and the term for precision sums to `2^-159`. If an advantage is at most the work over `2^λ`,
also for a decision problem and for advantages under `2^-40`, the bound on the sum over these sessions is about `2^(157.3 - λ)` in steps for each solver,
before any query. If that rule holds for the square of the advantage alone, the sum is void below `λ = 198`. The forgers are summed over up to 128 parties. -/
def Steps : Prop := ∀ F : Form, F.Ok → F.L ≤ 1000 → ∀ g ≤ 2 ^ 20, steps F g ⟨2 ^ 64, 2 ^ 30, 2 ^ 13, 2 ^ 29⟩ ≤ 2 ^ 118 ∧
  (F.N ≤ 25 → F.Λ ≤ 2 ^ 10 → steps F g ⟨2 ^ 64, 2 ^ 24, 2 ^ 13, 2 ^ 29⟩ ≤ 2 ^ 113) ∧
  (F.U ≤ 2 ^ 40 → (F.n + 1) * cellBits + (F.U * F.N * F.Λ + 1) * 2 ^ 18 ≤ 2 ^ 79)
/-- **The factor on a query** in superposition, at a permutation of 148,000 units and addresses of 73 bits, which serve up to `2^40` sessions.
Sessions are named by 64 bits (512 bits would give about 12.9, 10.8 and 8.0 below), and a query of `G` fits one block. Its own call
squeezes the digest and the entries that it reads, at 24 and `b` bits each. With two passes of the routine, adversary and lattice solver pay at most
12.5 times this call, 10.4 times if it reads the part of a key lot alone, and 7.6 times for a nonce lot. On `H` they pay at most 5.4 times the call if the
adversary absorbs each query anew, and `Ladder.FactorKept` gives the lattice solvers' factors on kept states (up to 16.2). A query that is passed on costs at most 3.001
times the price `p` of the call on the same code, where `p` is at least one permutation and is taken as the adversary's own price. Not counted: kept states
in the forgers and the solver of MSIS. A cheaper permutation gives larger factors. -/
def Factor : Prop := (∀ r ∈ rows, ∀ m m', let own := 148000 * ((512 + 24 * m + r.b * m' + 1087) / 1088); let f := 10 * (own + 2 * commitUnits r.b 73 148000 m m')
    f ≤ 125 * own ∧ (m' = 0 → f ≤ 104 * own) ∧ (m = 0 → f ≤ 76 * own)) ∧
  (∀ n, ∀ r ≤ 2050, let own := 148000 * (8 * n / 1088 + max 1 ((r + 1086) / 1088))
    10 * (own + 2 * (lookUnits 73 148000 (8 * n) r + 16)) ≤ 54 * own) ∧ ∀ p ≥ 148000, 1000 * (p + 2 * (p + 16)) ≤ 3001 * p
/-- The shapes of queries hold their codes, and the lent shapes hold the answers. -/
def Shapes : Prop := ∀ F : Form, F.Ok → ∀ E, (sideLent F.r.b).Fits (Plain F.G) E (2 ^ 17) ∧ hashLent.Fits (Plain F.G) E (2 ^ 17) ∧
  (∀ ℓ (x : Bytes), 8 * x.length ≤ ℓ → (hashQuery ℓ).right.Holds (code (.hash x : Move F.G))) ∧ ∀ e op, commitQuery.Holds (code (.commit e op : Move F.G))
/-- The codes are one to one (on moves with tidy deals), and inputs, answers and signatures fit the bounds of `Runs`. -/
def Codes : Prop := ∀ F : Form, F.Ok → Set.InjOn (code (α := Move F.G)) {y | Neat y} ∧ (∀ y : Move F.G, Function.Injective (code (α := y.Reply))) ∧
  Function.Injective (code (α := Forgery F.G)) ∧ Function.Injective (code (α := Side F.G)) ∧ (∀ z, Function.Injective (code (α := Signs F.G z))) ∧
  (∀ i : Instance, (code i).size ≤ 2 ^ 18) ∧ (∀ a : Rho × Mat, (code a).size ≤ 2 ^ 18) ∧ (∀ z (y : Plain F.G z), (code y).size ≤ 2 ^ 17) ∧
  ∀ sk m, Leaves (fun o : Option Sig => (code o).size ≤ 2 ^ 17) ((stock F.L).sign sk m)
/-- A forger with further oracles is a forger with `H` alone, which draws their answers. -/
def Forgers : Prop := ∀ (F : Form) (B : Instance → Prog _ (Signs F.G) (Bytes × Sig)),
  (World.romWith (Side.law (G := F.G))).euf65 false F.L B = World.rom.euf65 false F.L fun pk => aside Side.law ((B pk).via fun
    | .inl (.inl y) => call (R := Two (Two _ _) Side.Ans) (.inl (.inl y)) | .inl (.inr z) => call (R := Two (Two _ _) Side.Ans) (.inr z)
    | .inr m => call (R := Two (Two _ fun _ => Option Sig) Side.Ans) (.inl (.inr m)))
/-- **Quantum adversaries.** Around them each program is a quantum program with the same queries and layers, and the bounds on steps and circuits hold in
each state that can occur. In the usual model, for an adversary whose routines make `j` calls, a program makes at most `2 j k` queries and layers for
each of its own, with `k = 2` for the lattice solvers and `k = 1` else. `Superposed.Coded` and `Codes` give the codes that `Unrolls` asks for. -/
def Lifts : Prop := ∀ (F : Form) (Q' I' α' : Type) (R' : Q' → Type) [Data Q'] [∀ x, Data (R' x)] [Data I'] [Data α'] [Nonempty α'] (M : Reduction)
  (A : Quantum.Attacker ((Rho × Mat) × Keys F.G) (Move F.G) Move.Reply (Forgery F.G)) more o k ok (g T j q d h : ℕ) (i : I'),
  0 < g → (code i).size ≤ 2 ^ 18 → A.Caps Move.isHash j q d h → let E := library g more; Runs R' E M I' α' A.shadow T o k ok → let n := T / g + k * h
    Superposed.Lifted α' R' E M Move.isHash A i o k j q d ∧ Superposed.Lives α' R' E (2 ^ 17) (fun _ => true) M Move.isHash A i ok n ∧
    Superposed.Unrolls α' R' E (2 ^ 17) (Sum.elim o fun _ => false) M Move.isHash A i (2 * (j * k) * q) (2 * (j * k) * d) n
end Cost.Range
