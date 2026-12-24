import Cost.Statement.ShortKeys
import Cost.Statement.Terms
import Nilas.Statement.Rows
/-! # Nilas, with counted reductions

Nilas is the design of the folder `Nilas`. `Nilas.BoundRules` bounds a forgery by forgeries of identity keys, MSIS, and one MLWE and one
SelfTargetMSIS term for each Offer. Here all these reductions are programs of the step machine, at the rows of the specification with
ML-DSA-65 identity keys. The programs depend on the row, the threshold, the passes `L`, the numbers of parties and Offers and the guess,
so hardness is against programs with advice of their length. They are fixed before the price of the hash and the adversary. In the
proof they play all honest parties, and the lattice solvers run the programs of `Cost.Statement.ShortKeys` for the guessed run. So the
bound pays `2^-199` for finite precision at each Offer. The game, its limits and the identity keys (ideal draws) are those of
`Nilas.Statement`: all hashes are random oracles, the matrix is drawn, and SelfTargetMSIS has the form with two calls of `H`. The step to
its published form is not counted, and here each Offer pays it: about `2^-86` in all at `2^40` Offers and `2^128` classical calls with the two calls for a query
that `Costed` allows, and under `2^-87` with one call of `H` for a query. In superposition it
is void below the `2^127` queries at which it is void for one signer.

**Premises.** Unlike those of one signer, these solvers call random functions beside `H`: the protocol's hash (`Point`) or the private
functions of the proof (`Priv`). They are further oracles of the solver's world, which change no advantage (`Common.Ladder.SideOracles`,
and `Forgers` below), and each call pays as a call of a hash does. That a keyed sponge stands for them, and for `H` in the solvers
of MLWE and MSIS, whose plain problems have no oracle, is a premise with no term, in superposition too. For a vector modulo `q` the sponge's output is cut into chunks of 24 bits, and numbers of 23 bits from `q` up are
dropped. The price allows 25 bits for each entry, a spare block and `2^15` units of work for each block (an estimate). By our
computation the output then runs short at a point with a chance under `2^-350`, which no term holds. The premises of
`Cost.Statement.Circuit` hold here too: tables lie in memory that is read in superposition, writes to it are counted apart from the
steps, and the kind and length of a query are classical. -/
noncomputable section
namespace Cost.Nilas
open Classical Common _root_.Nilas Val Circuit Shape Cost.Ladder Finset
open ShortLived (Row rows)
open Data (code)
variable {IK : Type} [Data IK] {b L : ℕ}

/-! ## Codes -/
instance : Data (stock L).PK := inferInstanceAs (Data Instance)
instance : Data (stock L).SK := inferInstanceAs (Data ((Rho × Mat) × Pair))
instance : Data (stock L).Sig := inferInstanceAs (Data Sig)
instance : Data Abort := ⟨fun e => num e.ctorIdx⟩
instance : Data Terms := ⟨fun τ => code (τ.notBefore, τ.notAfter, τ.free)⟩
instance : Data (Committee IK) := ⟨fun C => code (C.t, C.n, C.last, C.keys)⟩
instance : Data Opened := ⟨fun o => code (o.S, o.ds, o.salt, o.sum, o.terms, o.kid, o.r)⟩
instance : Data (Binding b) := ⟨fun β => code (β.mu, β.salt, β.ds, β.sum, β.g)⟩
instance : Data (Nonce b) := ⟨fun e => code (e.y, e.op, e.cm, e.bound)⟩
instance : Data (Point IK b) := ⟨fun
  | .h x => code (0, x) | .list C => code (1, C) | .share h i op => code (2, h, i, op) | .key h S ds s τ => code (3, h, S, ds, s, τ)
  | .turn k => code (4, k) | .nonce k i op => code (5, k, i, op) | .spin k mu s ds => code (6, k, mu, s, ds)⟩
instance : Data (Priv IK b) := ⟨fun
  | .list C => code (1, C) | .key h S ds s τ => code (3, h, S, ds, s, τ) | .turn k => code (4, k) | .spin k mu s ds => code (6, k, mu, s, ds)
  | .shareDig h i op => code (7, h, i, op) | .sharePad h i d => code (8, h, i, d)
  | .nonceDig k i op => code (9, k, i, op) | .noncePad k i d => code (10, k, i, d)⟩
instance : ∀ x : Point IK b, Data x.Ans := fun x => by cases x <;> infer_instance
instance : ∀ x : Priv IK b, Data x.Ans := fun x => by cases x <;> infer_instance
variable {P : Params}
instance : Data (Move P (stock L)) := ⟨fun
  | .point x => code (0, x) | .offer p C i => code (1, p, C, i) | .open ℓ S ds s sum τ => code (2, ℓ, S, ds, s, sum, τ)
  | .commit ℓ => code (3, ℓ) | .finish ℓ ops => code (4, ℓ, ops) | .reveal ℓ n s ds sum ctx M => code (5, ℓ, n, s, ds, sum, ctx, M)
  | .answer ℓ n ops => code (6, ℓ, n, ops) | .other p ctx M => code (7, p, ctx, M) | .corrupt p => code (8, p)⟩
instance : Data (Output (stock L)) := ⟨fun o =>
  code (o.L, (o.c.S, o.c.rho, o.c.A, o.c.t1, o.c.terms, o.c.vouches), o.now, o.ctx, o.M, o.sigs)⟩
/-- A run as a corruption shows it, with the nonces made so far as a list. A run holds no other nonce (`Nilas.SingleUse`). -/
abbrev Shown (IK : Type) (b : ℕ) := (ℕ × Committee IK × Dig × ℕ × Pair × Seed × Dig × Option Opened × Option (Vec 6 Fq) × ℕ × ℕ × ℕ ×
  (Fin 128 → ℕ) × List (Nonce b)) × List (Option (Nonce b))
def view (r : _root_.Nilas.Run IK b) : Shown IK b := ((r.p, r.L, r.h, r.i, r.s, r.op, r.cm, r.opened, r.key, r.made, r.count, r.answered, r.ledger, r.spent),
  (List.range r.made).map r.nonces)
/-- The replies on the wire: those of the game, with runs shown by `view`. -/
abbrev Seen : Move P (stock L) → Type
  | .point x => x.Ans | .offer .. => Except Abort (Dig × Vec 6 Fq) | .open .. | .reveal .. => Except Abort Seed
  | .commit _ => Except Abort (Dig × Pad P.b) | .finish .. => Except Abort Sig | .answer .. => Except Abort (Vec 5 ℤ)
  | .other .. => Option Sig | .corrupt _ => Option ((stock L).SK × List (Shown (stock L).PK P.b))
def seen : (x : Move P (stock L)) → x.Reply → Seen x
  | .corrupt _, r => r.map fun y => (y.1, y.2.map view)
  | .point _, r | .offer .., r | .open .., r | .commit _, r | .finish .., r | .reveal .., r | .answer .., r | .other .., r => r
instance : ∀ x : Move P (stock L), Data (Seen x) := fun x => by cases x <;> infer_instance
instance : ∀ x : Move P (stock L), Nonempty (Seen x)
  | .point x => by cases x <;> infer_instance | .other .. | .corrupt _ => ⟨none⟩
  | .offer .. | .open .. | .commit _ | .finish .. | .reveal .. | .answer .. => ⟨.error .state⟩
variable (P L) in
abbrev Player := (Rho × Mat) × List (stock L).PK → Prog (Move P (stock L)) Seen (Output (stock L))
/-- The player as an adversary of the game. Each call becomes one call. -/
def rival (A : Player L P) : Adversary P (stock L) := fun i => (A i).via fun x => seen x <$> call x
/-- The run that a view shows, and the player of an adversary, which reads each reply through it. -/
def unview {IK : Type} (x : Shown IK b) : _root_.Nilas.Run IK b :=
  let ⟨⟨p, C, h, i, s, op, cm, opened, key, made, count, answered, ledger, spent⟩, l⟩ := x
  ⟨p, C, h, i, s, op, cm, opened, key, fun k => l.getD k none, made, count, answered, ledger, spent⟩
def unseen : (x : Move P (stock L)) → Seen x → x.Reply
  | .corrupt _, r => r.map fun y => (y.1, y.2.map unview)
  | .point _, r | .offer .., r | .open .., r | .commit _, r | .finish .., r | .reveal .., r | .answer .., r | .other .., r => r
def player (𝒜 : Adversary P (stock L)) : Player L P := fun i => (𝒜 i).via fun x => unseen x <$> call x
def isCorrupt : Move P (stock L) → Bool | .corrupt _ => true | _ => false
/-- The caps: `n` parties, `qS` moves beside the queries, of which `U` Offers and `c` corruptions, `m` signatures, `w` bits for each move
and `o` bits for the output. -/
structure Caps where (n qS U c m w o : ℕ)
def Capped (A : Player L P) (x : Caps) : Prop := ∀ i, (A i).Calls (!·.isOracle) x.qS ∧ (A i).Calls Move.isOffer x.U ∧
  Law.Calls isCorrupt (A i) x.c ∧ Law.Calls (fun y => !y.isOracle && x.w < (code y).size) (A i) 0 ∧
  Leaves (fun o => o.sigs.length ≤ x.m ∧ (code o).size ≤ x.o) (A i)

/-! ## The costs -/
/-- The library and the tolls of the ladder, for answers of up to `2^16` bits. -/
def prices (g : ℕ) : Oracles :=
  { Z := Empty, V := fun _ => Unit, query := ⟨nofun⟩, query_inj := nofun, answer_inj := nofun, ρ := 2 ^ 16, g, hash_fits := by decide, fits := nofun }
/-- The same, where a request of `j` bits to the signing oracle pays `ζ j` more. -/
def charged (g : ℕ) (ζ : ℕ → ℕ) : Library := { (prices g).library with
  toll := fun u => (prices g).library.toll u + u.elim (fun v => if v.fst = num 1 then ζ v.size else 0) fun _ => 0 }
/-- A list of `n` registers of the shape `t`, and the number of them up to the last that a need reaches. -/
def entries : ℕ → Shape → Shape | 0, _ => known (num 0) | n + 1, t => node t (entries n t)
def depth : ℕ → Need → ℕ | 0, _ | _, .none => 0 | n + 1, d => depth n d.snd + 1
/-- A cell is empty, or holds a digest and a pad with entries of `k` bits. -/
def padded (k : ℕ) : Shape := cell 0 (known (num 1)) (node (bits 513) (entries 1536 (bits k)))
/-- The state of a lattice solver: the table of `H`, the cells of shares and of nonces, and classical data. -/
def tables (b : ℕ) : Shape := node form (node (node (table (num 0) (padded 23)) (table (num 0) (padded b))) (known (num 0)))
/-- A query for a commitment (kind 2 for a share, 5 for a nonce): a digest, a place of at most `ℓ + 1` bits and an opening. -/
def cellQuery (j ℓ : ℕ) : Shape := node (known (num 0)) (node (known (num j)) (node (bits 513) (node (bits (ℓ + 1)) (bits 385))))
/-- The private functions for digests (7, 9) and pads (8, 10), and no other call. A pad is squeezed in order, up to the last entry that is read. -/
def cellLent (b : ℕ) : Lent where
  out j t := match j, t.left, t.right.left with
    | none, known (.num 1), known (.num 8) => some (entries 1536 (bits 23)) | none, known (.num 1), known (.num 10) => some (entries 1536 (bits b))
    | none, known (.num 1), known (.num 7) | none, known (.num 1), known (.num 9) => some (bits 513) | _, _, _ => none
  squeeze _ t _ d := match t.right.left with
    | known (.num 8) => (25 * depth 1536 d + 1087) / 1088 + 1 | known (.num 10) => (b * depth 1536 d + 1087) / 1088 | _ => 1
  fee _ t u d := u.reads d + match t.right.left with | known (.num 8) => 2 ^ 15 * ((25 * depth 1536 d + 1087) / 1088 + 1) | _ => 0
/-- The units for such a query, of whose pad `m` entries are read at `k` squeezed bits each: one read of a cell, two calls, and wires. The
flag `e` is 1 for entries modulo `q`, and else 0. A key and a digest take under 1,500 wires, and a call has under `ℓ + 1040` bits. -/
def cellUnits (k e a g ℓ m : ℕ) : ℕ := (1500 + (k + 3) * m + 2 * a) * a + g * (2 * ((ℓ + 1040) / 1088) + 1) +
  (g + e * 2 ^ 15) * max 1 ((k * m + 1087) / 1088 + e) + 8 * ℓ + 4 * (k + 3) * m + 2 ^ 15
section
variable {Q' : Type} (R' : Q' → Type) [Data Q'] [∀ x, Data (R' x)] (g : ℕ) (M : Reduction)
/-- A query of a kind in `kinds` goes on unchanged, as the one call below that has the tags of `tag`. In superposition it costs 64 units for tests
of tags beside the price of that call. -/
def Passes (φ : Shape) (kinds : List ℕ) (tag : ℕ → Shape → Shape) (s : Val) : Prop := ∀ j ∈ kinds,
  (∀ v, ∃ w k, (tag j (known v)).Holds w ∧ k ≤ w.size + 64 ∧
    run (prices g).library M.ans (pair (pair (num 0) (pair (num j) v)) s) = .ask (.inl w) fun r => .ret (r, k)) ∧
  ∀ (Λ : Lent) a t, ∀ x ∈ called Λ g none (tag j t), Wired Λ a g M φ (node (known (num 0)) (node (known (num j)) t)) (fun d => (x.back d).1 + 64) s
/-- The call of `H` (kind 0), or of a further oracle, that such a query becomes. -/
def below (j : ℕ) (t : Shape) : Shape := if j = 0 then node (known (num 0)) t else node (known (num 1)) (node (known (num j)) t)
variable (L P) in
/-- A classical query of `ℓ` bits costs at most two tolls on `ℓ + 2^10` bits and `8 ℓ + 2^16` steps. A toll pays for the longest answer, so
this allows 124 permutations, about 134 times a call of one block at `g = 2^13`. To charge a classical query the units of the circuits
is a further premise. A reply to a move other than a corruption has at most `2^19` bits. -/
def Quickly (s : Val) : Prop := M.Quick (Seen (L := L) (P := P)) R' (prices g).library Move.isOracle (2 ^ 16) (2 ^ 16)
  (fun y => 2 * (prices g).toll ((code y).size + 2 ^ 10) + 8 * (code y).size + 2 ^ 16) s ∧ ∀ y : Move P (stock L), ¬ y.isOracle → ¬ isCorrupt y →
    Ends R' (prices g).library (2 ^ 16) (fun r _ => r.1.fst.size ≤ 2 ^ 19) (run (prices g).library M.host (pair (code y) s)) 0
/-- The bits that the copies of the tables hold at most. The bound adds up the writes of all moves, so it is loose. -/
def room (cap : ℕ) (x : Caps) : ℕ := (cap + 1) * cellBits + (3 * x.qS + 2 * (x.c * (x.U * (cap + 1)))) * 2 ^ 17
variable (L P) in
/-- The lattice solvers read tables: the prices of a classical query and of the seven kinds in superposition, and the room of the copies. A move
writes at most `2^17 + 2^18` bits to them, and a corruption `2^18` for each share and nonce. -/
def Reads (x : Caps) (s : Val) : Prop := Quickly L P R' g M s ∧ Passes g M (tables P.b) [1, 3, 4, 6] below s ∧
  (∀ a ℓ, Wired hashLent a g M (tables P.b) (hashQuery ℓ) (fun d => lookUnits a g ℓ (d.cut 2050) + 20) s) ∧
  KeptTable (prices g).library g M (tables P.b) (.comp .fst .fst) (fun x => code (.point (.h x) : Move P (stock L))) s ∧
  (∀ a ℓ, Wired (cellLent P.b) a g M (tables P.b) (cellQuery 2 ℓ) (fun d => cellUnits 25 1 a g ℓ (depth 1536 d.snd)) s) ∧
  (∀ a ℓ, Wired (cellLent P.b) a g M (tables P.b) (cellQuery 5 ℓ) (fun d => cellUnits P.b 0 a g ℓ (depth 1536 d.snd)) s) ∧
  Stays R' (prices g).library (2 ^ 16) (room P.cap x) (fun y => 2 ^ 17 + (if isCorrupt y then x.U * (P.cap + 1) else 1) * 2 ^ 18) M (tables P.b)
    {y : Move P (stock L) | ¬ y.isOracle} s
variable (I' α' : Type) [Data I'] [Data α'] [Nonempty α']
abbrev around : Layer ((Rho × Mat) × List (stock L).PK) (Seen (L := L) (P := P)) (Output (stock L)) I' R' α' :=
  M.layer (prices g).library Move.isOracle
/-- The steps of each program: the one signer, the identity keys, the moves, the corruptions, and the last step with its pairs of signatures. -/
def steps (cap L : ℕ) (x : Caps) : ℕ := let toll := (prices g).toll
  2 ^ 42 + cap * 2 ^ 36 + 2 ^ 14 * toll (2 ^ 11) + x.n * 2 ^ 31 +
    x.qS * (2 ^ 37 + L * (2 ^ 31 + 2 ^ 5 * toll (2 ^ 13)) + 2 ^ 14 * toll (2 ^ 11) + 2 ^ 9 * toll (x.w + 2 ^ 19) + 2 ^ 16 * x.w) +
    x.c * (x.U * ((cap + 1) * 2 ^ 30)) + (x.m + 1) ^ 2 * (2 ^ 31 + 2 ^ 9 * x.o + 2 ^ 4 * toll (x.o + 2 ^ 19)) + 2 ^ 7 * (x.o + 2 ^ 13) ^ 2
/-- Around `A`, on inputs of `2^18` bits and replies from below of `2^16` bits, the program takes at most `steps`, each state meets `ok`, and a
query makes at most `k` calls, all of oracles that `o` marks. The bound on what the program hands to `A` serves the list of keys and the
replies to corruptions. -/
def Runs (A : Player L P) (x : Caps) (o : Q' → Bool) (k : ℕ) (ok : Val → Prop) : Prop :=
  M.Costs I' α' R' (prices g).library Move.isOracle (2 ^ 16) ((x.n + 2) * 2 ^ 19 + x.U * ((P.cap + 1) * 2 ^ 27)) A (2 ^ 18)
    (steps g P.cap L x) ok ∧ Law.Pointwise Move.isOracle (Sum.elim o fun _ => false) k (around (L := L) (P := P) R' g M I' α').host
end

/-! ## The claim -/
variable (L) in
/-- The calls below: `H` with the protocol's hash, these with a signing oracle, and `H` with the private functions. -/
abbrev Plain (b : ℕ) := Two (fun _ : Bytes => Out) (Point.Ans (IK := (stock L).PK) (b := b))
variable (L) in
abbrev Signs (b : ℕ) := Two (Plain L b) fun _ : Bytes => Option Sig
variable (L) in
abbrev Private (b : ℕ) := Two (fun _ : Bytes => Out) (Priv.Ans (IK := (stock L).PK) (b := b))
/-- One forger for each party, one solver of MSIS, and for each Offer one solver of MLWE and one of SelfTargetMSIS. -/
structure Family where (euf : ℕ → Reduction) (msis : Reduction) (key sis : ℕ → Reduction)
variable (F : Family) (g : ℕ) (A : Player L P) (x : Caps)
/-- For each growing price of requests, a forger pays as for `qS` requests of `w + 2^17` bits. So it makes no more and no longer ones. -/
def Requests (M : Reduction) : Prop := ∀ ζ, Monotone ζ → M.Costs Instance (Bytes × Sig) (Signs L P.b) (charged g ζ) Move.isOracle (2 ^ 16)
  ((x.n + 2) * 2 ^ 19 + x.U * ((P.cap + 1) * 2 ^ 27)) A (2 ^ 18) (steps g P.cap L x + x.qS * ζ (x.w + 2 ^ 17)) fun _ => True
/-- The costs of all programs. The forgers and the solver of MSIS pass each query on. -/
def Costed : Prop := let all := List.range 7; let blank := known (num 0)
  (∀ p < x.n, Requests g A x (F.euf p) ∧ Runs (Signs L P.b) g (F.euf p) Instance (Bytes × Sig) A x Sum.isLeft 1 fun s => Quickly L P (Signs L P.b) g (F.euf p) s ∧
    Passes g (F.euf p) blank all (fun j t => node (known (num 0)) (below j t)) s) ∧
  (Runs (Plain L P.b) g F.msis (Rho × Mat) (Vec 5 Fq × Vec 6 Fq) A x (fun _ => true) 1 fun s => Quickly L P (Plain L P.b) g F.msis s ∧
    Passes g F.msis blank all below s) ∧
  ∀ u < x.U, Runs (Private L P.b) g (F.key u) Instance Prop A x (fun _ => true) 2 (Reads L P (Private L P.b) g (F.key u) x) ∧
    Runs (Private L P.b) g (F.sis u) Instance World.Target A x (fun _ => true) 2 (Reads L P (Private L P.b) g (F.sis u) x)
/-- The forgeries of identity keys, and MSIS if two signatures may be output. -/
def outside : ℝ := let W := World.romWith (Point.law (IK := (stock L).PK) (b := P.b))
  ∑ p ∈ range x.n, W.euf65 false L ((around (Signs L P.b) g (F.euf p) Instance (Bytes × Sig)).run A) +
    if 1 < x.m then W.msis65 ((around (Plain L P.b) g F.msis (Rho × Mat) _).run A) else 0
/-- MLWE and SelfTargetMSIS for the guess `u`. -/
def lattice (u : ℕ) : ℝ := let W := World.romWith (Priv.law (IK := (stock L).PK) (b := P.b))
  W.mlwe65 (fun a t => (around (Private L P.b) g (F.key u) Instance Prop).run A (a, t)) +
    W.stmsis65 fun a t => (around (Private L P.b) g (F.sis u) Instance _).run A (a, t)
/-- **Nilas.** At each row, programs of at most `2^25` symbols stand in the bound of `Nilas.BoundRules`. The adversary's queries enter through
the rules `v` alone, so it may be classical or the shadow of a quantum adversary (`Common.Hop.RulesMeet` and `Lifts`). It is a player, which
sees runs through `view` (see `Players`). -/
def Unforgeable : Prop := ∀ r ∈ rows, ∀ T ≤ 128, ∀ L < 2 ^ 16, ∀ n < 2 ^ 32, ∀ U < 2 ^ 64, ∃ F : Family,
  (∀ p < n, (F.euf p).size ≤ 2 ^ 19) ∧ F.msis.size ≤ 2 ^ 19 ∧ (∀ u < U, (F.key u).size ≤ 2 ^ 25 ∧ (F.sis u).size ≤ 2 ^ 25) ∧
  ∀ g qS c m w o (A : Player L (rowParams r T)), let P := rowParams r T; let x : Caps := ⟨n, qS, U, c, m, w, o⟩
    Capped A x → Costed F g A x ∧ ∀ v : Rules, v.Bounds Move.isOracle A → let k := own P n qS m (2 * L + 4)
      chance P (stock L) n (rival A) ≤ outside F g A x + 2 * v.collide 1 k (1 / 2 ^ 512) + handles P U ^ 2 / 2 ^ 385 +
        (√(∑ u ∈ range U, ((v.under (max · 2) k).set 1 (4 * r.cap + 8 * m + 4) r.cap (r.cap * (16 / 2 ^ 1000)) +
            1.004 * (lattice F g A u + 1 / 2 ^ 199)) +
          v.hideE 1 k (handles P U / 2 ^ 384) + v.factor 1 k (2 ^ 512) + k * handles P U / 2 ^ 512) + v.hideX 1 k (handles P U / 2 ^ 384)) ^ 2
/-- Take a permutation priced at up to `2^20` steps, 1,000 passes, 1,024 parties and corruptions, 8,192 signatures, `2^64` moves, `2^40` Offers, moves
of `2^26` bits (a committee of 128 keys) and an output of `2^29` bits. Each program then takes under `2^110` steps, at each row. With a
permutation at `2^13` steps it takes under `2^107`. Each query is priced apart. The copies hold under `2^83` bits, at over `2^11` bits a slot.
The moves lead, at `2^16` steps for each bit and `2^9` tolls, and they are long since the code of a key holds its matrix. At these caps the term for
precision sums to `2^-159`. If an advantage is at most the work over `2^λ`, also for a decision problem and for advantages under `2^-40`, the bound on
the sum over Offers is no less than `2^(146.7 - λ)` for each solver, in steps at `g = 2^13` and before any query. -/
def Steps : Prop := ∀ r ∈ rows, let x : Caps := ⟨2 ^ 10, 2 ^ 64, 2 ^ 40, 2 ^ 10, 2 ^ 13, 2 ^ 26, 2 ^ 29⟩
  (∀ g ≤ 2 ^ 20, steps g r.cap 1000 x ≤ 2 ^ 110) ∧ (∀ g ≤ 2 ^ 13, steps g r.cap 1000 x ≤ 2 ^ 107) ∧ room r.cap x ≤ 2 ^ 83
/-- **The factor on a query** in superposition, in the lattice solvers, at the estimate of `Ladder.Factor`: a permutation at 148,000 units, addresses
of 73 bits, and an adversary that absorbs each query anew. For a commitment, its own call absorbs the fields and squeezes the digest and then
the pad, up to the last entry that it reads. With two passes of the routine, adversary and solver pay at most 14.7 times this call for a
share and 11.9 times for a nonce, and 10.7 and 7.9 times at places of one byte, which are all that the protocol uses. On `H` they pay at most
5.4 times the call. A cheaper permutation gives larger factors. A query that is passed on (`Passes`: the four other kinds, and all kinds in
the forgers and the solver of MSIS) costs at most 3.001 times the price `p` of the call on the same code. The fields of a commitment
take over 900 bits, and 20 units are the tags of a query. With kept states on `H` in the lattice solvers, `Ladder.FactorKept` gives the factors.
Not counted: kept states on the other kinds of query, and the length of the code of a list against keys
of 1,952 bytes (about 15 times the blocks, so that such a query costs about 31 times a call on real keys). -/
def Factor : Prop := let own (k ℓ m : ℕ) := 148000 * ((ℓ + 900) / 1088 + (512 + k * m + 1087) / 1088)
  (∀ ℓ m, let f (k k' e : ℕ) := 10 * (own k ℓ m + 2 * cellUnits k' e 73 148000 ℓ m)
    (f 24 25 1 ≤ 147 * own 24 ℓ m ∧ (ℓ ≤ 7 → f 24 25 1 ≤ 107 * own 24 ℓ m)) ∧
    ∀ r ∈ rows, f r.b r.b 0 ≤ 119 * own r.b ℓ m ∧ (ℓ ≤ 7 → f r.b r.b 0 ≤ 79 * own r.b ℓ m)) ∧
  (∀ n, ∀ r ≤ 2050, let own := 148000 * (8 * n / 1088 + max 1 ((r + 1086) / 1088))
    10 * (own + 2 * (lookUnits 73 148000 (8 * n) r + 20)) ≤ 54 * own) ∧ ∀ p ≥ 148000, 1000 * (p + 2 * (p + 64)) ≤ 3001 * p
/-- The shapes of queries hold their codes, and the lent shapes hold the answers. -/
def Shapes : Prop := ∀ (P : Params) (L g : ℕ), (cellLent P.b).Fits (Private L P.b) (prices g).library (2 ^ 16) ∧
  hashLent.Fits (Private L P.b) (prices g).library (2 ^ 16) ∧ ∀ ℓ, (∀ x : Bytes, 8 * x.length ≤ ℓ → (hashQuery ℓ).Holds (code (.point (.h x) : Move P (stock L)))) ∧
  ∀ h i op, i.size ≤ ℓ + 1 → (cellQuery 2 ℓ).Holds (code (.point (.share h i op) : Move P (stock L))) ∧
    (cellQuery 5 ℓ).Holds (code (.point (.nonce h i op) : Move P (stock L)))
/-- The codes are one to one, and inputs, answers and signatures fit the bounds of `Runs`. -/
def Codes : Prop := ∀ r ∈ rows, ∀ T L, let P := rowParams r T
  Function.Injective (code (α := Move P (stock L))) ∧ (∀ x : Move P (stock L), Function.Injective (code (α := Seen x))) ∧
  Function.Injective (code (α := Output (stock L))) ∧ Function.Injective (code (α := Priv (stock L).PK P.b)) ∧
  (∀ x, Function.Injective (code (α := Signs L P.b x))) ∧ (∀ x, Function.Injective (code (α := Private L P.b x))) ∧
  (∀ a : Rho × Mat, (code a).size ≤ 2 ^ 18) ∧ (∀ x (y : Plain L P.b x), (code y).size ≤ 2 ^ 16) ∧ (∀ x (y : Private L P.b x), (code y).size ≤ 2 ^ 16) ∧
  ∀ sk m, Leaves (fun o : Option Sig => (code o).size ≤ 2 ^ 16) ((stock L).sign sk m)
/-- A forger with the protocol's hash as further oracles is a forger with `H` alone, which draws their answers. -/
def Forgers : Prop := ∀ (b L : ℕ) (B : Instance → Prog _ (Signs L b) (Bytes × Sig)),
  (World.romWith (Point.law (IK := (stock L).PK) (b := b))).euf65 false L B = World.rom.euf65 false L fun pk => aside Point.law ((B pk).via fun
    | .inl (.inl y) => call (R := Two (Two _ _) Point.Ans) (.inl (.inl y)) | .inl (.inr z) => call (R := Two (Two _ _) Point.Ans) (.inr z)
    | .inr m => call (R := Two (Two _ fun _ => Option Sig) Point.Ans) (.inl (.inr m)))
/-- The player of an adversary has the same chance, and keeps its caps on calls and its rules. -/
def Players : Prop := ∀ (P : Params) (L n : ℕ) (𝒜 : Adversary P (stock L)), let A := player 𝒜
  chance P (stock L) n (rival A) = chance P (stock L) n 𝒜 ∧ (∀ o k i, (𝒜 i).Calls o k → (A i).Calls o k) ∧
  (∀ o k i, Law.Calls o (𝒜 i) k → Law.Calls o (A i) k) ∧ (∀ F i, Leaves F (𝒜 i) → Leaves F (A i)) ∧
  ∀ v : Rules, v.Bounds Move.isOracle 𝒜 → v.Bounds Move.isOracle A
/-- The same quantum program, which reads each reply through `u`. Its registers, draws, operations and layers stay as they are. -/
def reading {Q α : Type} {R R' : Q → Type} {S : Quantum.Regs} (u : (x : Q) → R' x → R x) : Quantum.Tree S Q R α → Quantum.Tree S Q R' α
  | .ret a => .ret a | .draw p k => .draw p fun b => reading u (k b) | .ask x k => .ask x fun r => reading u (k (u x r))
  | .act m op k => .act m op fun o => reading u (k o) | .layer l f k => .layer l (fun x => (f x).via fun y => u y <$> call y) (reading u k)
/-- The quantum player of a quantum adversary: its registers, its first vector and its program, with `unseen` on the replies. -/
def quantumPlayer {P : Params} (A : Quantum.Attacker ((Rho × Mat) × List (stock L).PK) (Move P (stock L)) Move.Reply (Output (stock L))) :
    Quantum.Attacker ((Rho × Mat) × List (stock L).PK) (Move P (stock L)) Seen (Output (stock L)) :=
  ⟨A.S, A.start, fun i => reading unseen (A.tree i)⟩
/-- The player of the shadow of a quantum adversary is the shadow of its quantum player, which keeps the caps. -/
def QuantumPlayers : Prop := ∀ (P : Params) (L : ℕ)
  (A : Quantum.Attacker ((Rho × Mat) × List (stock L).PK) (Move P (stock L)) Move.Reply (Output (stock L))),
  (quantumPlayer A).shadow = player A.shadow ∧ ∀ o j q d h, A.Caps o j q d h → (quantumPlayer A).Caps o j q d h
/-- **Quantum adversaries.** Around them each program is a quantum program with the same queries and layers, and the bounds on steps and
circuits hold in each state that can occur. In the usual model, for an adversary whose routines make `j` calls, a program makes at most
`2 j k` queries and layers for each of its own, with `k = 2` for the lattice solvers and `k = 1` else. `Superposed.Coded` and `Codes` give the
codes that `Unrolls` asks for. -/
def Lifts : Prop := ∀ (P : Params) (L : ℕ) (Q' I' α' : Type) (R' : Q' → Type) [Data Q'] [∀ x, Data (R' x)] [Data I'] [Data α'] [Nonempty α'] (M : Reduction)
  (A : Quantum.Attacker ((Rho × Mat) × List (stock L).PK) (Move P (stock L)) Seen (Output (stock L))) (x : Caps) o k ok (g j q d h : ℕ) (i : I'),
  0 < g → (code i).size ≤ 2 ^ 18 → A.Caps Move.isOracle j q d h → Runs R' g M I' α' A.shadow x o k ok → let n := steps g P.cap L x / g + k * h
    Superposed.Lifted α' R' (prices g).library M Move.isOracle A i o k j q d ∧
    Superposed.Lives α' R' (prices g).library (2 ^ 16) (fun _ => true) M Move.isOracle A i ok n ∧
    Superposed.Unrolls α' R' (prices g).library (2 ^ 16) (Sum.elim o fun _ => false) M Move.isOracle A i (2 * (j * k) * q) (2 * (j * k) * d) n
end Cost.Nilas
