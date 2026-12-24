import Cost.Statement.RangeSeeds
import RangeKeys.Statement.HashedPlain
/-! # Range keys with lists chosen in the game and digests as names, with counted reductions

The game is that of `RangeKeys.Statement.Hashed` at the plain encodings and the specification's sampler (`RangeKeys.Statement.HashedPlain`). The bound is
that of `Hashed.Lazy.Unforgeable`, with programs in place of its reductions: a forger for each honest identity, one solver of MSIS, and for each rank of
an opened session one solver of MLWE and one of SelfTargetMSIS. In the proof the solvers run a program for `toLate` over programs as in
`Cost.Statement.RangeSeeds`, with names of 512 bits and the guess of a rank in place of a session. The programs depend on the row, the sizes, the prefix of vouches and the guess, and on no list.

The other limits and premises of `Cost.Statement.RangeSeeds` stay, and those of the game are added: identities that are honest or not from the start, sound
lists at the verifier, one size and one shape, distinct honest keys, and decisions inside a session that are compared as values. The hashes of names, the first part of each digest and the two functions that
hide corrupt places are further oracles (`Most`), under the same premise of a keyed sponge. A list is coded by the numbers of its honest identities. The
specification hashes their keys, so on bytes a solver first looks up the `N` keys of a list among the honest ones, in superposition too, and this step is
not counted. In superposition the shape of a query fixes whether it hashes a list of `N` places or other bytes, and it bounds the two strings of a session
apart. That these are classical is a premise. The witnesses win by an identity secret, and no control shows that a lattice term is needed. -/
noncomputable section
set_option synthInstance.maxSize 8000
namespace Cost.Range.Lists
open Classical Common RangeKeys RangeKeys.Hashed Val Circuit Shape Cost.Ladder Finset
open ShortLived (rows)
open RangeKeys.Lists (Turn bare bareDealing liftFew sent)
open RangeKeys.Sampler (Blocks dealing)
open Seeds (More longer atop)
open Cost.Nilas (entries depth below)
open Data (code)

/-! ## The setting and its codes -/
/-- A form, of which the names and the corrupt set are not read, with `size` identities, at most `most` opened sessions and `k` repeats. -/
structure Pool extends Form where (size most k : ℕ)
abbrev Pool.G (P : Pool) : Setting := Plain.setting P.toForm.G
abbrev Pool.B (P : Pool) : Book P.G := Plain.book P.toForm.G P.size P.most P.pre
abbrev Pool.X (P : Pool) : Full.Dealing P.G := dealing P.G P.r P.k
def Pool.Ok (P : Pool) : Prop := P.toForm.Ok ∧ 2 ≤ P.Λ ∧ P.k ≤ 16 ∧ P.size ≤ 2 ^ 20 ∧ P.most ≤ 2 ^ 64
variable {G : Setting} {B : Book G} {X : Full.Dealing G} {P : Pool}
instance : Data (Name B) := ⟨fun | .session x => code (0, x) | .list x => code (1, x)⟩
instance : Data (Turn G X) := ⟨fun | .ask l x => code (0, l, x) | .points i => code (1, i) | .seeds l => code (2, l) | .scores i φ => code (3, i, φ)⟩
instance : Data (Hashed.Move B X) := ⟨fun
  | .hash x => code (0, x) | .commit e op => code (1, e, op) | .draw e σ => code (2, e, σ) | .name x => code (3, x) | .open x => code (4, x)
  | .turn κ S t => code (5, κ, S, t) | .vouch κ i pk => code (6, κ, i, pk) | .other j x pk terms => code (7, j, x, pk, terms) | .sign j m => code (8, j, m)⟩
instance [Data X.Bits] [Data G.Γ.Sig] : ∀ x : Hashed.Move B X, Data x.Reply := fun x => by cases x <;> infer_instance
instance : ∀ x : Hashed.Move B X, Nonempty x.Reply := fun x => by cases x <;> infer_instance
instance [Data G.Γ.Sig] : Data (Hashed.Forgery B) := ⟨fun f => code (f.L, f.terms, f.pk, (f.who : _ → _), f.vouches, f.msg, f.sigs)⟩
instance : Nonempty (Fin P.B.n → P.G.Γ.PK) := ⟨fun _ => (default : Instance)⟩
def Neat : Hashed.Move B X → Prop | .turn κ _ t => Seeds.Neat (t.move κ) | _ => True
def isSeeds : Hashed.Move B X → Bool | .turn _ _ (.seeds _) => true | _ => false
def Capped (A : Hashed.Adversary P.B P.X) (x : Seeds.Caps) : Prop := Hashed.Asks A x.qS x.m ∧ ∀ i, Law.Calls isSeeds (A i) x.c ∧
  Law.Calls (fun y => !y.isHash && (x.w < (code y).size ∨ ¬ Neat y)) (A i) 0 ∧ Leaves (fun f => (code f).size ≤ x.o) (A i)
/-- The further oracles: those of the game with seeds, the hashes of names, the first part of a digest, and the functions for lists and for sessions. -/
inductive Most (P : Pool) | more (z : More (bare (bare P.G))) | name (x : Name P.B) | first (x : Name P.B) | pad (session : Bool) (r : Fin (2 ^ (512 - P.N)))
abbrev Most.Ans : Most P → Type | more z => z.Ans | name _ => Dig | first _ => Fin (2 ^ (512 - P.N)) | pad .. => Bits P.G
def Most.law : (z : Most P) → PMF z.Ans | more z => z.law | name _ => unif _ | first _ => unif _ | pad .. => unif _
instance : Data (Most P) := ⟨fun | .more z => code z | .name x => code (4, x) | .first x => code (5, x) | .pad j r => code (6, j, r)⟩
instance : ∀ z : Most P, Data z.Ans := fun z => by cases z <;> infer_instance
abbrev Plain (P : Pool) := Two (fun _ : Bytes => Out) (Most.Ans (P := P))
abbrev Signs (P : Pool) := Two (Plain P) fun _ : Bytes => Option Sig

/-! ## The costs -/
/-- The answers for names fit one block. -/
def longest (g : ℕ) (v : Val) : ℕ := if 4 ≤ v.snd.fst.nat then 0 else longer g v
def signed (g : ℕ) (ζ : ℕ → ℕ) (v : Val) : ℕ := if v.fst = num 1 then ζ v.size else longest g v.snd
/-- A query of kind `j` on a lot, with a name of 512 bits. Queries on a session, on a list of `N` places and on other bytes. -/
def lotQuery (j : ℕ) : Shape := node (known (num j)) (node (node (bits 512) (node (bits 7) (bits 13))) (entries 17 (bits 23)))
def sessionQuery (ℓ ℓ' : ℕ) : Shape := node (known (num 3)) (node (known (num 0)) (node (bits 513) (node (bits (ℓ + 1)) (bits (ℓ' + 1)))))
def listQuery (N ℓ : ℕ) : Shape := node (known (num 3)) (node (known (num 1)) (node (known (num 0)) (node (entries N (cell 0 (known (num 1)) (bits 20))) (bits (ℓ + 1)))))
def otherQuery (ℓ : ℕ) : Shape := node (known (num 3)) (node (known (num 1)) (node (known (num 1)) (bits (ℓ + 1))))
/-- The further oracles by their tags. `G` answers by a digest and a pad, and the functions of tags 5 and 6 by one block. -/
def allLent (b N : ℕ) : Lent where
  out j t := match j, t.left, t.right.left with
    | none, known (.num 1), known (.num 1) => some (node (bits 513) (cover b)) | none, known (.num 1), known (.num 5) => some (bits (512 - N))
    | none, known (.num 1), known (.num 6) => some (entries N (bits 1)) | _, _, _ => ((sideLent b).out j t).or (Seeds.drawLent.out j t)
  squeeze j t u d := match t.right.left with
    | known (.num 1) => 1 + blocks (depth 1536 d.snd.fst) + blocks' b (depth 1536 d.snd.snd) | known (.num 3) => Seeds.drawLent.squeeze j t u d | _ => (sideLent b).squeeze j t u d
  fee j t u d := match t.right.left with
    | known (.num 1) => u.reads d + 2 ^ 15 * blocks (depth 1536 d.snd.fst) | known (.num 3) => Seeds.drawLent.fee j t u d | _ => (sideLent b).fee j t u d
/-- The units to move the dealer of a lot: one call, the places that the name shows, and the rank of the dealer. The key of a cell is also wider. -/
def movedUnits (a g : ℕ) : ℕ := g + 27300 + 360 * a
/-- The units for a name of `ℓ` bits: the call on the name, `j` calls of the two functions, and wires. -/
def nameUnits (g j ℓ : ℕ) : ℕ := g * (ℓ / 1088 + 1 + j) + 2 * ℓ + 34400
section
variable {Q' : Type} (R' : Q' → Type) [Data Q'] [∀ x, Data (R' x)] (g : ℕ) (E : Library) (M : Reduction)
variable (P) in
/-- A classical query of `ℓ` bits costs at most a toll on `ℓ + 16` bits and `8 ℓ` steps. It costs about `2^16` steps more on `H`, and else `2^18` steps and 66
permutations more on `G`, 1,484 on `G_draw` and 4 on a name. At `g = 2^13`, adversary and program then pay up to 13.1, 102, 1,520 and 41.1 times a call of one block. -/
def Quickly (s : Val) : Prop := M.Quick (Hashed.Move.Reply (B := P.B) (X := P.X)) R' E Hashed.Move.isHash (2 ^ 21) (2 ^ 21) (fun y => toll g ((code y).size + 16) + 8 * (code y).size +
  if (code y).fst = num 0 then 2 ^ 16 + 64 else 2 ^ 18 + if (code y).fst = num 2 then 1484 * g else if (code y).fst = num 1 then 66 * g else 4 * g) s
/-- The call that a forger makes for a query of kind `j`: of `H`, or of the further oracle of tag 1, 3 or 4. -/
def passed (j : ℕ) (t : Shape) : Shape := (known (num 0)).both (if j = 0 then node (known (num 0)) t else (known (num 1)).both ((known (num (if j = 1 then 1 else j + 1))).both t))
/-- A forger passes each query on unchanged, for 40 units beside the price of that call. -/
def Passes (s : Val) : Prop := ∀ j < 4,
  (∀ v, ∃ w n, (passed j (known v)).Holds w ∧ n ≤ w.size + 40 ∧ run E M.ans (pair (pair (num j) v) s) = .ask (.inl w) fun r => .ret (r, n)) ∧
  ∀ (Λ : Lent) a t, ∀ x ∈ called Λ g none (passed j t), Wired Λ a g M (known (num 0)) (node (known (num j)) t) (fun d => (x.back d).1 + 40) s
variable (P) in
/-- What the solvers of MSIS, MLWE and SelfTargetMSIS meet, in states of the form `φ`: the units for `G_draw` and for names, the bits that the copies hold
(`room` beside two cells for each lot of an opened session), and the bits that a move within the caps writes. -/
def Named (φ : Shape) (room : ℕ) (x : Seeds.Caps) (s : Val) : Prop := let Λ := allLent P.r.b P.N
  Quickly P R' g E M s ∧ (∀ a, Wired Λ a g M φ (lotQuery 2) (fun d => Seeds.drawUnits a g (Seeds.reach d) + movedUnits 0 g) s) ∧
  (∀ a ℓ ℓ', Wired Λ a g M φ (sessionQuery ℓ ℓ') (fun _ => nameUnits g 2 (ℓ + ℓ' + 540)) s) ∧
  (∀ a ℓ, Wired Λ a g M φ (listQuery P.N ℓ) (fun _ => nameUnits g 1 (ℓ + 25 * P.N + 20)) s ∧ Wired Λ a g M φ (otherQuery ℓ) (fun _ => nameUnits g 1 (ℓ + 20)) s) ∧
  Stays R' E (2 ^ 21) (room + (P.most * P.N * P.Λ + 1) * 2 ^ 23) (fun _ => ((P.N + 2) * P.Λ + 2 ^ 8) * 2 ^ 33) M φ
    {y : Hashed.Move P.B P.X | ¬ y.isHash ∧ (code y).size ≤ x.w ∧ Neat y} s
/-- The state of a solver: classical data beside the state of the game with seeds. -/
def under (φ : Shape) : Shape := node (known (num 0)) (atop φ)
variable (P) in
/-- The solver of MSIS passes a query of `H` on unchanged. The units for a query of `G` are those of the move of its label, which takes one call, and of one call at the moved label. -/
def Moves (x : Seeds.Caps) (s : Val) : Prop := let φ := under (known (num 0))
  Named P R' g E M φ 0 x s ∧ (∀ v, ∃ w n, (below 0 (known v)).Holds w ∧ n ≤ w.size + 48 ∧ run E M.ans (pair (pair (num 0) v) s) = .ask (.inl w) fun r => .ret (r, n)) ∧
  (∀ (Λ : Lent) a t, ∀ y ∈ called Λ g none (node (known (num 0)) t), Wired Λ a g M φ (node (known (num 0)) t) (fun d => (y.back d).1 + 48) s) ∧
  ∀ a, Wired (allLent P.r.b P.N) a g M φ (lotQuery 1) (fun d => commitUnits P.r.b 0 g (depth 1536 d.snd.fst) (depth 1536 d.snd.snd) + movedUnits 0 g) s
variable (P) in
/-- The lattice solvers read the tables of lean/Cost/Statement/RangeKeys.lean. -/
def Reads (x : Seeds.Caps) (s : Val) : Prop := let φ := under (tables P.r.b)
  Named P R' g E M φ ((P.n + 1) * cellBits) x s ∧ (∀ a ℓ, Wired hashLent a g M φ (hashQuery ℓ).right (fun d => lookUnits a g ℓ (d.cut 2050) + 48) s) ∧
  KeptTable E g M φ (.comp .fst (.comp .fst (.comp .snd .snd))) (fun y => code (.hash y : Hashed.Move P.B P.X)) s ∧
  ∀ a, Wired (allLent P.r.b P.N) a g M φ (lotQuery 1) (fun d => commitUnits P.r.b a g (depth 1536 d.snd.fst) (depth 1536 d.snd.snd) + movedUnits a g) s
variable (I' α' : Type) [Data I'] [Data α'] [Nonempty α']
abbrev around : Layer ((Rho × Mat) × (Fin P.B.n → P.G.Γ.PK)) (Hashed.Move.Reply (B := P.B) (X := P.X)) (Hashed.Forgery P.B) I' R' α' := M.layer E Hashed.Move.isHash
variable (P) in
/-- The steps of each program: the identity keys, the moves (one dear move below, up to `N + 3` others, and the lots of places that the solver fills), the
draws of blocks, and the last step. -/
def steps (x : Seeds.Caps) : ℕ := 2 ^ 49 + P.n * 2 ^ 36 + 2 ^ 14 * toll g (2 ^ 11) + P.size * 2 ^ 31 + 4 * x.o +
  x.qS * ((P.N + 8) * P.Λ * (2 ^ 35 + 2 ^ 12 * g) + P.L * (2 ^ 31 + 2 ^ 6 * toll g (2 ^ 13)) + (P.N + 4) * (2 ^ 44 + 2 ^ 19 * g + 2 ^ 7 * toll g (x.w + 2 ^ 24) + 2 ^ 15 * x.w)) +
  x.c * (P.N * P.Λ * 2 ^ 39) + (x.m + 1) ^ 2 * (2 ^ 31 + 2 ^ 9 * x.o + 2 ^ 4 * toll g (x.o + 2 ^ 19))
/-- `Seeds.Runs`, with room for the keys of the pool: values for the adversary have up to about `2^39.6` bits. -/
def Runs (A : Hashed.Adversary P.B P.X) (T : ℕ) (o : Q' → Bool) (n : ℕ) (ok : Val → Prop) : Prop :=
  M.Costs I' α' R' E Hashed.Move.isHash (2 ^ 21) (((P.N + 1) * (P.Λ + 2) + 2 * P.size + 1) * 2 ^ 18) A (2 ^ 18) T ok ∧
  Law.Pointwise Hashed.Move.isHash (Sum.elim o fun _ => false) n (around (P := P) R' E M I' α').host
end

/-! ## The claim -/
structure Family (P : Pool) where (euf : Fin P.size → Reduction) (msis : Reduction) (key sis : ℕ → Reduction)
variable (S : Family P) (g : ℕ) (A : Hashed.Adversary P.B P.X) (x : Seeds.Caps)
/-- A forger pays as for `qS` requests of `w + 2^15` bits. A query makes one call in a forger and at most three in a solver. -/
def Costed : Prop := let E := library g (longest g); let T := steps P g x
  (∀ j, ∀ ζ, Monotone ζ → let E := library g (signed g ζ)
    Runs (Signs P) E (S.euf j) Instance (Bytes × Sig) A (T + x.qS * ζ (x.w + 2 ^ 15)) Sum.isLeft 1 fun s => Quickly P (Signs P) g E (S.euf j) s ∧ Passes g E (S.euf j) s) ∧
  Runs (Plain P) E S.msis (Rho × Mat) (Vec 5 Fq × Vec 6 Fq) A T (fun _ => true) 3 (Moves P (Plain P) g E S.msis x) ∧
  ∀ j < P.most, Runs (Plain P) E (S.key j) Instance Prop A T (fun _ => true) 3 (Reads P (Plain P) g E (S.key j) x) ∧
    Runs (Plain P) E (S.sis j) Instance World.Target A T (fun _ => true) 3 (Reads P (Plain P) g E (S.sis j) x)
/-- The forged vouches, MSIS if two signatures may be output, and MLWE and SelfTargetMSIS for the rank `j`. -/
def forged : ℝ := ∑ j, (World.romWith (Most.law (P := P))).euf65 false P.L ((around (Signs P) (library g (signed g 0)) (S.euf j) Instance (Bytes × Sig)).run A)
def msis : ℝ := if x.m ≤ 1 then 0 else (World.romWith (Most.law (P := P))).msis65 ((around (Plain P) (library g (longest g)) S.msis (Rho × Mat) _).run A)
def lattice (j : ℕ) : ℝ := let W := World.romWith (Most.law (P := P)); let E := library g (longest g)
  W.mlwe65 (fun a t => (around (Plain P) E (S.key j) Instance Prop).run A (a, t)) + W.stmsis65 fun a t => (around (Plain P) E (S.sis j) Instance _).run A (a, t)
/-- **Range keys with lists and digests.** At the rows and in the ranges of `Pool.Ok`, for capped moves with tidy deals and for gains that are not negative (those of
classical and of quantum adversaries), programs of at most `2^26` symbols stand in the bound of `Hashed.Lazy.Unforgeable`, at the factor 1.004 and with
`1.004 · 2^-199` for each rank. The second term is the price of names. At 128 places it is `2^-128` at `2^128` classical calls, above the term for precision, and it
is void from about `2^126` quantum calls. At 25 places it is `2^103` times smaller (`Hashed.AtRows`, `Hashed.AtRowsQuantum`). Two steps that
are not counted weigh more at `2^128` calls (computed): the step to the published SelfTargetMSIS, `2^-87` at `2^40` sessions and void from about `2^111` quantum calls, and the
guess of a 32-byte secret from which the specification derives keys and coins, `2^-107` over `2^20` keys. -/
def Unforgeable : Prop := ∀ P : Pool, P.Ok → ∃ S : Family P,
  (∀ j, (S.euf j).size ≤ 2 ^ 22) ∧ S.msis.size ≤ 2 ^ 24 ∧ (∀ j < P.most, (S.key j).size ≤ 2 ^ 26 ∧ (S.sis j).size ≤ 2 ^ 26) ∧
  ∀ g x (A : Hashed.Adversary P.B P.X), Capped A x → Costed S g A x ∧ ∀ v : Rules, v.Bounds Hashed.Move.isHash A → Lazy.NotNegative v →
    let v' := (v.under (max · 1) (P.B.added (2 * P.L + 4) x.qS)).under id ((pool P.B fun _ => ∅).added 0 (x.qS + 2))
    let c := (bare (bare P.G)).extra 0 (sent P.G (x.qS + 2)) x.m
    Hashed.chance A ≤ forged S g A + (v.collide 1 (2 * (x.qS + 2)) (1 / 2 ^ 512) + 2 * v.factor 1 (x.qS + 2) (2 ^ (512 - P.N) : ℕ)) +
      liftFew v' 0 0 (msis S g A x + liftFew v' c (v'.collide 2 c (1 / 2 ^ 512) + v'.factor 1 c (2 ^ 512)) (∑ j ∈ range P.most,
        (v'.set 2 (4 * P.n + 8 * x.m + 4 + c) P.n (P.n * (16 / 2 ^ 1000)) + 1.004 * (lattice S g A j + 1 / 2 ^ 199))))
/-- Take a permutation priced at up to `2^20` steps, 1,000 passes, `2^64` moves of `2^33` bits, which hold any weights, and 8,192 signatures in `2^29` bits. All moves
may be requests for seeds, and each program then takes under `2^124` steps. An adversary that sends `2^47` of them, one for each of 128 places in `2^40` sessions,
is met in under `2^122` steps, and under `2^117` for 25 places with `2^10` lots, moves of `2^30` bits and `2^45` such requests, but no claim carries other
adversaries to these caps. Each query is priced apart, and each move is charged as the dearest one, at the full length for each move that it sends below. At
`2^40` opened sessions the copies hold under `2^84` bits, at over `2^11` bits a slot, and all moves write under `2^118` bits to them. Writes have no price here: at the 73 units a bit of a read they would cost up to `2^123.2`, more than the steps of the second row. Under the rule of `Range.Steps` the sum over these sessions is about
`2^(163.5 - λ)` for each solver, and that over `2^20` forgers `2^(143.5 - λ)`. If that rule holds for the square of the advantage alone, the first sum is void up to
`λ = 203`. At `λ = 203.8` the sum is `2^-40.3`, or `2^-0.17` under the square, and `2^-16.3` at `2^64` sessions (computed). Runs do not depend on `g`, so a solver makes under
`2^102` calls of its own (steps over `g` at `g = 2^40`). In superposition (`Lifts`) the linear term of the
uncounted step to the published SelfTargetMSIS then sums to under `2^-14` at `2^40` sessions, and passes 1 from about `2^54`. -/
def Steps : Prop := ∀ P : Pool, P.Ok → P.L ≤ 1000 → (∀ g ≤ 2 ^ 20, steps P g ⟨⟨2 ^ 64, 2 ^ 33, 2 ^ 13, 2 ^ 29⟩, 2 ^ 47⟩ ≤ 2 ^ 122 ∧
  steps P g ⟨⟨2 ^ 64, 2 ^ 33, 2 ^ 13, 2 ^ 29⟩, 2 ^ 64⟩ ≤ 2 ^ 124 ∧ (P.N ≤ 25 → P.Λ ≤ 2 ^ 10 → steps P g ⟨⟨2 ^ 64, 2 ^ 30, 2 ^ 13, 2 ^ 29⟩, 2 ^ 45⟩ ≤ 2 ^ 117) ∧
  (P.most ≤ 2 ^ 40 → (P.n + 1) * cellBits + (P.most * P.N * P.Λ + 1) * 2 ^ 23 ≤ 2 ^ 84) ∧
  ∀ κ S i φ, (code (.turn κ S (.scores i φ) : Hashed.Move P.B P.X)).size ≤ 2 ^ 33) ∧ steps P (2 ^ 40) ⟨⟨2 ^ 64, 2 ^ 33, 2 ^ 13, 2 ^ 29⟩, 2 ^ 64⟩ ≤ 2 ^ 102 * 2 ^ 40 ∧
  2 ^ 64 * (((P.N + 2) * P.Λ + 2 ^ 8) * 2 ^ 33) ≤ 2 ^ 118
/-- **The factor on a query** in superposition, at a permutation of 148,000 units and addresses of 73 bits (up to `2^40` opened sessions). Own calls are counted as
in `Range.Factor` and `Seeds.Factor`, and a query on a lot fits one block. With two passes of the routine, adversary and lattice solver pay at most 15.3 times a
call of `G` (13.1 for the part of a key lot alone, 10.4 for a nonce lot), and with the solver of MSIS 12.8 times. On `G_draw` they pay up to 24.7 times in the
specification's order if no entry of the opening is read, and 8.1 times a call of 663 permutations that reads it. For calls that squeeze whole entries, which no code
runs, the factors are 14.5, and 9.6 with no opening. A name of `ℓ` bits costs 7.5 times its call for a session (`j = 2`) and
5.5 times for a list (`j = 1`), and 9.6 and 7.6 times where the code is longer by up to 600 bits (by 28 bits for a session). Against a call
that absorbs all `N` keys of a list, of which the code holds the `c` corrupt ones, a list costs 3.4 times. The lookup of its keys is not counted: at one read for each key of
1,952 bytes the factor would be 4.5.
A query of `H` that is absorbed anew costs 5.4 times (`Ladder.FactorKept` for kept states), and a query that is passed on 3.001 times. The depth of a read is fixed
at the query, and later squeezes from a kept state are not counted (`Seeds.Factor` gives their size), nor kept states on names or passed queries. A query on a name that changes its last block
alone then has no bound: 129 times for a session and 1,233 times for a list with 42 corrupt keys, at 128 places (computed). A cheaper permutation gives larger factors. -/
def Factor : Prop := (∀ r ∈ rows, ∀ m m', let own := 148000 * ((512 + 24 * m + r.b * m' + 1087) / 1088); let f (a : ℕ) := 10 * (own + 2 * (commitUnits r.b a 148000 m m' + movedUnits a 148000))
    f 73 ≤ 153 * own ∧ (m' = 0 → f 73 ≤ 131 * own) ∧ (m = 0 → f 73 ≤ 104 * own) ∧ f 0 ≤ 128 * own) ∧
  (∀ m : ℕ × ℕ × ℕ, let own := 148000 * max 1 ((640 * m.1 + 512 * m.2.1 + 23 * m.2.2 + 1087) / 1088); let f := 10 * (own + 2 * (Seeds.drawUnits 73 148000 m + movedUnits 0 148000))
    m.2.2 ≤ 17 → f ≤ 145 * own ∧ (m.2.2 = 0 → f ≤ 96 * own)) ∧
  (∀ m m', let own := 148000 * max 1 ((128 * (m + m') + 960) / 1088); 10 * (own + 2 * (Seeds.drawUnits 73 148000 (m, m', 0) + movedUnits 0 148000)) ≤ 247 * own) ∧
  (∀ m ≤ 1280, ∀ m' ≤ 1536, ∀ o ≤ 17, 10 * (148000 * 663 + 2 * (Seeds.drawUnits 73 148000 (m, m', o) + movedUnits 0 148000)) ≤ 81 * (148000 * 663)) ∧
  (∀ N ≥ 1, ∀ c ≤ N, ∀ ℓ, let own := 148000 * ((ℓ + 15616 * N) / 1088 + 1); 10 * (own + 2 * nameUnits 148000 1 (ℓ + 15616 * c + 25 * N + 20)) ≤ 34 * own) ∧
  (∀ j ≤ 2, ∀ ℓ, let own := 148000 * (ℓ / 1088 + 1); 10 * (own + 2 * nameUnits 148000 j ℓ) ≤ (35 + 20 * j) * own ∧
    ∀ ℓ' ≤ ℓ + 600, 10 * (own + 2 * nameUnits 148000 j ℓ') ≤ (56 + 20 * j) * own) ∧
  (∀ n, ∀ r ≤ 2050, let own := 148000 * (8 * n / 1088 + max 1 ((r + 1086) / 1088)); 10 * (own + 2 * (lookUnits 73 148000 (8 * n) r + 48)) ≤ 54 * own) ∧
  ∀ p ≥ 148000, 1000 * (p + 2 * (p + 48)) ≤ 3001 * p
/-- The shapes of queries hold their codes, and the lent shapes hold the answers. -/
def Shapes : Prop := ∀ P : Pool, P.Ok → ∀ E, (allLent P.r.b P.N).Fits (Plain P) E (2 ^ 21) ∧ hashLent.Fits (Plain P) E (2 ^ 21) ∧
  (∀ e op, (lotQuery 1).Holds (code (.commit e op : Hashed.Move P.B P.X)) ∧ (lotQuery 2).Holds (code (.draw e op : Hashed.Move P.B P.X))) ∧ ∀ ℓ (x : Bytes), 8 * x.length ≤ ℓ →
    (hashQuery ℓ).right.Holds (code (.hash x : Hashed.Move P.B P.X)) ∧ (otherQuery ℓ).Holds (code (.name (.list (.inr x)) : Hashed.Move P.B P.X)) ∧
    (∀ L, (listQuery P.N ℓ).Holds (code (.name (.list (.inl (L, x))) : Hashed.Move P.B P.X))) ∧
    ∀ d ℓ' (y : Bytes), 8 * y.length ≤ ℓ' → (sessionQuery ℓ ℓ').Holds (code (.name (.session (d, x, y)) : Hashed.Move P.B P.X))
/-- The codes are one to one (on moves with tidy deals), and the adversary's input and the answers fit the bounds of `Runs`. `Range.Codes` bounds instances and signatures. -/
def Codes : Prop := ∀ P : Pool, P.Ok → Set.InjOn (code (α := Hashed.Move P.B P.X)) {y | Neat y} ∧ (∀ y : Hashed.Move P.B P.X, Function.Injective (code (α := y.Reply))) ∧
  Function.Injective (code (α := Hashed.Forgery P.B)) ∧ Function.Injective (code (α := Most P)) ∧ (∀ z, Function.Injective (code (α := Signs P z))) ∧
  (∀ i : (Rho × Mat) × (Fin P.B.n → P.G.Γ.PK), (code i).size ≤ ((P.N + 1) * (P.Λ + 2) + 2 * P.size + 1) * 2 ^ 18) ∧ ∀ z (y : Plain P z), (code y).size ≤ 2 ^ 21
/-- A forger with further oracles is a forger with `H` alone, which draws their answers. -/
def Forgers : Prop := ∀ (P : Pool) (B : Instance → Prog _ (Signs P) (Bytes × Sig)),
  (World.romWith (Most.law (P := P))).euf65 false P.L B = World.rom.euf65 false P.L fun pk => aside Most.law ((B pk).via fun
    | .inl (.inl y) => call (R := Two (Two _ _) Most.Ans) (.inl (.inl y)) | .inl (.inr z) => call (R := Two (Two _ _) Most.Ans) (.inr z)
    | .inr m => call (R := Two (Two _ fun _ => Option Sig) Most.Ans) (.inl (.inr m)))
/-- **Quantum adversaries**, as in `Range.Lifts`, with `m = 3` calls for a query in the solvers and `m = 1` in the forgers. -/
def Lifts : Prop := ∀ (P : Pool) (Q' I' α' : Type) (R' : Q' → Type) [Data Q'] [∀ x, Data (R' x)] [Data I'] [Data α'] [Nonempty α'] (M : Reduction)
  (A : Quantum.Attacker ((Rho × Mat) × (Fin P.B.n → P.G.Γ.PK)) (Hashed.Move P.B P.X) Hashed.Move.Reply (Hashed.Forgery P.B)) more o m ok (g T j q d h : ℕ) (i : I'),
  0 < g → (code i).size ≤ 2 ^ 18 → A.Caps Hashed.Move.isHash j q d h → let E := library g more; Runs R' E M I' α' A.shadow T o m ok → let n := T / g + m * h
    Superposed.Lifted α' R' E M Hashed.Move.isHash A i o m j q d ∧ Superposed.Lives α' R' E (2 ^ 21) (fun _ => true) M Hashed.Move.isHash A i ok n ∧
    Superposed.Unrolls α' R' E (2 ^ 21) (Sum.elim o fun _ => false) M Hashed.Move.isHash A i (2 * (j * m) * q) (2 * (j * m) * d) n
end Cost.Range.Lists
