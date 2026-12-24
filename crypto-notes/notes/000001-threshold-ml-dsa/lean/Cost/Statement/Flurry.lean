import Cost.Statement.RangeKeys
import Cost.Statement.Leak
/-! # Flurry, with counted reductions

`Flurry.Setup.Unforgeable` bounds a forgery by forgeries of identity keys, IND-CCA and failures of the KEM, the search for a secret of the KEM, MSIS, and one MLWE and one
SelfTargetMSIS term for each offer that a party opens into a key. Here all these reductions are programs of the step machine, at the parameter
rows of the specification, with ML-DSA-65 identity keys and a KEM that is given as code. The programs depend on the budget, the sizes, the corrupt
set, the code of the KEM and the party, pair or offer that they guess, so hardness is against programs with advice of their length. They are
fixed before the price of the hash and the adversary. In the proof they play all honest parties and compute on whole numbers, so the terms of
MLWE and SelfTargetMSIS gain a term for finite precision. The solvers of MLWE run the program of `Cost.Statement.Leak`.

**Limits.** The game is that of `Flurry.Statement.Setup`: static corruption, one list, random oracles, a drawn matrix and fresh draws. This file adds
the ranges of `Form.Ok`, `Neat` and `Capped`, and no claim carries over an adversary with other moves. The signed strings have one plain form
(`strings`), which is not the specification's, and EUF-CMA is assumed for free strings, since honest keys sign any other string on request. The form with one target is not counted. No instance is stated for ML-KEM, and the term for IND-CCA is no
named problem: recast on `H` the KEM is not FIPS 203, and with Keccak in code the programs are chosen after that hash is fixed. SelfTargetMSIS has the form
with two calls of `H`. The step to its published form is not counted, and each opened offer pays it: about `2^-85` in all at `2^40` offers and `2^128` classical
calls, and `2^-62` at `2^63`, far above the rest `1.01 · 2^-127`. In superposition that step needs a quantum-secure permutation, has the sizes that `Flurry.Statement.Figures`
gives, and is stated for solvers that call `H` alone, so it is not joined to these. The solvers' own calls are counted by their steps over `g` (`Lifts`). Runs do not
depend on `g`, so the count is its limit as `g` grows, about `2^90` at the caps of `StepCounts`. There the linear term of the step passes `2^-26` at `2^40` offers.

**Premises.** The solvers call random functions beside `H` (`Own`): the protocol's hash `G`, pads by digest, and one function for each honest pair.
They are further oracles of the solver's world, which change no advantage (`Common.Ladder.SideOracles`, and `Worlds` below), and each call pays
a toll for the blocks of its input and answer. That a keyed sponge stands for them, and for `H` in the solvers of MLWE and MSIS, whose plain problems
have no oracle, is a premise with no term, in superposition too. The two parts of a pad are two streams. Entries modulo `q` are cut from a stream as
in `Cost.Statement.RangeKeys`, with its premises: the classical work of the cut is not charged, and a stream runs short with a chance under
`2^-350`. The premises of `Cost.Statement.Circuit` and `Cost.Statement.Kept` hold here too. -/
noncomputable section
set_option synthInstance.maxSize 8000
namespace Cost.Flurry
open Classical Common _root_.Flurry _root_.Flurry.Setup Val Circuit Shape Cost.Ladder Finset
open _root_.Nilas (stock)
open Cost.Nilas (entries depth)
open Cost.Range (toll library cover padded blocks blocks')
open Data (code)

/-! ## The KEM and the strings -/
/-- `H` alone, with answers of 2,050 bits. -/
def alone (g : ℕ) : Oracles :=
  { Z := Empty, V := fun _ => Unit, query := ⟨nofun⟩, query_inj := nofun, answer_inj := nofun, ρ := 2050, g, hash_fits := le_rfl, fits := nofun }
/-- Code for the three algorithms of a KEM on byte strings. -/
structure Kit where (gen enc dec : Code)
/-- The value of code on an input, as a program on `H`. -/
def played {α : Type} [Data α] [Nonempty α] (c : Code) (v : Val) : P α :=
  decode <$> ((alone 0).result c v).via fun | .inl y => call y | .inr e => e.elim
abbrev Kit.kem (k : Kit) : Kem Bytes (fun _ => Out) PairKey :=
  ⟨Bytes, Bytes, Bytes, played k.gen (num 0), fun ek => played k.enc (code ek), fun dk c => played k.dec (code (dk, c))⟩
/-- A key or a ciphertext has at most `2^15` bits. -/
def Small (x : Bytes) : Prop := (code x).size ≤ 2 ^ 15
/-- On such inputs each algorithm calls no private oracle and gives such values in at most `t` steps, its tolls at the price `g` included. -/
def Kit.Within (k : Kit) (g t : ℕ) : Prop := let O := alone g
  let on (c : Code) (v : Val) (P : Val → Prop) := Law.Calls Sum.isRight (link (R' := O.R) O.library c v) 0 ∧ Pays O.R O.library O.ρ c v 0 t fun r _ => P r
  on k.gen (num 0) (fun r => ∃ y : Bytes × Bytes, r = code y ∧ Small y.1 ∧ Small y.2) ∧
  (∀ ek, Small ek → on k.enc (code ek) fun r => ∃ y : Bytes × PairKey, r = code y ∧ Small y.1) ∧
  ∀ dk c, Small dk → Small c → on k.dec (code (dk, c)) fun r => ∃ y : PairKey, r = code y
/-- The budget, the group, the most opened offers, the passes `L` of the identity keys, the corrupt set and the KEM. -/
structure Form where (large : Bool) (N T U L : ℕ) (C : Finset (Fin N)) (kit : Kit)
abbrev Form.G (F : Form) : Setting := Rows.setting F.large F.N F.T F.U F.C
/-- The ranges that the programs serve. -/
def Form.Ok (F : Form) : Prop := #F.C < F.T ∧ F.T ≤ F.N ∧ F.N ≤ 128 ∧ F.U ≤ 2 ^ 64 ∧ F.L < 2 ^ 16
/-- The strings that identity keys sign, as formatted messages of ML-DSA under a context of one byte: the name with its length, and the fields, with one
byte for each party of a set. -/
def strings (G : Setting) (k : Kit) : Strings G k.kem where
  vouch h r := [0, 1, 0, .ofNat _ h.length] ++ h ++ List.ofFn (fun j => if j ∈ r.D then 1 else 0) ++ List.ofFn r.kid ++ r.pk ++ r.terms
  pair h x := [0, 1, 1, .ofNat _ h.length] ++ h ++ [.ofNat _ x.1, .ofNat _ x.2.1] ++ x.2.2

/-! ## Codes -/
variable {G : Setting} {F : Form} {w : ℕ}
/-- A pad is coded as its two parts. -/
def upper (x : Cover) : Vec 6 (ZMod (2 ^ 23)) := fun i => (x i).2
instance (priority := high) : Data Cover := ⟨fun x => code (plain x, upper x)⟩
instance : Data (Label G) := ⟨fun | .piece h i => code (0, h, i) | .token k i => code (1, k, i)⟩
instance : Data (Opening G) := ⟨fun e => code (e.grp, e.D, e.ds, e.salt, e.terms)⟩
instance : Data (Vouch G) := ⟨fun r => code (r.D, r.kid, r.pk, r.terms)⟩
instance : Data (Request G) := ⟨fun c => code (c.kid, c.mu, c.salt, c.S, c.L, c.sum)⟩
instance : Data Note := ⟨fun | .gift nu γ => code (0, nu, γ) | .agree s => code (1, s)⟩
/-- An even tag marks a long answer (`long`), so the label of pair keys, whose answer is short, has the tag 5. -/
instance : Data (Paired G) := ⟨fun
  | .deal h i j d => code (0, h, i, j, d) | .keep i h r ds s => code (1, i, h, r, ds, s) | .mask k β i j => code (2, k, β, i, j)
  | .tag k i j x => code (3, k, i, j, x) | .key h i j => code (5, h, i, j)⟩
instance : Data (GIn G) := ⟨fun
  | .commit st sd => code (0, st, sd) | .key e => code (1, e) | .turn k => code (2, k) | .spin k mu s S l => code (3, k, mu, s, S, l)
  | .bind b ct c => code (4, b, ct, c) | .pair p x => code (5, x, p)⟩
instance : Data (Own G) := ⟨fun | .g x => code (1, x) | .pad st d => code (2, st, d) | .hidden i j x => code (3, 5, x, i, j)⟩
instance : ∀ x : Paired G, Data x.Ans := fun x => by cases x <;> infer_instance
instance : ∀ x : GIn G, Data x.Ans := fun x => by cases x <;> infer_instance
instance : ∀ x : Own G, Data x.Ans := fun x => by cases x <;> infer_instance
instance : Data (Call G) := ⟨fun
  | .h y => code (0, y) | .g x => code (1, x) | .name i p => code (2, i, p) | .peek => code (3, ()) | .offer h i => code (4, h, i)
  | .open o e s => code (5, o, e, s) | .agree κ j => code (6, κ, j) | .finish κ sp s => code (7, κ, sp, s) | .check κ t => code (8, κ, t)
  | .vouch κ => code (9, κ) | .commit κ => code (10, κ) | .reveal κ τ s S l u m => code (11, κ, τ, s, S, l, u, m) | .answer τ sd => code (12, τ, sd)
  | .enter h i r ds s v => code (13, h, i, r, ds, s, v) | .give κ j nu γ => code (14, κ, j, nu, γ) | .take κ J γ t => code (15, κ, J, γ, t)⟩
abbrev Step (F : Form) := Move F.G (stock F.L) F.kit.kem
instance : Data (Step F) := ⟨fun
  | .core x => code x | .list h vk ek => code (16, h, vk, ek) | .join j c => code (17, j, (c : _ → Bytes × Sig)) | .vouch κ => code (18, κ)
  | .other i m => code (19, i, m)⟩
/-- No move within the caps shows the memory of the game. -/
instance : Data (Mem G) := ⟨fun _ => num 0⟩
instance : ∀ x : Call G, Data x.Value := fun x => by cases x <;> infer_instance
/-- The answer to a query is coded with no tag. -/
@[instance_reducible] def untagged {α : Type} [Data α] : Data (Option α) := ⟨fun r => r.elim (num 0) code⟩
instance : ∀ x : Call G, Data x.Reply | .h _ => untagged | .g _ => untagged | x => inferInstanceAs (Data (Option x.Value))
instance : ∀ x : Step F, Data x.Reply
  | .core x => inferInstanceAs (Data x.Reply) | .list .. => inferInstanceAs (Data (Option (_ → _ → Option (Bytes × Option Sig))))
  | .join .. => inferInstanceAs (Data (Option Unit)) | .vouch _ | .other .. => inferInstanceAs (Data (Option (Option Sig)))
instance : Data (Output G (stock F.L) w) := ⟨fun o => code (o.f.r, o.f.pk, o.f.msg, List.ofFn o.f.sig, o.V, (o.vouches : _ → Sig))⟩
abbrev Start (F : Form) := (Rho × Mat) × (Party F.G → (stock F.L).PK) × (Party F.G → Bytes)
instance : Nonempty (Start F) := ⟨default, fun _ => (default : Instance), fun _ => []⟩
abbrev Rival (F : Form) (w : ℕ) := Adversary F.G (stock F.L) F.kit.kem w
/-- The moves that the programs serve. The three calls that the game refuses to the adversary are left out, the name of the list has at most 64
bytes, keys and ciphertexts are small, and gifts have at most 64 bits. -/
def Neat : Step F → Prop
  | .core (.name ..) | .core .peek | .core (.vouch _) => False | .core (.give _ _ _ γ) => γ < 2 ^ 64 | .core (.take _ _ γ _) => ∀ j, γ j < 2 ^ 64
  | .list h _ ek => h.length ≤ 64 ∧ ∀ j, Small (ek j) | .join _ c => ∀ j, Small (c j).1 | _ => True
/-- A move has at most `W` bits, but for the list, whose size is fixed, and for Join, where each signature has at most `W` bits. -/
def Brief (W : ℕ) : Step F → Prop | .list .. => True | .join _ c => ∀ j, (code (α := Sig) (c j).2).size ≤ W | y => (code y).size ≤ W
def isList : Step F → Bool | .list .. => true | _ => false
/-- The caps: `qS` moves of `W` bits beside the queries, of which `qD` draws, `v` Reveals and `l` attempts to fix the list, and an output of `o` bits. -/
structure Caps where (qS qD v l W o : ℕ)
/-- The adversary keeps to the caps, with at most `2^64` moves and Reveals, and a cap `W` of `2^16` bits or more. -/
def Capped (A : Rival F w) (x : Caps) : Prop := (x.qS ≤ 2 ^ 64 ∧ x.v ≤ 2 ^ 64 ∧ 2 ^ 16 ≤ x.W) ∧ Moves A x.qS x.qD x.v ∧ ∀ i, Law.Calls isList (A i) x.l ∧
  Law.Calls (fun y => !y.isHash && ¬ (Brief x.W y ∧ Neat y)) (A i) 0 ∧ Leaves (fun f => (code f).size ≤ x.o) (A i)
/-- The calls below: `H` with the further oracles, and the same with a signing or a decapsulation oracle. -/
abbrev Plain (G : Setting) := Two (fun _ : Bytes => Out) (Own.Ans (G := G))
abbrev Beyond (G : Setting) (β : Type) := Two (Plain G) fun _ : Bytes => Option β

/-! ## The costs -/
/-- The further permutations for a long answer: a pad with or without its digest, or a dealing or mask. -/
def long (g : ℕ) (v : Val) : ℕ := if v.fst ≠ num 1 then 0 else let z := v.snd
  if z.fst = num 2 ∨ z.snd.fst = num 0 then 70 * g else if z.snd.fst = num 5 ∧ z.snd.snd.fst.fst.nat % 2 = 0 then 30 * g else 0
/-- Beside a signing or decapsulation oracle, a request of `j` bits pays `ζ j`. -/
def beside (g : ℕ) (ζ : ℕ → ℕ) (v : Val) : ℕ := if v.fst = num 1 then ζ v.size else long g v.snd
/-- The state of a lattice solver: the table of `H`, the written cells of `G`, and classical data. -/
def tables : Shape := node (node form (node (table (num 0) (padded 23)) (known (num 0)))) (known (num 0))
/-- A query of `H` (kind 0) or of `G` under the label `k - 1`, and the call below that it becomes. -/
def query (k : ℕ) (t : Shape) : Shape := if k = 0 then node (known (num 0)) t else node (known (num 1)) (node (known (num (k - 1))) t)
def below (k : ℕ) (t : Shape) : Shape := if k = 0 then query k t else node (known (num 1)) (query k t)
/-- The fields of a commitment: the kind `j` of context, a name or key id of at most `ℓ + 1` bits, a party and an opening. -/
def fields (j ℓ : ℕ) : Shape := node (node (known (num j)) (node (bits (ℓ + 1)) (bits 7))) (bits 385)
/-- A commitment (its digest and its own pad) and the pad of a digest, and no other call. Each part of a pad is squeezed in order, up to the last entry that is read. -/
def ownLent : Lent where
  out j t := match j, t.left, t.right.left, t.right.right.left with
    | none, known (.num 1), known (.num 1), known (.num 0) => some (node (bits 513) (cover 23)) | none, known (.num 1), known (.num 2), _ => some (cover 23)
    | _, _, _, _ => none
  squeeze _ t _ d := match t.right.left with
    | known (.num 2) => blocks (depth 1536 d.fst) + blocks' 23 (depth 1536 d.snd) | _ => 1 + blocks (depth 1536 d.snd.fst) + blocks' 23 (depth 1536 d.snd.snd)
  fee _ t u d := u.reads d + 2 ^ 15 * blocks (depth 1536 (match t.right.left with | known (.num 2) => d.fst | _ => d.snd.fst))
/-- The units for such a query that reads `m` and `m'` entries of the two parts: one read of a cell at a key of under 1,000 wires, two calls, and wires. -/
def commitUnits (a g ℓ m m' : ℕ) : ℕ := (1500 + 26 * (m + m') + 2 * a) * a + g * (2 * ((ℓ + 540) / 1088) + 1 + max 1 (blocks m + blocks' 23 m')) +
  2 ^ 15 * blocks m + 8 * ℓ + 104 * (m + m') + 42000
section
variable {Q' : Type} (R' : Q' → Type) [Data Q'] [∀ x, Data (R' x)] (g : ℕ) (E : Library) (M : Reduction)
/-- A query of a kind in `kinds` goes on unchanged, as one call below, under the tags that `tag` adds. In superposition it costs 32 units beside the
price of that call. -/
def Passes (φ : Shape) (kinds : List ℕ) (tag : Shape → Shape) (s : Val) : Prop := ∀ k ∈ kinds,
  (∀ v y, (query k (known v)).Holds y → ∃ u n, (tag (below k (known v))).Holds u ∧ n ≤ u.size + 32 ∧ run E M.ans (pair y s) = .ask (.inl u) fun r => .ret (r, n)) ∧
  ∀ (Λ : Lent) a t, ∀ x ∈ called Λ g none (tag (below k t)), Wired Λ a g M φ (query k t) (fun d => (x.back d).1 + 32) s
variable (F) in
/-- A classical query of `ℓ` bits costs at most two tolls on `ℓ + 2^10` bits, twice the permutations of a long answer, and `8 ℓ + 2^16` steps. A call
pays for its whole answer here. At `g = 2^13` adversary and program so pay up to 16.1 times a call of `H` on one block, and about 156 times a commitment of which the
digest alone is read (both computed). To charge a classical query the units of the circuits is a further premise. -/
def Quickly (s : Val) : Prop := M.Quick (Move.Reply (G := F.G) (I := stock F.L) (K := F.kit.kem)) R' E Move.isHash (2 ^ 17) (2 ^ 17)
  (fun y => 2 * (toll g ((code y).size + 2 ^ 10) + long g (pair (code y).fst (code y))) + 8 * (code y).size + 2 ^ 16) s
variable (F) in
/-- The lattice solvers read tables: the prices of queries, on kept states of `H` too, the bits that the copies hold (`2^20` for each move), and the
`2^21` bits that a move within the caps may write to them. -/
def Reads (x : Caps) (s : Val) : Prop := Quickly F R' g E M s ∧ Passes g E M tables [2, 3, 4, 5, 6] id s ∧
  (∀ a ℓ, Wired hashLent a g M tables (query 0 (bits (ℓ + 1))) (fun d => lookUnits a g ℓ (d.cut 2050) + 32) s) ∧
  KeptTable E g M tables (.comp .fst (.comp .fst .fst)) (fun y => code (0, y)) s ∧
  (∀ j < 2, ∀ a ℓ, Wired ownLent a g M tables (query 1 (fields j ℓ)) (fun d => commitUnits a g ℓ (depth 1536 d.snd.fst) (depth 1536 d.snd.snd)) s) ∧
  Stays R' E (2 ^ 17) ((x.qS + 1) * 2 ^ 20) (fun _ => 2 ^ 21) M tables {y : Step F | ¬ y.isHash ∧ Brief x.W y ∧ Neat y} s
variable (I' α' : Type) [Data I'] [Data α'] [Nonempty α']
abbrev around : Layer (Start F) (Move.Reply (G := F.G) (I := stock F.L) (K := F.kit.kem)) (Output F.G (stock F.L) w) I' R' α' := M.layer E Move.isHash
variable (F w) in
/-- The steps of each program, if an algorithm of the KEM takes `t`: the start, the moves, the attempts to fix the list, and the last step. -/
def steps (t : ℕ) (x : Caps) : ℕ := let sign := F.L * (2 ^ 31 + 2 ^ 6 * toll g (2 ^ 13)) + 2 ^ 31 + 2 ^ 7 * toll g (2 ^ 17)
  2 ^ 47 + F.N * (2 ^ 31 + 2 * t) +
  x.qS * (2 ^ 47 + sign + (F.N + 2) * (2 * t + 2 ^ 7 * toll g (4 * x.W + 2 ^ 21) + 2 ^ 15 * x.W)) +
  x.l * (F.N ^ 2 * (sign + 2 * t + 2 ^ 5 * toll g (4 * x.W + 2 ^ 21) + 2 ^ 12 * x.W)) +
  ((F.N + (w + 1) ^ 2) * (2 ^ 34 + 2 ^ 16 * (x.o + x.W) + 2 ^ 14 * toll g (2 * (x.o + x.W) + 2 ^ 20)) + (x.qS + 1) * (2 ^ 12 * (x.o + x.W + 2 ^ 19)))
/-- Around `A`, on inputs of `2^18` bits and replies from below of `2^17` bits, the program takes at most `T` steps, each state meets `ok`, and a query
makes at most `k` calls, all of oracles that `o` marks. Values for the adversary have at most `(N + 4)² 2^19` bits, so its own cost is read at its worst
over replies of that length. -/
def Runs (A : Rival F w) (T : ℕ) (o : Q' → Bool) (k : ℕ) (ok : Val → Prop) : Prop :=
  M.Costs I' α' R' E Move.isHash (2 ^ 17) ((F.N + 4) ^ 2 * 2 ^ 19) A (2 ^ 18) T ok ∧
  Law.Pointwise Move.isHash (Sum.elim o fun _ => false) k (around (F := F) (w := w) R' E M I' α').host
end

/-! ## The claim -/
/-- One forger for each party, one distinguisher for each pair, one solver of MSIS, and for each opened offer one solver of MLWE and one of SelfTargetMSIS. -/
structure Family (F : Form) where (euf : Party F.G → Reduction) (kem : Party F.G × Party F.G → Reduction) (msis : Reduction) (key sis : ℕ → Reduction)
variable (S : Family F) (g t : ℕ) (A : Rival F w) (x : Caps)
abbrev Challenge := Bytes × Bytes × PairKey
/-- The costs of all programs. For each growing price of requests, a forger pays as for `qS + l N²` requests of `2 W + 2^20` bits, and a distinguisher as for
`N (qS + l N)` requests of `2^16` bits, so they make no more and no longer ones. EUF-CMA and IND-CCA are assumed at these counts, which pass what the game
needs: over `2^64` signatures and `2^71` decapsulations at the caps of `StepCounts` (`2^78` of each if every move tries to fix the list), where the game
decapsulates under `N` times a key. These programs and the solver of MSIS pass each query on. -/
def Costed : Prop := let E := library g (long g); let T := steps F w g t x; let all := List.range 7; let blank := known (num 0)
  (∀ ζ, Monotone ζ → let E := library g (beside g ζ)
    let ok (β : Type) [Data β] (M : Reduction) (s : Val) := Quickly F (Beyond F.G β) g E M s ∧ Passes g E M blank all (node (known (num 0))) s
    (∀ p, Runs (Beyond F.G Sig) E (S.euf p) Instance (Bytes × Sig) A (T + (x.qS + x.l * F.N ^ 2) * ζ (2 * x.W + 2 ^ 20)) Sum.isLeft 1 (ok Sig (S.euf p))) ∧
    ∀ y, Runs (Beyond F.G PairKey) E (S.kem y) Challenge Prop A (T + F.N * (x.qS + x.l * F.N) * ζ (2 ^ 16)) Sum.isLeft 1 (ok PairKey (S.kem y))) ∧
  (Runs (Plain F.G) E S.msis (Rho × Mat) (Vec 5 Fq × Vec 6 Fq) A T (fun _ => true) 1 fun s =>
    Quickly F (Plain F.G) g E S.msis s ∧ Passes g E S.msis blank all id s) ∧
  ∀ τ < F.U, Runs (Plain F.G) E (S.key τ) Instance Prop A T (fun _ => true) 2 (Reads F (Plain F.G) g E (S.key τ) x) ∧
    Runs (Plain F.G) E (S.sis τ) Instance World.Target A T (fun _ => true) 2 (Reads F (Plain F.G) g E (S.sis τ) x)
abbrev realm (G : Setting) : World := World.romWith (Own.law (G := G))
/-- The KEM among the further oracles. -/
def Kit.among (k : Kit) (G : Setting) : Kem (Bytes ⊕ Own G) (Plain G) PairKey := let up {α : Type} (p : P α) := p.via fun y => call (R := Plain G) (.inl y)
  ⟨Bytes, Bytes, Bytes, up k.kem.keygen, fun ek => up (k.kem.encaps ek), fun dk c => up (k.kem.decaps dk c)⟩
/-- The forged vouches, and IND-CCA and failures of the KEM. -/
def outside : ℝ := let E := library g (beside g 0)
  ∑ p ∈ F.G.Cᶜ, (realm F.G).euf65 false F.L ((around (Beyond F.G Sig) E (S.euf p) Instance (Bytes × Sig)).run A) +
  ∑ y ∈ pairs F.G, ((F.kit.among F.G).cca (realm F.G).env ((around (Beyond F.G PairKey) E (S.kem y) Challenge Prop).run A) + failure F.kit.kem)
/-- MSIS, if two signatures may be output. -/
def twins : ℝ := if 1 < w then (realm F.G).msis65 ((around (Plain F.G) (library g (long g)) S.msis (Rho × Mat) _).run A) else 0
/-- The price of finite precision, for each solver. -/
def precision (x : Caps) : ℝ := ((x.v + 1) ^ 2 + x.qS) / 2 ^ 460
/-- The advantages of the two solvers for the opened offer `τ`. -/
def mlwe (τ : ℕ) : ℝ := (realm F.G).mlwe65 fun a b => (around (Plain F.G) (library g (long g)) (S.key τ) Instance Prop).run A (a, b)
def sis (τ : ℕ) : ℝ := (realm F.G).stmsis65 fun a b => (around (Plain F.G) (library g (long g)) (S.sis τ) Instance _).run A (a, b)
/-- MLWE and SelfTargetMSIS for each opened offer, as in `Flurry.keyTerms`. -/
def keys : ℝ := ∑ τ ∈ range F.U, rounding x.v * splitting 25 (if F.large then 6 else 7.5) *
  (mlwe S g A τ + precision x + rounding x.v * (sis S g A τ + precision x + F.U ^ 2 / 2 ^ 1000))
/-- The terms of `Flurry.terms` on rows whose nonces are wide, around the terms `y` for keys. -/
def shell (G : Setting) (qS qD v : ℕ) (b : Losses) (y : ℝ) : ℝ :=
  guarded G qS qD b (qD ^ 2 / 2 ^ 385 + mine G qS * qS / 2 ^ 384 + b.seedE + b.factorE + (1 + 1 / 2 ^ 77) ^ (G.U + v) *
    (b.point + Real.exp (v / 2 ^ 97) * (v / 2 ^ 220 + y))) (b.seedX + b.factorX)
/-- The bound of `Setup.Unforgeable`, for an adversary whose queries obey the rules `r`. -/
def Ruled (qI : ℕ) : Prop := ∀ r : Rules, r.Bounds Move.isHash A → let r' := r.under id (2 * (qI + 1) * F.N ^ 2 * (x.qS + 2)); let m := mine F.G (2 * x.qS)
  chance (strings F.G F.kit) A ≤ outside S g A +
    hashing r' m (twins S g A + shell F.G (2 * x.qS) x.qD x.v (.of (r'.under id (7 * w)) m F.N x.qD x.v) (keys S g A x))
/-- The game's own calls of the hashes, and the lattice terms of `Flurry.Statement.Figures`. -/
def ownCalls (F : Form) (w qI : ℕ) (x : Caps) : ℕ := mine F.G (2 * x.qS) + 7 * w + 2 * (qI + 1) * F.N ^ 2 * (x.qS + 2)
def lattice : ℝ := ∑ τ ∈ range F.U, (|mlwe S g A τ| + sis S g A τ)
/-- The bound in numbers at the larger budget, for `2^128` classical hash calls in all and `2^64` offers and Reveals together. -/
def InNumbers (qI : ℕ) : Prop := F.large → x.qD ≤ 2 ^ 64 → F.U + x.v ≤ 2 ^ 64 → ∀ n, (∀ i, Law.Calls Move.isHash (A i) n) → n + ownCalls F w qI x ≤ 2 ^ 128 →
  chance (strings F.G F.kit) A ≤ outside S g A + twins S g A + 1.63 * lattice S g A + 1.01 / 2 ^ 127 + 1 / 2 ^ 260
/-- The same at the shadow of an adversary with `n` hash calls in superposition in `d` layers and `h` classical ones. -/
def Shadowed (qI : ℕ) : Prop := F.large → x.qD ≤ 2 ^ 64 → F.U + x.v ≤ 2 ^ 64 → ∀ (B : Quantum.Attacker _ (Step F) Move.Reply (Output F.G (stock F.L) w)) (n d h c : ℕ),
  A = B.shadow → B.Caps Move.isHash 1 n d h → n + h + ownCalls F w qI x ≤ c → d ≤ n → c ≤ 2 ^ 256 →
  chance (strings F.G F.kit) A ≤ outside S g A + 1.01 * twins S g A + 1.64 * lattice S g A + c ^ 3 / 2 ^ 506 + (d + 1) * c / 2 ^ 245 + 1 / 2 ^ 154
/-- **Flurry.** At both budgets, programs of at most `2^25` symbols plus eight times the length of the KEM's code stand in the bound of `Setup.Unforgeable`. At the
larger budget they stand in the bounds of `Setup.Figures` and `Setup.QuantumFigures`, whose rests grow to `1.01 · 2^-127 + 2^-260` and `2^-154`. The adversary's queries enter through rules alone, so it may be classical
or the shadow of a quantum adversary (`Common.Hop.RulesMeet` and `Lifts`). The lattice solvers run the KEM on their own `H`, which reads a table, so `t` is
taken at a higher price of a permutation. `qI` bounds the calls of `H` by an algorithm of the two schemes. -/
def Unforgeable : Prop := ∀ F : Form, F.Ok → ∃ S : Family F, let z := 2 ^ 25 + 8 * (F.kit.gen.size + F.kit.enc.size + F.kit.dec.size)
  ((∀ p, (S.euf p).size ≤ z) ∧ (∀ y, (S.kem y).size ≤ z) ∧ S.msis.size ≤ z ∧ ∀ τ < F.U, (S.key τ).size ≤ z ∧ (S.sis τ).size ≤ z) ∧
  ∀ g t qI w x (A : Rival F w), F.kit.Within (4 * g + 2 ^ 17) t → Bounded (stock F.L) F.kit.kem qI → Capped A x →
    Costed S g t A x ∧ Ruled S g A x qI ∧ InNumbers S g A x qI ∧ Shadowed S g A x qI
/-- **The steps in numbers,** before any query, for moves of `2^19` bits, one attempt to fix the list, `2^10` signatures in an output of `2^26` bits, 1,000 passes,
a permutation at `2^20` and an algorithm of the KEM in `2^32` steps at the higher price. Each move of each program is charged `2^47` steps or more, so a program takes at most `2^112` steps for `2^64` moves, and
`2^73` if the list is the one move (if each move tries to fix the list, under `2^120`, and over `2^118` at 128 parties). At 128 parties moves of `2^19` bits hold messages of 47,000 bytes. The copies of the tables hold `2^84` bits, in slots of 2,061 bits at addresses
of 73 bits. Each of the `2 U` lattice solvers takes all these steps, whatever key the moves serve: `2^153` steps together at `U = 2^40`. The rest is computed.
If an advantage is at most the steps over `2^λ`, these steps alone put the lattice terms at `2^(153.7 - λ)` (`2^(176.7 - λ)` at `U = 2^63`), the forgers at
`2^(119 - λ)` and the distinguishers at `2^(125 - λ)`. With `2^128` classical queries at the prices of `Quickly` and `g = 2^13`, the lattice terms are `2^(186.6 - λ)`
for queries of `H` and `2^(190 - λ)` for commitments (`2^(196.9 - λ)` at `g = 2^20`), beside the adversary's own work: a loss of 46 to 49 bits on that work. If the
rule holds for the square of the advantage alone, the steps alone give `2^(96.7 - λ/2)` for MLWE, void up to `λ = 193`, and `2^(69 - λ/2)` for IND-CCA, and with
those queries MLWE is void up to `λ = 226` on `H` and 229 on commitments. -/
def StepCounts : Prop := ∀ F : Form, F.Ok → F.L ≤ 1000 → ∀ g ≤ 2 ^ 20, ∀ qD v, steps F (2 ^ 10) g (2 ^ 32) ⟨2 ^ 64, qD, v, 1, 2 ^ 19, 2 ^ 26⟩ ≤ 2 ^ 112 ∧
  steps F (2 ^ 10) g (2 ^ 32) ⟨1, qD, v, 1, 2 ^ 19, 2 ^ 26⟩ ≤ 2 ^ 73 ∧ (2 ^ 64 + 1) * 2 ^ 20 < 2061 * 2 ^ 73 ∧ 2 * 2 ^ 40 * 2 ^ 112 = 2 ^ 153
/-- **The factor on a query** in superposition, at a permutation of 148,000 units and addresses of 73 bits. A commitment under a key id or a name of 64
bytes fits one block. Its own call squeezes the digest and the entries that it reads, at 24 bits in the first part and `k` bits in the second. With two
passes of the routine, adversary and lattice solver pay at most 12.9 times this call at the 23 bits of the model, and 15.6 times at the 11 to 13 bits
of the rows. If it reads one part alone, as the parties do, they pay at most 10.8 times the call. On `H` they pay at most 5.4 times the call if the
adversary absorbs each query anew, and `Ladder.FactorKept` gives the factors on kept states (up to 16.2). A query that is passed on costs at most
3.001 times the price `p` of the call on the same code, where `p` is at least one permutation and is taken as the adversary's own price. Not counted are kept
states on `G` and in the forgers, the distinguishers and the solver of MSIS: a long query that is passed on then has no bound, about 270 times for a request of
128 parties (`code/calc/methods/counted_factors.py`). Nor is the length of codes against byte forms: a code holds a digest for each of the `N` parties, so a key
of two makers among 128 pays
about 62 times the specification's call. A cheaper permutation
gives larger factors. -/
def Factor : Prop := (∀ k ∈ [11, 12, 13, 23], ∀ m m', let own := 148000 * ((512 + 24 * m + k * m' + 1087) / 1088); let f := 10 * (own + 2 * commitUnits 73 148000 512 m m')
    f ≤ 156 * own ∧ (k = 23 → f ≤ 129 * own) ∧ (m = 0 ∨ m' = 0 → f ≤ 108 * own)) ∧
  (∀ n, ∀ r ≤ 2050, let own := 148000 * (8 * n / 1088 + max 1 ((r + 1086) / 1088))
    10 * (own + 2 * (lookUnits 73 148000 (8 * n) r + 32)) ≤ 54 * own) ∧ ∀ p ≥ 148000, 1000 * (p + 2 * (p + 32)) ≤ 3001 * p
/-- The shapes of queries hold their codes, each query is of one of the seven kinds, and the lent shapes hold the answers. -/
def Shapes : Prop := ∀ F : Form, F.Ok → ∀ E, ownLent.Fits (Plain F.G) E (2 ^ 17) ∧ hashLent.Fits (Plain F.G) E (2 ^ 17) ∧
  (∀ y : Step F, y.isHash → ∃ k < 7, ∃ v, (query k (known v)).Holds (code y)) ∧ (∀ ℓ (y : Bytes), 8 * y.length ≤ ℓ → (query 0 (bits (ℓ + 1))).Holds (code (.core (.h y) : Step F))) ∧
  (∀ ℓ h i sd, 8 * h.length ≤ ℓ → (query 1 (fields 0 ℓ)).Holds (code (.core (.g (.commit (.piece h i) sd)) : Step F))) ∧
  ∀ k i sd, (query 1 (fields 1 512)).Holds (code (.core (.g (.commit (.token k i) sd)) : Step F))
/-- The codes are one to one (for replies on queries and neat moves), the strings are apart, and inputs and answers fit the bounds of `Runs`. -/
def Coding : Prop := ∀ F : Form, F.Ok → Function.Injective (code (α := Step F)) ∧ (∀ y : Step F, y.isHash ∨ Neat y → Function.Injective (code (α := y.Reply))) ∧
  (∀ w, Function.Injective (code (α := Output F.G (stock F.L) w))) ∧ Function.Injective (code (α := Own F.G)) ∧ (∀ z : Own F.G, Function.Injective (code (α := z.Ans))) ∧
  (strings F.G F.kit).Apart ∧ (∀ i : Instance, (code i).size ≤ 2 ^ 18) ∧ (∀ e c k, Small e → Small c → (code ((e, c, k) : Challenge)).size ≤ 2 ^ 18) ∧
  (∀ z (y : Plain F.G z), (code y).size ≤ 2 ^ 17) ∧ ∀ sk m, Leaves (fun o : Option Sig => (code o).size ≤ 2 ^ 17) ((stock F.L).sign sk m)
/-- A program with further oracles as one with `H` alone, which draws their answers. -/
def drawing {α β : Type} (p : Prog _ (Beyond G β) α) : Prog (Bytes ⊕ Bytes) (Two (fun _ => Out) fun _ => Option β) α := aside Own.law (p.via fun
  | .inl (.inl y) => call (R := Two (Two _ _) Own.Ans) (.inl (.inl y)) | .inl (.inr z) => call (R := Two (Two _ _) Own.Ans) (.inr z)
  | .inr m => call (R := Two (Two _ fun _ => Option β) Own.Ans) (.inl (.inr m)))
/-- So the further oracles change no advantage of a forger or a distinguisher. -/
def Worlds : Prop := ∀ F : Form, (∀ B, (realm F.G).euf65 false F.L B = World.rom.euf65 false F.L fun pk => drawing (B pk)) ∧
  ∀ D, (F.kit.among F.G).cca (realm F.G).env D = F.kit.kem.cca World.rom.env fun c => drawing (D c)
/-- The simulator's calls for hints are small, as `Cost.Leak.Bridged` asks. -/
def SmallCalls : Prop := ∀ F : Form, F.Ok → ∀ E (𝒜 : Player F.G (Forgery F.G)) qS qD v τ, Sends 𝒜 qS qD v → Leak.Capped (toLeak E 𝒜 τ) v
/-- **Quantum adversaries.** Around them each program is a quantum program with the same queries and layers, and the bounds on steps and circuits hold in
each state that can occur. In the usual model, for an adversary whose routines make `j` calls, a program makes at most `2 j k` queries and layers for
each of its own, with `k = 2` for the lattice solvers and `k = 1` else. -/
def Lifts : Prop := ∀ (F : Form) (w : ℕ) (Q' I' α' : Type) (R' : Q' → Type) [Data Q'] [∀ x, Data (R' x)] [Data I'] [Data α'] [Nonempty α'] (M : Reduction)
  (A : Quantum.Attacker (Start F) (Step F) Move.Reply (Output F.G (stock F.L) w)) more o k ok (g T j q d h : ℕ) (i : I'),
  0 < g → (code i).size ≤ 2 ^ 18 → A.Caps Move.isHash j q d h → let E := library g more; Runs R' E M I' α' A.shadow T o k ok → let n := T / g + k * h
    Superposed.Lifted α' R' E M Move.isHash A i o k j q d ∧ Superposed.Lives α' R' E (2 ^ 17) (fun _ => true) M Move.isHash A i ok n ∧
    Superposed.Unrolls α' R' E (2 ^ 17) (Sum.elim o fun _ => false) M Move.isHash A i (2 * (j * k) * q) (2 * (j * k) * d) n
end Cost.Flurry
