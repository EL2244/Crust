import RobustTools.Statement.Accounts

/-! # Accounts on grids: the first claim of specs/exact-robust.md, and Lemma A for it

In step 1 of section 4 of specs/exact-robust.md each row takes one weight, and the rows of a dot modulo `p` are joined under their weights, so a dot folds one product for each term
and lane, whatever its number of rows. This file states such accounts for any check rings and claims Lemma A of proofs/exact-robust.md for them, with the terms of
`Statement/Forms` and `Statement/Accounts`.

A statement lists the entries of `Y`, the *right* factors, which read the hand and the wires of inputs. Each row has one left factor for each of them, and entry `k` of `X` is the
weighted sum of the left factors `k` of all rows. A product of a single row is an entry whose left factor is zero in all other rows (`LoneRow`), and a grid is a run of entries and rows
(`GridRows`). An input has a value, which an honest prover computes from its hand, and no row but those that the statement lists. `shape` is the plain statement with all
products one by one. It gives the wires, the places in use, the masks and the simulated parts. A level cuts its entries into blocks as the
engine does, with zeros after the last entry.

**What stands.** The other departures and limits of those two files stand: block counts of 1, the last part, typed inputs of the hash, a step that reads its round, coins that come with
the answer for their digest, the refusals on the form of a summary and the first call on a statement. The weights `ω_g ζ^i` of the stars of robust Frazil are not covered. -/
noncomputable section
namespace RobustTools
open Finset Function Classical Common
open RobustTools.Checks (said coin depth Used talk)
open RobustTools.Accounting (masked drawn)
open SeedEngine (Points Sets Triple Hashing)
open scoped Polynomial ENNReal
namespace Grids

/-- A row: its left factor beside each right factor, by number, and a rest. -/
structure Row (η K : Type) where (left : ℕ → η → K) (rest : η → K)
/-- The statement in one ring: the values of inputs, the number of small inputs, the right factors, rows and block counts. -/
structure Sheet (η K : Type) where
  (values : List (η → K)) (small : ℕ) (right : List (η × (ℕ → K) → K)) (rows : List (Row (η × (ℕ → K)) K)) (blocks : List ℕ)

section OneRing
variable {η K : Type} [CommRing K]
/-- The value of a row. -/
def Row.eval (q : Row η K) (right : List (η → K)) (v : η) : K := ∑ k ∈ range right.length, q.left k v * (right.map (· v)).getD k 0 + q.rest v
namespace Sheet
variable (x : Sheet η K)
/-- The plain statement with all products one by one. -/
def shape : Claim η K := ⟨x.values.map (⟨[], ·⟩), x.small, x.rows.map fun q => ⟨x.right.mapIdx fun k φ => (q.left k, φ), q.rest⟩, x.blocks⟩
/-- All rows are zero on the wires `v`. -/
def Holds (v : η × (ℕ → K)) : Prop := ∀ q ∈ x.rows, q.eval x.right v = 0
/-- At most `cap` rows, and block counts that fold one product for each right factor and `x₀` to one wire. -/
def Ok (cap : ℕ) : Prop := x.rows.length ≤ cap ∧
  if x.shape.Plain then x.blocks = [] else (∀ b ∈ x.blocks, 1 ≤ b ∧ b ≤ 8) ∧ x.right.length < x.blocks.prod
/-- The first claim for the weights `ω`: the weighted sums of left factors and then `x₀`, the right factors, and minus the rests. -/
def start (ω : ℕ → K) (v : η × (ℕ → K)) (x₀ : K) : Triple Unit K where
  X _ k := if k < x.right.length then (x.rows.zipIdx.map fun y => ω y.2 * y.1.left k v).sum else if k = x.right.length then x₀ else 0
  Y _ k := (x.right.map (· v)).getD k 0
  Z _ := -(x.rows.zipIdx.map fun y => ω y.2 * y.1.rest v).sum
/-- The number of entries after `l` levels. A level cuts `n` entries into `b` blocks of `⌈n / b⌉`. -/
def size : ℕ → ℕ
  | 0 => x.right.length + 1
  | l + 1 => (size l + x.blocks.getD l 0 - 1) / x.blocks.getD l 0
end Sheet
/-- The first `n` entries of a claim, and zeros after them. -/
def cut (d : Triple Unit K) (n : ℕ) : Triple Unit K := ⟨fun u k => if k < n then d.X u k else 0, fun u k => if k < n then d.Y u k else 0, d.Z⟩

/-- A row with products of its own, whose right factors stand from place `n` on. -/
def lone (q : Quad η K) (n : ℕ) : Row η K := ⟨fun k => if n ≤ k then (q.prods.map (·.1)).getD (k - n) 0 else 0, q.rest⟩

/-- A dot modulo `p`, as `Grid` in code/seed-engine/src/check/prove.rs: its sizes, the left side by row, term and lane, the right side by column, term and lane, and the linear parts
by row, column and lane. -/
structure Grid (η K : Type) where
  (outer rows cols inner : ℕ) (left right lin : ℕ → ℕ → ℕ → η → K)
namespace Grid
variable (g : Grid η K) (θ : ℕ → K)
/-- The value at row `r`, column `c` and lane `o`. -/
def lane (r c o : ℕ) (v : η) : K := ∑ b ∈ range g.inner, g.left r b o v * g.right c b o v + g.lin r c o v
/-- The right factors, by term and lane, with the columns along `θ`. -/
def entries : List (η → K) := (List.range (g.inner * g.outer)).map fun k v => ∑ c ∈ range g.cols, θ c * g.right c (k / g.outer) (k % g.outer) v
/-- Row `r` at lane `o`, if the entries stand from place `n` on. -/
def line (n r o : ℕ) : Row η K :=
  ⟨fun k => if n ≤ k ∧ k < n + g.inner * g.outer ∧ (k - n) % g.outer = o then g.left r ((k - n) / g.outer) o else 0,
    fun v => ∑ c ∈ range g.cols, θ c * g.lin r c o v⟩
/-- One row for each row of the dot and each lane. -/
def lines (n : ℕ) : List (Row η K) := (List.range (g.rows * g.outer)).map fun i => g.line θ n (i / g.outer) (i % g.outer)
end Grid
end OneRing

/-! ## Steps 1 to 3 -/
abbrev Statement (G : Checks) := (c : G.Rg) → Sheet (G.η c) (G.K c)
section Steps
variable {G : Checks} (S : Statement G) (t : G.Talk) (c : G.Rg)
/-- Each row has a weight of its own. -/
def Own (G : Checks) : Prop := ∀ c, Set.InjOn (fun p => (G.pair c p).1) (Set.Iio G.cap)
def shape : G.Statement := fun c => (S c).shape
/-- The weight of row `p`, one coin of the first call. -/
def weight (p : ℕ) : G.K c := (t[0]?.map fun y => (y.2 c).1.1 (G.pair c p).1).getD 0
/-- All factors and rests are affine. -/
def Straight : Prop := ∀ c, (∀ φ ∈ (S c).right, Affine (G.forms c) φ) ∧
  ∀ q ∈ (S c).rows, (∀ k < (S c).right.length, Affine (G.forms c) (q.left k)) ∧ Affine (G.forms c) q.rest
/-- All rows are zero on the hand, with the inputs `e`. -/
def Sound (h : G.Hand) (e : G.Part) : Prop := ∀ c, (S c).Holds ((shape S c).wires (h c) (e c))
def Valid : Prop := ∀ c, (S c).Ok G.cap
/-- The claim after `n` levels, on the hand `h`. -/
def folded (h : G.Held c) : ℕ → Triple Unit (G.K c)
  | 0 => (S c).start (weight t c) ((shape S c).wires h (said t c 0)) (h.2 .last)
  | n + 1 => cut ((folded h n).next (G.node c) ((shape S c).blocks.getD n 0) ((S c).size (n + 1)) ()
      (fun m => h.2 (.level n m) + said t c (n + 1) m) (coin t c (n + 1))) ((S c).size (n + 1))
/-- `Δ = x Y - Z + ϑ (X - x)`, or `-Z` in a ring with no product. -/
def delta (h : G.Held c) : G.K c :=
  let d := folded S t c h (shape S c).blocks.length
  let x := said t c (depth (shape S) + 1) 0
  if (shape S c).Plain then -d.Z () else x * d.Y () 0 - d.Z () + coin t c (depth (shape S) + 1) * (d.X () 0 - x)
/-- The next part of an honest prover with the hand `h`. -/
def part (h : G.Hand) : G.Part := fun c m =>
  let n := t.length
  if Used (shape S) c n m then
    if n = 0 then ((shape S c).inner[m]?.map (·.eval (h c).1)).getD 0 - (h c).2 (.input m)
    else if n ≤ depth (shape S) then (folded S t c (h c) (n - 1)).part (G.node c) ((shape S c).blocks.getD (n - 1) 0) ((S c).size n)
      (G.node c m) () - (h c).2 (.level (n - 1) m)
    else (folded S t c (h c) (shape S c).blocks.length).X () 0
  else 0
/-- The message of an honest prover with its coins. It sends nothing if a row is not zero on its points. -/
def prove {Q Dg : Type} {R : Q → Type} (hash : ℕ → Dg → G.Part → Prog Q R (Dg × G.Coins)) (h : G.Hand) (st : Dg) : Prog Q R (Option G.Talk) :=
  if Sound S h (part S [] h) then talk (shape S) hash (fun t => pure (part S t h)) (depth (shape S) + 2) st [] else pure none
/-- The error of the claim after the parts so far, and `Δ` after the last one. -/
def slip (h : G.Held c) : G.K c :=
  if t.length ≤ depth (shape S) + 1 then
    let n := min (t.length - 1) (shape S c).blocks.length
    (folded S t c h n).error (if (shape S c).Plain then 0 else ((S c).size n))
  else delta S t c h
/-- In each ring with a false row the error is not zero. -/
def Caught (h : G.Hand) : Prop := t = [] ∨ ∀ c, ¬ (S c).Holds ((shape S c).wires (h c) (said t c 0)) → slip S t c (h c) ≠ 0
/-- A whole message on a valid statement has a false row in a ring where `Δ` is zero. -/
def Fooled (h : G.Hand) : Prop :=
  Valid S ∧ t.length = depth (shape S) + 2 ∧ ∃ c, ¬ (S c).Holds ((shape S c).wires (h c) (said t c 0)) ∧ delta S t c (h c) = 0
end Steps

/-! ## Messages and answers, as in `RobustTools/Statement/Accounts` -/
section Acts
variable {H : Type} [Fintype H] {f : ℕ} (G : Accounting H f)
/-- An honest `j` proves a statement, or holder `l` answers on a summary of `j`. -/
inductive Act
  | prove (j : H) (st : G.Dg) (S : Statement G.toChecks) (h : H → G.Hand)
  | answer (j : H) (sm : G.Sm) (l : H) (y : G.Masks → H → G.veils.Vals)
variable {G} in
@[reducible] def Act.Ans : Act G → Type | .prove .. => Option G.Talk | .answer .. => G.veils.Vals
/-- The answers, the points under each label, the accounts of honest provers, and whether the caller has fouled. -/
structure Log where
  (said : G.veils.Said) (first : H → G.Sm → Option (G.Masks → H → G.veils.Vals))
  (proved : H → G.Dg → Option (Statement G.toChecks × (H → G.Hand) × Option G.Talk)) (foul : Prop)
variable {G}
def Log.start : Log G := ⟨fun _ _ _ => none, fun _ _ => none, fun _ _ => none, False⟩
/-- The promises of the caller are those for plain statements. -/
def Log.Fouls (L : Log G) : Act G → Prop
  | .prove j st S h => j ∈ G.corrupt ∨ L.proved j st ≠ none ∨ ¬ (Valid S ∧ Straight S ∧ depth (shape S) ≤ G.deep ∧
      Sound S (h j) (part S [] (h j)) ∧ ∀ c, (shape S c).inner.length ≤ G.wide ∧ Fit (G.pts c) (G.forms c) Set.univ f (h · c) ∧
        ∀ i < (shape S c).small, part S [] (h j) c i ∈ (G.emb c).range)
  | .answer j sm l y => l ∈ G.corrupt ∨ (∃ y', L.first j sm = some y' ∧ y' ≠ y) ∨
      if j ∈ G.corrupt then ∃ w, (∃ c, ¬ Lies (G.pts c) Set.univ f (y w · c)) ∨ ∃ l' ∈ G.corrupt, y w l' ≠ y 0 l'
      else ¬ ∃ st S h t, L.proved j st = some (S, h, some t) ∧ ∃ k : H → G.veils.Vals,
        (∀ c, (G.pts c).Shares ((G.pts c).x j) Set.univ f (k · c) 0) ∧ ∀ w l c, y w l c = delta S t c (masked w j st (shape S) l (h l) c) + k l c
variable {Q : Type} {R : Q → Type} (hash : ℕ → G.Dg → G.Part → Prog Q R (G.Dg × G.Coins))
/-- The honest steps on the streams `w` and `ω`. -/
def real (w : G.Masks) (ω : G.veils.Table) : (x : Q ⊕ Act G) → Prog Q R (Two R Act.Ans x)
  | .inl z => call z
  | .inr (.prove j st S h) => prove S hash (masked w j st (shape S) j (h j)) st
  | .inr (.answer j sm l y) => pure (Veiling.answer ω j sm l (y w l))
/-- The simulation. A message reads the shape of the statement alone, and an answer reads the values on `C` alone. -/
def ideal : (x : Q ⊕ Act G) → Log G → Prog Q R (Two R Act.Ans x × Log G)
  | .inl z, L => (·, L) <$> call z
  | .inr (.prove j st S h), L => do
    let t ← talk (shape S) hash (fun t => sample (drawn (shape S) t)) (depth (shape S) + 2) st []
    pure (t, { L with proved := update L.proved j (update (L.proved j) st (some (S, h, t))), foul := L.foul ∨ L.Fouls (.prove j st S h) })
  | .inr (.answer j sm l y), L => do
    let u ← sample (unif G.veils.Vals)
    let m := L.said.next j sm l (fun l' => y 0 l') u
    pure (m, { L with
      said := L.said.note j sm l m, first := update L.first j (update (L.first j) sm (some y)), foul := L.foul ∨ L.Fouls (.answer j sm l y) })
end Acts
end Grids
open Grids

/-- **A row with products of its own** has its value, wherever its right factors stand. -/
def LoneRow : Prop := ∀ (η K : Type) [CommRing K] (q : Quad η K) (pre post : List (η → K)) (v : η),
  (lone q pre.length).eval (pre ++ q.prods.map (·.2) ++ post) v = q.eval v

/-- **The rows of a grid.** Wherever its entries stand, a row is the sum of its columns along `θ`. Under the weights `ω` of its rows the entry of `X` at term `b` and lane `o` is the
weighted sum of the left sides there. If `θ` is independent over a ring that holds all values, the rows are zero exactly if all values are. -/
def GridRows : Prop := ∀ (η K : Type) [CommRing K] (g : Grid η K) (θ : ℕ → K) (pre post : List (η → K)) (v : η),
  (∀ r, ∀ o < g.outer, (g.line θ pre.length r o).eval (pre ++ g.entries θ ++ post) v = ∑ c ∈ range g.cols, θ c * g.lane r c o v) ∧
  (∀ (ω : ℕ → K), ∀ b < g.inner, ∀ o < g.outer, ((g.lines θ pre.length).zipIdx.map fun y => ω y.2 * y.1.left (pre.length + (b * g.outer + o)) v).sum =
    ∑ r ∈ range g.rows, ω (r * g.outer + o) * g.left r b o v) ∧
  ∀ (V : Type) [CommRing V] [Algebra V K], LinearIndependent V (fun c : Fin g.cols => θ c) →
    (∀ r < g.rows, ∀ c < g.cols, ∀ o < g.outer, g.lane r c o v ∈ (algebraMap V K).range) →
    ((∀ q ∈ g.lines θ pre.length, q.eval (pre ++ g.entries θ ++ post) v = 0) ↔ ∀ r < g.rows, ∀ c < g.cols, ∀ o < g.outer, g.lane r c o v = 0)

/-- **A summary fixes `Δ`.** It is affine in the wires. Up to its constant term it reads only the factors and rests without their constants, the number of inputs, the block counts,
the coins and `x`, and no input. -/
def GridDelta : Prop := ∀ (G : Checks) (S S' : Statement G) (t t' : G.Talk) (c : G.Rg), G.Ok → Straight S →
  Affine (G.forms c) (delta S t c) ∧ ((∀ c, (S c).blocks = (S' c).blocks) → (S c).values.length = (S' c).values.length →
    List.Forall₂ Alike (S c).right (S' c).right →
    List.Forall₂ (fun q q' => (∀ k < (S c).right.length, Alike (q.left k) (q'.left k)) ∧ Alike q.rest q'.rest) (S c).rows (S' c).rows →
    t.map (·.2 c) = t'.map (·.2 c) → said t c (depth (shape S) + 1) 0 = said t' c (depth (shape S) + 1) 0 → Alike (delta S t c) (delta S' t' c))

/-- **A true account has `Δ(j) = 0`,** on all coins. -/
def GridTrue : Prop := ∀ (G : Checks) (S : Statement G) (t : G.Talk) (h : G.Hand), G.Ok → Valid S → t.length = depth (shape S) + 2 →
  (∀ n (hn : n < t.length), t[n].1 = part S (t.take n) h) → Sound S h (part S [] h) → ∀ c, delta S t c (h c) = 0

/-- **Each call frees a false account with chance at most `14/k` for each ring,** and a whole message that is caught is not fooled. -/
def GridRounds : Prop := ∀ (G : Checks) (S : Statement G) (t : G.Talk) (h : G.Hand), G.Ok → Own G → Valid S → Caught S t h →
  ¬ Fooled S t h ∧ ∀ e, mean (unif G.Coins) (fun a => ind (¬ Caught S (t ++ [(e, a)]) h)) ≤ G.perCall

/-- **Accounts on grids are sound under hashed coins** (Lemma A (a)), in the game of `RobustTools.AccountsSound` and with its terms. -/
def GridSound : Prop := ∀ (G : Checks) (Name Dg : Type) [Fintype Dg] [Nonempty Dg] (claim : Name → Statement G), G.Ok → Own G →
  ∀ (A : Prog (Named.Ask Name (Dg → G.Hand) Dg G.Part) (Named.Ask.Ans G.Coins) (Name × List G.Part)) (Q : ℕ),
    let game := Named.cheats G.Coins (fun x v g t => Fooled (claim x) t (v g)) A
    game.Calls (fun _ => true) Q → (Hashing.oracle _).law game True ≤ Q * G.perCall + 2 * Q ^ 2 / Fintype.card Dg

/-- **The view of accounts on grids** (Lemma A (b)). Whatever answers the hash, the honest steps on uniform streams and the simulation give each caller one distribution off a foul. -/
def GridAccounts : Prop := ∀ (H : Type) [Fintype H] (f : ℕ) (G : Accounting H f), G.Fine → ∀ (Q : Type) (R : Q → Type) (E : Env Q R)
    (hash : ℕ → G.Dg → G.Part → Prog Q R (G.Dg × G.Coins)) (α : Type) (A : Prog (Q ⊕ Act G) (Two R Act.Ans) α),
  Within ((unif (G.Masks × G.veils.Table)).bind fun w => E.law (A.via (real hash w.1 w.2))) (E.law (A.serve (ideal hash) .start)) (·.foul) 0

/-- **An account on grids ends with the right name** (Lemma A (a) and (c), on values), as in `RobustTools.AccountVerdict`. -/
def GridVerdict : Prop := ∀ (H : Type) [Fintype H] (f : ℕ) (G : Checks) (S : Statement G) (t : G.Talk) (c : G.Rg) (π : Points H (G.K c))
    (a : G.K c) (C T : Finset H) (h : H → G.Hand) (j : H) (p : Sets H f → G.K c) (z : H → G.K c) (g : (G.K c)[X]),
  G.Ok → Valid S → Straight S → t.length = depth (shape S) + 2 → Fit π (G.forms c) Set.univ f (h · c) → #C ≤ f →
  (∀ l ∉ C, z l = delta S t c (h l c) + veil π a j p l) → 2 * f + 1 ≤ #T → g.natDegree ≤ f → (∀ l ∈ T, g.eval (π.x l) = z l) →
    ((∀ n (hn : n < t.length), t[n].1 = part S (t.take n) (h j)) → Sound S (h j) (part S [] (h j)) → g.eval (π.x j) = 0) ∧
    (¬ (S c).Holds ((shape S c).wires (h j c) (said t c 0)) → ¬ Fooled S t (h j) → g.eval (π.x j) ≠ 0)

end RobustTools
