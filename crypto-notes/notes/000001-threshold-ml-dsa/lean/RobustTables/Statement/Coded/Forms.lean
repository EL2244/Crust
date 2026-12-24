import RobustTools.Statement.Accounts

/-! # Accounts on finite data: forms, statements and steps

`RobustTools/Statement/Forms` and `Accounts` read rows, parts and streams as functions. Here a form is a list of coefficients and wires, a part is a list of ring elements, and a
stream is read label by label. Each step of an account is written again on these lists, and the claims say that it has the value of the step on functions.

A row is a sum of products of two affine forms and a rest, so no row has degree three. A fold keeps its vectors as lists, which never grow, so it skips the zero entries past their ends. The first
section has no classical choice: Lean compiles it from equality tests on ring elements and wires. No step is counted. -/
namespace RobustTables.Coded
open Finset Function Common RobustTools
open SeedEngine (Points Sets Meets lag)

/-- An affine form: a constant, and coefficients with wires. -/
structure Lin (W K : Type) where (const : K) (terms : List (K × W))
/-- A row: products of two forms, and a rest. -/
structure Row (W K : Type) where (prods : List (Lin W K × Lin W K)) (rest : Lin W K)
/-- A statement in one ring. Its rows also read the wires of inputs, by number. -/
structure Sheet (W K : Type) where (inner : List (Row W K)) (small : ℕ) (rows : List (Row (W ⊕ ℕ) K)) (blocks : List ℕ)
/-- A claim of the check: two vectors and a value. -/
structure Lists (K : Type) where (X Y : List K) (Z : K)

section OneRing
variable {W W' K η : Type} [CommRing K]
namespace Lin
def eval (a : Lin W K) (u : W → K) : K := a.const + (a.terms.map fun y => y.1 * u y.2).sum
def num (k : K) : Lin W K := ⟨k, []⟩
def wire (y : W) : Lin W K := ⟨0, [(1, y)]⟩
def add (a b : Lin W K) : Lin W K := ⟨a.const + b.const, a.terms ++ b.terms⟩
def times (k : K) (a : Lin W K) : Lin W K := ⟨k * a.const, a.terms.map fun y => (k * y.1, y.2)⟩
def total (l : List (Lin W K)) : Lin W K := l.foldr add (num 0)
def rename (f : W → W') (a : Lin W K) : Lin W' K := ⟨a.const, a.terms.map fun y => (y.1, f y.2)⟩
variable [DecidableEq W] [DecidableEq K]
/-- The coefficient of a wire. -/
def coeff (a : Lin W K) (y : W) : K := (a.terms.map fun x => if x.2 = y then x.1 else 0).sum
/-- The *tidy* form: each wire once, in the order of the numbers `rank`, and no coefficient zero. -/
def tidy (rank : W → ℕ) (a : Lin W K) : Lin W K :=
  ⟨a.const, (((a.terms.map (·.2)).dedup.mergeSort fun y y' => rank y ≤ rank y').map fun y => (a.coeff y, y)).filter (·.1 ≠ 0)⟩
end Lin
namespace Row
def eval (q : Row W K) (u : W → K) : K := (q.prods.map fun y => y.1.eval u * y.2.eval u).sum + q.rest.eval u
def each (f : Lin W K → Lin W' K) (q : Row W K) : Row W' K := ⟨q.prods.map fun y => (f y.1, f y.2), f q.rest⟩
/-- The row of input `i`: its inner form less its wire. -/
def less (q : Row W K) (i : ℕ) : Row (W ⊕ ℕ) K := let r := q.each (Lin.rename .inl); ⟨r.prods, r.rest.add ⟨0, [(-1, .inr i)]⟩⟩
/-- The row as functions of a hand, where `pt` gives the points of a hand on the wires. -/
def read (pt : η → W → K) (q : Row W K) : Quad η K :=
  ⟨q.prods.map fun y => (fun v => y.1.eval (pt v), fun v => y.2.eval (pt v)), fun v => q.rest.eval (pt v)⟩
end Row
namespace Sheet
variable (x : Sheet W K)
def read (pt : η → W → K) : Claim η K := ⟨x.inner.map (·.read pt), x.small, x.rows.map (·.read fun v => Sum.elim (pt v.1) v.2), x.blocks⟩
def tidy [DecidableEq W] [DecidableEq K] (rank : W → ℕ) : Sheet W K :=
  ⟨x.inner.map (·.each (·.tidy rank)), x.small, x.rows.map (·.each (·.tidy (Sum.elim (2 * rank ·) (2 * · + 1)))), x.blocks⟩
def all : List (Row (W ⊕ ℕ) K) := x.inner.mapIdx (fun i q => q.less i) ++ x.rows
/-- The number of products. -/
def count : ℕ := (x.all.map (·.prods.length)).sum
/-- The test on rows and block counts. -/
def ok (cap : ℕ) : Bool := x.all.length ≤ cap && if x.count = 0 then x.blocks = [] else x.blocks.all (fun b => 1 ≤ b && b ≤ 8) && x.count < x.blocks.prod
/-- The points on all wires, from the points `u`, the masks `μ` and the inputs `e`. -/
def wires (u : W → K) (μ : Mask → K) (e : List K) : W ⊕ ℕ → K := Sum.elim u fun i => if i < x.inner.length then μ (.input i) + e.getD i 0 else 0
def holds [DecidableEq K] (v : W ⊕ ℕ → K) : Bool := x.all.all fun q => q.eval v = 0
/-- The first claim for the weights `ω`. -/
def start (ω : ℕ → K) (v : W ⊕ ℕ → K) (x₀ : K) : Lists K := let l := x.all.zipIdx
  ⟨(l.flatMap fun y => y.1.prods.map fun z => ω y.2 * z.1.eval v) ++ [x₀], l.flatMap fun y => y.1.prods.map (·.2.eval v),
    -(l.map fun y => ω y.2 * y.1.rest.eval v).sum⟩
end Sheet
/-- A fold of `b` blocks of length `B`, with the weights `L` of the nodes. It has no more entries than `X`. -/
def fold (L : ℕ → K) (b B : ℕ) (X : List K) : List K :=
  (List.range (min B X.length)).map fun k => ((List.range b).map fun m => L m * X.getD (m * B + k) 0).sum
/-- The claim after a level with the kept values `g`, where `L n m` weighs node `m` among `n`. -/
def Lists.next (c : Lists K) (L : ℕ → ℕ → K) (b B : ℕ) (g : ℕ → K) : Lists K := let n := 2 * b - 1
  ⟨fold (L b) b B c.X, fold (L b) b B c.Y, L n 0 * c.Z + (((List.range' 1 (n - 1)).map fun m => L n m * g m).sum - L n 0 * ((List.range' 1 (b - 1)).map g).sum)⟩
/-- The inner product of both folds. -/
def Lists.part (c : Lists K) (L : ℕ → K) (b B : ℕ) : K := (List.zipWith (· * ·) (fold L b B c.X) (fold L b B c.Y)).sum
/-- The list without the zeros at its end. -/
def trim [DecidableEq K] (l : List K) : List K := l.rdropWhile (· = 0)
end OneRing

noncomputable section
open Classical

/-! ## Steps 1 to 3 -/
section Steps
variable (G : Checks) (W : G.Rg → Type)
abbrev Sheets := (c : G.Rg) → Sheet (W c) (G.K c)
abbrev Part := (c : G.Rg) → List (G.K c)
abbrev Talk := List (Part G × G.Coins)
/-- The points of a holder on wires and masks. They are read at the wires and masks that a statement names. -/
abbrev Held (c : G.Rg) := (W c → G.K c) × (Mask → G.K c)
abbrev Hand := (c : G.Rg) → Held G W c
variable {G W}
def Part.read (e : Part G) : G.Part := fun c m => (e c).getD m 0
/-- The input of the hash for a part. A list that ends in zero, which no honest party forms, gets ones behind it. -/
def Part.mark (e : Part G) : G.Part := fun c m => (e c).getD m (if (e c).getLast? = some 0 then 1 else 0)
def Talk.read (t : Talk G) : G.Talk := t.map fun y => (y.1.read, y.2)
/-- The first `n` places of each part. -/
def Talk.write (n : ℕ) (t : G.Talk) : Talk G := t.map fun y => (fun c => trim ((List.range n).map (y.1 c)), y.2)
def Sheets.read (pt : ∀ c, G.η c → W c → G.K c) (S : Sheets G W) : G.Statement := fun c => (S c).read (pt c)
variable (S : Sheets G W) (t : Talk G) (c : G.Rg)
def depth : ℕ := univ.sup fun c => (S c).blocks.length
def said (n : ℕ) : List (G.K c) := (t[n]?.map (·.1 c)).getD []
def coins (n : ℕ) : ((G.A c → G.K c) × (G.B c → G.K c)) × G.K c := (t[n]?.map (·.2 c)).getD 0
def folded (h : Held G W c) : ℕ → Lists (G.K c)
  | 0 => (S c).start (fun p => (coins t c 0).1.1 (G.pair c p).1 * (coins t c 0).1.2 (G.pair c p).2) ((S c).wires h.1 h.2 (said t c 0)) (h.2 .last)
  | n + 1 => (folded h n).next (fun b m => lag (G.node c) b m (coins t c (n + 1)).2) ((S c).blocks.getD n 0) ((S c).blocks.drop (n + 1)).prod
      fun m => h.2 (.level n m) + (said t c (n + 1)).getD m 0
def delta (h : Held G W c) : G.K c :=
  let d := folded S t c h (S c).blocks.length; let x := (said t c (depth S + 1)).getD 0 0
  if (S c).count = 0 then -d.Z else x * d.Y.getD 0 0 - d.Z + (coins t c (depth S + 1)).2 * (d.X.getD 0 0 - x)
/-- Part `n`, from the values `g` at its places. Place 0 of a level is not in use. -/
def laid (n : ℕ) (g : ℕ → G.K c) : List (G.K c) := trim <|
  if n = 0 then (List.range (S c).inner.length).map g
  else if n ≤ depth S then 0 :: (List.range' 1 (2 * (S c).blocks.getD (n - 1) 0 - 2)).map g else if (S c).count = 0 then [] else [g 0]
/-- The next part of an honest prover. -/
def part (h : Hand G W) : Part G := fun c => let n := t.length; let b := (S c).blocks.getD (n - 1) 0
  laid S c n fun m => if n = 0 then ((S c).inner[m]?.map (·.eval (h c).1)).getD 0 - (h c).2 (.input m)
    else if n ≤ depth S then (folded S t c (h c) (n - 1)).part (fun k => lag (G.node c) b k (G.node c m)) b ((S c).blocks.drop n).prod - (h c).2 (.level (n - 1) m)
    else (folded S t c (h c) (S c).blocks.length).X.getD 0 0
def Stops : Prop := ∃ c, ∃ n < (S c).blocks.length, n + 1 < t.length ∧ Meets (G.node c) (coins t c (n + 1)).2
def Sound (h : Hand G W) (e : Part G) : Prop := ∀ c, (S c).holds ((S c).wires (h c).1 (h c).2 (e c))
variable {Q Dg : Type} {R : Q → Type} (hash : ℕ → Dg → Part G → Prog Q R (Dg × G.Coins))
def talk (next : Talk G → Prog Q R (Part G)) : ℕ → Dg → Talk G → Prog Q R (Option (Talk G))
  | 0, _, t => pure (some t)
  | n + 1, g, t => do
    let e ← next t
    let a ← hash (t.length + 1) g e
    if Stops S (t ++ [(e, a.2)]) then pure none else talk next n a.1 (t ++ [(e, a.2)])
def prove (h : Hand G W) (st : Dg) : Prog Q R (Option (Talk G)) :=
  if Sound S h (part S [] h) then talk S hash (fun t => pure (part S t h)) (depth S + 2) st [] else pure none
end Steps

/-! ## Streams, messages and answers -/
section Acts
variable {H : Type} [Fintype H] {f : ℕ} (G : Accounting H f) (W : G.Rg → Type)
/-- The pieces of all masks under one label, and those of a veil. -/
abbrev Pieces := (c : G.Rg) → (Fin G.wide → Sets H f → G.P c) × (Fin G.wide ⊕ Option (Fin G.deep × Fin 15) → Sets H f → G.K c)
abbrev Veil := (c : G.Rg) → Sets H f → G.K c
/-- The labels of streams: a prover with the digest of a statement, or with the digest of a summary. -/
abbrev Spot := (H × G.Dg) ⊕ (H × G.Sm)
variable {G} in
abbrev Spot.Val : Spot G → Type := Two (fun _ => Pieces G) fun _ => Veil G
set_option synthInstance.maxSize 1024 in
instance : Fintype (Pieces G) := inferInstance
variable {G} in
def Spot.law : (z : Spot G) → PMF z.Val | .inl _ => unif (Pieces G) | .inr _ => unif (Veil G)
/-- A prover proves a statement, where `h` is read at `j` alone. Or a holder answers, where `y` reads the masks under the labels `L`. -/
inductive Act
  | prove (j : H) (st : G.Dg) (S : Sheets G.toChecks W) (h : H → Hand G.toChecks W)
  | answer (j : H) (sm : G.Sm) (l : H) (L : List (H × G.Dg)) (y : (H × G.Dg → Pieces G) → H → G.veils.Vals)
variable {G W}
@[reducible] def Act.Ans : Act G W → Type | .prove .. => Option (Talk G.toChecks) | .answer .. => G.veils.Vals
/-- The points of `l` on the masks under one label, from the pieces of the family `F`. -/
def maskAt (F : Finset (Sets H f)) (v : Pieces G) (small : ℕ) (l : H) (c : G.Rg) : Mask → G.K c :=
  let whole (a) := (G.pts c).point (G.emb c (G.slot c)) (only F ((v c).2 a)) l
  fun
  | .input i => if k : i < G.wide then
      if i < small then G.emb c ((G.ptsP c).point (G.slot c) (only F ((v c).1 ⟨i, k⟩)) l) else whole (.inl ⟨i, k⟩) else 0
  | .level n m => if k : n < G.deep ∧ m < 15 then whole (.inr (some (⟨n, k.1⟩, ⟨m, k.2⟩))) else 0
  | .last => whole (.inr none)
/-- A simulated part. -/
def drawn (S : Sheets G.toChecks W) (t : Talk G.toChecks) : PMF (Part G.toChecks) :=
  (unif ((c : G.Rg) → (Fin G.wide → G.P c × G.K c) × (Fin 15 → G.K c))).map fun u c => laid S c t.length fun m =>
    if t.length = 0 then
      if k : m < G.wide then (if m < (S c).small then G.emb c ((u c).1 ⟨m, k⟩).1 else ((u c).1 ⟨m, k⟩).2) else 0
    else if k : m < 15 then (u c).2 ⟨m, k⟩ else 0
variable {Q : Type} {R : Q → Type} (hash : ℕ → G.Dg → Part G.toChecks → Prog Q R (G.Dg × G.Coins))
/-- Reads the masks under a list of labels. -/
def reads (ask : H × G.Dg → Prog Q R (Pieces G)) (L : List (H × G.Dg)) : Prog Q R (H × G.Dg → Pieces G) :=
  (fun l z => (l.lookup z).getD 0) <$> L.mapM fun z => (z, ·) <$> ask z
/-- The honest steps, which read the hidden streams by `hid`. -/
def real (hid : (z : Spot G) → Prog Q R z.Val) : (x : Q ⊕ Act G W) → Prog Q R (Two R Act.Ans x)
  | .inl z => call z
  | .inr (.prove j st S h) => do
    let v : Pieces G ← hid (.inl (j, st))
    prove S hash (fun c => ((h j c).1, (h j c).2 + maskAt G.hidden v (S c).small j c)) st
  | .inr (.answer j sm l L y) => do
    let v ← reads (fun z => hid (.inl z)) L; let ω : Veil G ← hid (.inr (j, sm))
    pure fun c => y v l c + veil (G.pts c) (G.emb c (G.slot c)) j (only G.hidden (ω c)) l
/-- The simulation. It keeps the answers alone. -/
def ideal : (x : Q ⊕ Act G W) → G.veils.Said → Prog Q R (Two R Act.Ans x × G.veils.Said)
  | .inl z, L => (·, L) <$> call z
  | .inr (.prove _ st S _), L => (·, L) <$> talk S hash (fun t => sample (drawn S t)) (depth S + 2) st []
  | .inr (.answer j sm l _ y), L => do
    let u ← sample (unif G.veils.Vals)
    let m := L.next j sm l (fun l' => y 0 l') u
    pure (m, L.note j sm l m)
end Acts
end
end Coded
open Coded Classical Function Finset RobustTools

/-- **Each test on a statement is a test on its lists.** A statement of lists has degree two by its form. -/
def CodedTests : Prop := ∀ (G : Checks) (W : G.Rg → Type) (pt : ∀ c, G.η c → W c → G.K c) (S : Sheets G W) (t : Talk G),
  (Checks.Valid (S.read pt) ↔ ∀ c, (S c).ok G.cap) ∧ (G.Ok → (∀ c y, (pt c · y) ∈ G.forms c) → Checks.Straight (S.read pt)) ∧
  Checks.depth (S.read pt) = depth S ∧ (∀ c, (S.read pt c).all.length = (S c).all.length ∧ (S.read pt c).products.length = (S c).count) ∧
  (Checks.Stops (S.read pt) t.read ↔ Stops S t) ∧
  ∀ (h : G.Hand) (e : Part G), Checks.Sound (S.read pt) h e.read ↔ Sound S (fun c => (pt c (h c).1, (h c).2)) e
/-- **The steps on lists have the values of the steps on functions,** and their lists stay short: after each number of levels a vector has at most one entry for each product and
one more. -/
def CodedSteps : Prop := ∀ (G : Checks) (W : G.Rg → Type) (pt : ∀ c, G.η c → W c → G.K c) (S : Sheets G W) (t : Talk G) (h : G.Hand),
  let h' : Hand G W := fun c => (pt c (h c).1, (h c).2)
  (∀ c, Checks.delta (S.read pt) t.read c (h c) = delta S t c (h' c)) ∧ Checks.part (S.read pt) t.read h = (part S t h').read ∧
  ∀ c n, (folded S t c (h' c) n).X.length ≤ (S c).count + 1 ∧ (folded S t c (h' c) n).Y.length ≤ (S c).count
/-- **One form.** A tidy statement has the functions of the statement, and two statements with the same functions have one tidy form. The input of the hash fixes a part, and it is the
part itself if no list ends in zero. -/
def CodedForms : Prop :=
  (∀ (W K : Type) [CommRing K] (rank : W → ℕ) (x x' : Sheet W K), (x.tidy rank).read id = x.read id ∧ (x.tidy rank).tidy rank = x.tidy rank ∧
    (Injective rank → x.read id = x'.read id → x.tidy rank = x'.tidy rank)) ∧
  ∀ G : Checks, Injective (Part.mark (G := G)) ∧ ∀ e : Part G, (∀ c, trim (e c) = e c) → e.mark = e.read

end RobustTables
