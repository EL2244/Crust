import ExactSeeds.Statement.Rounds
/-! # The dealers of the design

The game of `Statement.Rounds` draws the residues of lines and the hidden summands of gates uniform, and it takes any dealing. Here
the dealers of the design are written out beside a corrupt set `C`. A set `H` of `f` holders contains `C`, and the adversary enters the
bits of all dealers in `H`. A value from seeds is a known part, which the adversary names, plus a *piece* that all of `H` lack, if it has
one. The claims say that uniform pieces give the draws of the model. `Statement.RealDealers` has the game with these dealers.

**Taken as given.** The pieces are uniform and hidden from `H`, which is the matter of the engine on seeds. No proof here needs
that `H` contains `C`. It is what makes the model apply. One set `H` among all holders serves all batches, and corruption is static.
`Sets.Valid` alone admits `N = f`, where nobody holds a piece. A valid profile excludes this case.

**Limits.** The groups of a code lie within one pool of lines, and no pool is written for key generation. The holder at each position of
a code and the right inverse are any functions of the request, so a valid code can hide a hard test in its ties. A reduction that runs
the ties is cheap only where these functions are, as with fixed positions and one inverse for each pool. The adversary names the
leaders of lines and gates, where the design fixes them by the request, and the groups and families of sets follow from the leaders
alone. No adder is written out for the sums of the numbers of leaders, except the ripples on the upper columns of the nonce.

The costs of the design at `f ≤ 3` are those of leaders that open no difference, with dealers in turns. This form is tied
to a dealing on values alone, for one set of leaders in a batch (`TrueTargets`). No game is written for it, a batch with several sets
of leaders is outside the claim, and no claim follows the shares of a carried part from one batch to the next. The form with a
game opens 1,536 values modulo `q` more in each attempt, which these costs do not count. -/
noncomputable section
namespace ExactSeeds.Batch
open Classical Finset Function Common Lines Protocol Matrix
open Sorter (Row)
open LowerBounds.Exact (law)
open scoped BigOperators

/-! ## Pools of lines -/

/-- Each kind of line has a pool of its own, whose lines are numbered from 0. -/
inductive Pool | nonce | round | digit (u : Use) | mask (P : Part)
  deriving Fintype
namespace Pool
variable {N : ℕ}
/-- The modulus, and the number of bits that a dealer enters. -/
abbrev m : Pool → ℕ | nonce | round => q | _ => 1021
@[inherit_doc m] abbrev n : Pool → ℕ | nonce | round => 23 | _ => 10
instance (s : Pool) : NeZero s.m := ⟨by cases s <;> simp⟩
def family : Pool → Family | nonce => .nonce | round => .round | digit _ => .digit | mask _ => .mask
/-- The number of lines in use. -/
def count (G : Program N) (r : BatchReq N) : Pool → ℕ
  | nonce => G.lines r | round => 1536 * r.attempts.length | digit u => G.digits r u | mask P => (G.lay P).slots * made r P
/-- A tie reads `V ≡ ± ξ + Δ`, with the minus sign on masks. -/
def sign (s : Pool) : ZMod s.m := if s.family = .mask then -1 else 1
/-- The public value that line `l` absorbs. -/
def absorbs (D : ℕ → Vec 6 Fq) : (s : Pool) → ℕ → ZMod s.m
  | round, l => D (l / 1536) (.ofNat _ l) | mask P, _ => -if P = .low then 516 else 514 | _, _ => 0
end Pool
/-- A residue for each line. -/
abbrev PerLine := (s : Pool) → ℕ → ZMod s.m
/-- Residues with the indices `ι` for each group of lines. -/
abbrev Cells (ι : Type) := (s : Pool) → ℕ → ι → ZMod s.m
/-- Uniform residues on the first groups of each pool, and zeros on the others. -/
def uniform (ι : Type) [Fintype ι] (groups : Pool → ℕ) : PMF (Cells ι) :=
  (unif ((s : Pool) → Fin (groups s) → ι → ZMod s.m)).map fun x s g => if h : g < groups s then x s ⟨g, h⟩ else 0
variable {N f : ℕ} (G : Program N)
/-- The residues of a batch in the order of their lines, and back. -/
def Residues.line (ξ : Residues) : PerLine
  | .nonce => ξ.nonce | .round => fun l => ξ.round (l / 1536) (.ofNat _ l) | .digit u => ξ.digit u
  | .mask P => fun l => ξ.mask (l / (G.lay P).slots) P (l % (G.lay P).slots)
@[inherit_doc Residues.line] def Residues.of (y : PerLine) (μ : ℕ → Vec 6 Fq) (hidden : ℕ → Gate) : Residues :=
  ⟨y .nonce, fun a k => y .round (1536 * a + k), fun u => y (.digit u),
    fun i P j => if j < (G.lay P).slots then y (.mask P) ((G.lay P).slots * i + j) else 0, μ, hidden⟩
/-- Entries from values in the order of their lines. -/
def Entries.of (y : ℕ → G.nonce.In) (z : ℕ → G.round.In) (T : Pool → ℕ → ℕ) : Entries G :=
  ⟨y, fun a k => z (1536 * a + k), fun u => T (.digit u), fun i P j => T (.mask P) ((G.lay P).slots * i + j)⟩

/-! ## The corrupt set, leaders and gates -/

/-- The sets `C` and `H`. On a line with `f` leaders `ℓ`, the value of a set `T` of `f` holders goes into one summand, that of a leader or that
of the leaders' set (`none`). At a gate, leader `j` adds the bits that it has from the sets in `family ℓ j`. -/
structure Sets (N f : ℕ) where
  (C H : Finset (Fin N)) (summandOf : (Fin f ↪ Fin N) → Finset (Fin N) → Option (Fin f))
  (family : (Fin f ↪ Fin N) → Fin f → Finset (Finset (Fin N)))
/-- The leaders of each place of a gate, the bits that each set gives to each summand, the bits that leaders in `H` use, and the known
part of `μ`. -/
structure Gates (N f : ℕ) where
  (lead : ℕ → Vec 6 (Fin f ↪ Fin N)) (bits : ℕ → Vec 6 (Option (Fin f) → Finset (Fin N) → Fin 10 → Bit))
  (used : ℕ → Vec 6 (Fin f → Fin 10 → Bit)) (drawn : ℕ → Vec 6 Fq)
/-- The same with the pieces `x` added to the bits that `H` gives. -/
def Gates.add (p : Gates N f) (H : Finset (Fin N)) (x : ℕ → Vec 6 (Option (Fin f) → Fin 10 → Bit)) : Gates N f :=
  { p with bits := fun g k o T => p.bits g k o T + if T = H then x g k o else 0 }
namespace Sets
variable (S : Sets N f) (ℓ : Fin f ↪ Fin N)
/-- On a line the leaders' set keeps its own value, and each other set goes to a leader that it lacks. At a gate the sets in the family
of a leader lack this leader, and each set other than the leaders' set lies in some family. -/
def Valid : Prop := S.C ⊆ S.H ∧ #S.H = f ∧
  (∀ ℓ T, #T = f → (S.summandOf ℓ T = none ↔ T = univ.map ℓ) ∧ ∀ j, S.summandOf ℓ T = some j → ℓ j ∉ T) ∧
  ∀ ℓ, (∀ j, ∀ T ∈ S.family ℓ j, ℓ j ∉ T) ∧ ∀ T, #T = f → T ≠ univ.map ℓ → ∃ j, T ∈ S.family ℓ j
/-- Summand `o` is that of a leader in `H`, so the adversary enters it. -/
def Enters (o : Option (Fin f)) : Prop := ∃ j, o = some j ∧ ℓ j ∈ S.H
/-- Summand `o` adds the values of its sets. The value of `H` is the piece `x`, and the others are known. -/
def part {m : ℕ} (known : Finset (Fin N) → ZMod m) (x : ZMod m) (o : Option (Fin f)) : ZMod m :=
  ∑ T ∈ powersetCard f univ with S.summandOf ℓ T = o, update known S.H x T
/-- The summands of a place of a gate. The leaders' set has its own bits, and a leader in `H` may use any bits. -/
def gate (p : Gates N f) (g : ℕ) (k : Fin (6 * 256)) : Option (Fin f) → Fin 1024
  | none => .ofNat _ (number (p.bits g k none (univ.map (p.lead g k))))
  | some j => .ofNat _ (number
    (if p.lead g k j ∈ S.H then p.used g k j else ∑ T ∈ S.family (p.lead g k) j, p.bits g k (some j) T))
/-- The summand that counts as hidden: that of the first leader whose family holds `H`, or else that of the set. -/
def hides : Option (Fin f) := (List.finRange f).find? (S.H ∈ S.family ℓ ·)
def known (p : Gates N f) : Known f := ⟨fun g k => S.hides (p.lead g k), S.gate p⟩
end Sets

/-! ## Real dealers, and the dealing that they give -/

/-- Dealers of lines. Each group of lines has pieces with the indices `ι`. From known values and pieces come the residues of lines,
and with the named bits and the differences the entries. `clear` takes out of the pieces what the residues show, and `fit` puts
given residues in. -/
structure Dealers where
  (ι Known Named : Type) [finite : Fintype ι] (groups : BatchReq N → Pool → ℕ)
  line : BatchReq N → Known → Cells ι → PerLine
  Tie : BatchReq N → Known → Family → Named → (ℕ → Vec 6 Fq) → Prop
  entries : BatchReq N → Known → Cells ι → (Family → Option Named) → (ℕ → Vec 6 Fq) → Entries G
  clear : BatchReq N → Cells ι → Cells ι
  fit : BatchReq N → Known → Cells ι → PerLine → Cells ι
attribute [instance] Dealers.finite
namespace Dealers
variable {G} (X : Dealers G) (S : Sets N G.f)
/-- True ties on the named bits give true lines. -/
def Sound : Prop := ∀ r p κ (ξ : Residues) e D F y, e F = some y → X.Tie r p F y (if F = .round then D else 0) →
  (X.entries r p (X.fit r p κ (ξ.line G)) e D).True r ξ D F
/-- The dealing. Its rest is a draw of cleared pieces, and its entries are those of the dealers on fitted pieces. -/
def dealing (h : X.Sound) : Dealing G where
  Pieces := X.Known × Gates N G.f
  Rest := Cells X.ι
  Named := X.Named
  rest r := (uniform X.ι (X.groups r)).map (X.clear r)
  known p := S.known p.2
  Tie r p := X.Tie r p.1
  entries r p κ ξ := X.entries r p.1 (X.fit r p.1 κ (ξ.line G))
  sound r p := h r p.1
/-- What real dealers draw: uniform pieces for lines, for each `μ` and for gates. It gives the pieces of lines and all residues. At a gate
the adversary names the bits of `H` in all summands but the hidden one, which gives it more (`GatesDealt`). -/
def deal (r : BatchReq N) (p : X.Known × Gates N G.f) : PMF (Cells X.ι × Residues) := law do
  let x ← sample (uniform X.ι (X.groups r))
  let μ ← several r.gates (unif (Vec 6 Fq)) 0
  let b ← several r.gates (unif (Vec 6 (Fin 10 → Bit))) 0
  pure (x, .of G (X.line r p.1 x) (fun g => if g < r.gates then p.2.drawn g + μ g else 0)
    fun g k => if g < r.gates then S.gate (p.2.add S.H fun g k _ => b g k) g k (S.hides (p.2.lead g k)) else 0)
/-- For all known values, the residues and the cleared pieces have the distribution of `draw` and the rest, the two give the pieces
back, and the entries of real dealers, as a function of the named bits and the differences, have the distribution of the model. -/
def Give (h : X.Sound) : Prop := ∀ r p,
  (X.deal S r p).map (fun v => (v.2, X.clear r v.1)) = (do pure (← draw G r, ← (X.dealing S h).rest r)) ∧
  (∀ v ∈ (X.deal S r p).support, X.fit r p.1 (X.clear r v.1) (v.2.line G) = v.1) ∧
  (X.deal S r p).map (fun v => (v.2, X.entries r p.1 v.1)) = do
    let ξ ← draw G r; let κ ← (X.dealing S h).rest r
    pure (ξ, (X.dealing S h).entries r p κ ξ)
end Dealers

/-! ## Dealers on a code -/

/-- The program with the circuits for codes, whose lines have `k` digits above digit 22. -/
@[reducible] def Program.onCodes (k : ℕ) : Program N := { G with k := 8191, nonce := folded, round := rounded k }
/-- A code with `K` rows, its chains of adders, the columns that take public values, and for each group the holder at
each position of the code (in the design, a preparer of the request) and a right inverse. -/
structure Coded (N K : ℕ) (P ι : Type) where
  (code : Code P (ZMod K) ι) (chain : ZMod K → Chain ι) (takes : ZMod K ↪ ι) (party : BatchReq N → Pool → ℕ → P → Fin N)
  (inverse : BatchReq N → (s : Pool) → ℕ → Matrix ι (ZMod K) (ZMod s.m))
namespace Coded
variable {K : ℕ} [NeZero K] {P ι : Type} [Fintype ι] (c : Coded N K P ι) (S : Sets N G.f) (r : BatchReq N)
/-- The chains form the rows, with at most `k ≤ 6` digits above digit 22. The columns that take public values form an invertible
matrix modulo `q` and `p`, and each right inverse lies on the columns of dealers outside `H`. -/
def Valid (H : Finset (Fin N)) (k : ℕ) : Prop := k ≤ 6 ∧
  (∀ i, (c.chain i).row = c.code.E i ∧ (c.chain i).most 23 / 2 ^ 23 < 2 ^ k ∧ ((c.chain i).most 10 + 1024) / 2 ^ 10 ≤ 19) ∧
  ∀ s : Pool, IsUnit ((c.code.mod s.m).submatrix id c.takes).det ∧
    ∀ r g, c.code.mod s.m * c.inverse r s g = 1 ∧ ∀ d, c.party r s g (c.code.dealer d) ∈ H → c.inverse r s g d = 0
/-- Line `l` is row `l mod K` of group `l / K`. The last group may have rows out of use. -/
def groups (s : Pool) : ℕ := (s.count G r + K - 1) / K
/-- The value `ξ` of a column is its known part, plus its piece if its dealer is outside `H`. Other entries of `x` are not read. -/
def value (p x : Cells ι) : Cells ι := fun s g d => p s g d + if c.party r s g (c.code.dealer d) ∈ S.H then 0 else x s g d
/-- The value `Δ` that a column takes of the public values. -/
def shift (D : ℕ → Vec 6 Fq) : Cells ι := fun s g => extend c.takes
  (((c.code.mod s.m).submatrix id c.takes)⁻¹ *ᵥ fun i => s.absorbs D (K * g + i.val) - (c.chain i).off s.n) 0
/-- The right inverse moves the rows in use to `y`. Rows out of use keep the residues that `κ` gives them. -/
def fit (p κ : Cells ι) (y : PerLine) : Cells ι := fun s g => κ s g + c.inverse r s g *ᵥ fun i =>
  if K * g + i.val < s.count G r then y s (K * g + i.val) - (c.code.mod s.m *ᵥ c.value G S r p κ s g) i else 0
/-- Dealers in `H` enter any bits, and the others the bits of `± ξ + Δ`. A line is the number that its chain gives. -/
def dealers (k : ℕ) : Dealers (G.onCodes k) where
  ι := ι
  Known := Cells ι
  Named := Pool → ℕ → ι → Row
  groups := groups (K := K) G
  line r p x s l := if l < s.count G r then (c.code.mod s.m *ᵥ c.value G S r p x s (l / K)) l else 0
  Tie r p F v D := ∀ s : Pool, s.family = F → ∀ g < groups (K := K) G r s, ∀ d, c.party r s g (c.code.dealer d) ∈ S.H →
    (num s.n (v s g d) : ZMod s.m) = s.sign * p s g d + c.shift D s g d
  entries r p x e D :=
    let T (s : Pool) (l : ℕ) := num ((c.chain l).most s.n).size ((c.chain l).bits s.n fun d =>
      if c.party r s (l / K) (c.code.dealer d) ∈ S.H then (e s.family).elim 0 (· s (l / K) d)
      else bit (s.sign * c.value G S r p x s (l / K) d + c.shift D s (l / K) d).val)
    .of _ (T .nonce) (T .round) T
  clear r x := c.fit G S r 0 x 0
  fit := c.fit G S
end Coded

/-! ## Leaders -/

/-- The circuit of the rounding for `f` leaders, and its entry from the `f + 1` numbers. -/
def leadersRound : ℕ → Circuit Mid | 1 => roundedOne | _ => rounded 2
@[inherit_doc leadersRound] def leadersEntry : (f : ℕ) → (Option (Fin f) → ℕ) → (leadersRound f).In
  | 0, V => (∑ o, V o : ℕ) | 1, V => (V (some 0), V none) | _ + 2, V => (∑ o, V o : ℕ)
/-- The program with the circuits for leaders, with one ripple for the nonce from column `c`. -/
@[reducible] def Program.onLeaders (c : ℕ) : Program N :=
  { G with k := 8192 + G.f, nonce := rippled G.f c, round := leadersRound G.f }
/-- Ripples add the columns from `c` up of the operands in turn. They give digits, and the carries out of column 22. -/
def upper (c : ℕ) : (f : ℕ) → (Fin (f + 1) → Row) → Row × (Fin f → Bit)
  | 0, v => (fun i => v 0 (c + i), 0)
  | f + 1, v => let a := upper c f (Fin.tail v); let b (i : ℕ) := v 0 (c + i)
    (add a.1 b 0, Fin.cons (carry a.1 b 0 (23 - c)) a.2)
namespace Sets
variable (S : Sets N G.f) (c : ℕ)
/-- The entries of lines on which leaders in `H` enter the bits `v` and each other summand the bits of its aim. -/
def operands (lead : Pool → ℕ → Fin G.f ↪ Fin N) (v : Pool → ℕ → Option (Fin G.f) → Row) (aim : Cells (Option (Fin G.f))) :
    Entries (G.onLeaders c) :=
  let w (s : Pool) (l : ℕ) (o : Option (Fin G.f)) := if S.Enters (lead s l) o then v s l o else bit (aim s l o).val
  let y (l : ℕ) (d : Fin (G.f + 1)) := w .nonce l (finSuccEquiv _ d)
  .of _ (fun l => (fun d => num 23 (y l d), num (23 - c) (upper c _ (y l)).1, (upper c _ (y l)).2))
    (fun l => leadersEntry _ fun o => num 23 (w .round l o)) fun s l => ∑ o, num s.n (w s l o)
/-- The leaders of each line, and the known values of sets. -/
abbrev Led := (Pool → ℕ → Fin G.f ↪ Fin N) × Cells (Finset (Fin N))
/-- The aim of a summand is its value with the sign of the tie. The summand of the set takes the public value. -/
def aim (p : Led G) (x : Cells Unit) (D : ℕ → Vec 6 Fq) : Cells (Option (Fin G.f)) := fun s l o =>
  s.sign * S.part (p.1 s l) (p.2 s l) (x s l ()) o + if o = none then s.absorbs D l else 0
/-- Leaders, where a difference opens. Each line has one piece, and its residue is the sum of the values of all sets. -/
def leaders : Dealers (G.onLeaders c) where
  ι := Unit
  Known := Led G
  Named := Pool → ℕ → Option (Fin G.f) → Row
  groups r s := s.count G r
  line r p x s l := if l < s.count G r then ∑ T ∈ powersetCard G.f univ, update (p.2 s l) S.H (x s l ()) T else 0
  Tie r p F v D := ∀ s : Pool, s.family = F → ∀ l < s.count G r, ∀ o, S.Enters (p.1 s l) o →
    (num s.n (v s l o) : ZMod s.m) = S.aim G p 0 D s l o
  entries _ p x e D := S.operands G c p.1 (fun s => (e s.family).elim 0 (· s)) (S.aim G p x D)
  clear _ _ := 0
  fit r p _ y s l _ := if l < s.count G r then y s l - ∑ T ∈ (powersetCard G.f univ).erase S.H, p.2 s l T else 0
/-- Leaders with *targets*. On lines of the rounding the adversary names the aims of all summands but the one that holds the
value of `H`, after it has seen the tops. This summand takes what is left of the residue plus the difference. -/
def targets : Dealers (G.onLeaders c) :=
  let X := S.leaders G c
  { X with
    Named := X.Named × (ℕ → Option (Fin G.f) → Fq)
    Tie := fun r p F v D => if F = .round then ∀ l < Pool.round.count G r, ∀ o, S.Enters (p.1 .round l) o →
      (num 23 (v.1 .round l o) : Fq) = v.2 l o else X.Tie r p F v.1 D
    entries := fun r p x e D => S.operands G c p.1 (fun s => (e s.family).elim 0 (·.1 s)) <| update (S.aim G p x D) .round fun l =>
      let t := (e .round).elim 0 (·.2 l); let o := S.summandOf (p.1 .round l) S.H
      update t o (X.line r p x .round l + Pool.round.absorbs D l - ∑ o' ∈ univ.erase o, t o') }
end Sets

/-! ## The claims -/

/-- The two programs are sound within the bounds of `Forms`, if their layouts cover the parts. -/
def Programs : Prop := ∀ (N : ℕ) (G : Program N), (∀ P : Part, P.width * P.height = 8 * (G.lay P).size) →
  (∀ k, 2 ≤ k → k ≤ 6 → (G.onCodes k).Sound) ∧
  ∀ c ≤ 20, (G.f + 1) * 2 ^ c + 8191 * (G.f + 1) + (8192 + G.f) ≤ 2 ^ 20 → (G.onLeaders c).Sound
/-- A code that hides its rows from `f` parties has a right inverse on the columns of dealers outside any `f` holders. -/
def Inverses : Prop := ∀ (m f N : ℕ) [Fact m.Prime] (P κ ι : Type) [Fintype κ] [Fintype ι] (c : Code P κ ι) (party : P ↪ Fin N)
    (H : Finset (Fin N)), c.Hides m f → #H ≤ f →
  ∃ R : Matrix ι κ (ZMod m), c.mod m * R = 1 ∧ ∀ d, party (c.dealer d) ∈ H → R d = 0
/-- **A gate has a hidden summand.** No member of `H` holds it. If `H` gives an independent uniform piece to each summand of `n` gates, the hidden summands are
uniform and independent of all others, which are the known summands under uniform bits for `H`. -/
def GatesDealt : Prop := ∀ (N f n : ℕ) (S : Sets N f) (p : Gates N f), S.Valid →
  let pieces : PMF _ := law (several n (unif (Vec 6 (Option (Fin f) → Fin 10 → Bit))) 0)
  (∀ ℓ, (S.hides ℓ = none → S.H = univ.map ℓ) ∧ ∀ j, S.hides ℓ = some j → ℓ j ∉ S.H) ∧
  pieces.map (fun x => S.gate (p.add S.H x)) = do
    let K := S.known (p.add S.H (← pieces)); let h ← law (several n (unif Gate) 0)
    pure fun g k => if g < n then update (K.summand g k) (K.lacks g k) (h g k) else K.summand g k
/-- **Dealers on a code give the draws of the model.** -/
def CodesDealt : Prop := ∀ (N K k : ℕ) [NeZero K] (P ι : Type) [Fintype ι] (G : Program N) (S : Sets N G.f) (c : Coded N K P ι),
  S.Valid → c.Valid S.H k → ∃ h, (c.dealers G S k).Give S h
/-- **Leaders give the draws of the model,** with and without targets. -/
def LeadersDealt : Prop := ∀ (N c : ℕ) (G : Program N) (S : Sets N G.f), S.Valid → G.f ≤ 3 → c ≤ 23 →
  (∃ h, (S.leaders G c).Give S h) ∧ ∃ h, (S.targets G c).Give S h
/-- **Leaders that open no difference.** One set `ℓ` of leaders serves the nonce and the rounding. A kept line has a *share* for each
summand, and carried parts bring shares `held` that add up to their residues. As in `Lines.NoDifference`, the aim of a summand is
`-16 A` times its shares, plus `(q - 1)/2` for the set. On new lines, all shares but those of one summand read known values and tops
alone, and the shares of a part add up to its wires. If the adversary names these aims as targets, the ties of leaders in `H` read their
aims, and the entries of the rounding are those of the form with no difference, which read no residue of the rounding. -/
def TrueTargets : Prop := ∀ (N c : ℕ) (G : Program N) (S : Sets N G.f) (s : Start (G.onLeaders c)) (p : Sets.Led G)
    (x : Cells Unit) (μ hidden e D) (ℓ : Fin G.f ↪ Fin N) (held : ℕ → Option (Fin G.f) → Vec 5 Fq), S.Valid →
  (∀ l, p.1 .nonce l = ℓ ∧ p.1 .round l = ℓ) → (∀ a, ∑ o, held a o = modq (s.old a)) →
  let X := S.targets G c
  let z : Run (G.onLeaders c) := ⟨s, .of G (X.line s.r p x) μ hidden, X.entries s.r p x e D⟩
  let share (x : Cells Unit) (o : Option (Fin G.f)) (l : ℕ) : Fq := S.part (p.1 .nonce l) (p.2 .nonce l) (x .nonce l ()) o +
    if o = none then ((8192 + G.f : ℕ) : Fq) - 2 ^ 20 * z.top l - 524288 + 1 else 0
  let aim (a : ℕ) (k : Fin (6 * 256)) (o : Option (Fin G.f)) : Fq :=
    (if o = none then 4190208 else 0) - 16 * s.A.app (z.whole (share x o) (held a o) a) k
  (∀ o ≠ S.summandOf ℓ S.H, share x o = share 0 o) ∧ (∀ P i t, ∑ o, z.part (share x o) P i t = z.part z.wire P i t) ∧
  ∀ y, e .round = some y → z.diff = D → ∀ a < s.r.attempts.length, ∀ k : Fin (6 * 256),
    (∀ o ≠ S.summandOf ℓ S.H, y.2 (1536 * a + k) o = aim a k o) → (∀ o, S.Enters ℓ o → y.2 (1536 * a + k) o = aim a k o) ∧
      z.T.round a k = leadersEntry _ fun o => num 23 (if S.Enters ℓ o then y.1 .round (1536 * a + k) o else bit (aim a k o).val)
end ExactSeeds.Batch
