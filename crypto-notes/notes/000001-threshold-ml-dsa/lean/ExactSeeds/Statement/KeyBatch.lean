import ExactSeeds.Statement.Circuits
/-! # Key generation on values

One run of key generation is a function of hidden residues and of the numbers that dealers enter on lines. Any numbers with true
ties are allowed, so corrupt dealers may enter any bits after they have seen what has opened. The claims say that the key is
uniform in `[-4, 4]`, that its residues modulo `q` and modulo `p` hold the same integers, and that nothing of it shows but `t`. They are the
part on values of section 7 of proofs/yedoma.md, with the digits from cubes of section 7 of proofs/seed-engine.md.

A run has `c` drawn residues for cubes, `g` lines modulo `q`, each for five coefficients, and `5 g` lines modulo `p`.

**Model.** Gates and replies are true. A run whose cubes or kept coefficients do not suffice goes on, opens the seed and gives no
key, so more opens than the design asks for. The fold modulo `p` takes the digits of a sum as given, as in `Lines.KeyDigits`. The key and
the seed are ideal draws. FIPS 204 derives both from one value of 32 bytes, and `K`, `tr`, `t₁` and `t₀` are not modelled.

**Limits.** This file has no game and no simulator. Key generation stays ideal in `Statement.Keys` and in the games of this folder. The games
of `Joined` reach these claims through `Prep`. `Law`, `Spoil` and `Enough` are for rules whose ties are true on all residues. So a false tie, a false
square, a spoil on the way, and a stop after the seed or `t` has opened, which costs the factor in `Statement.Keys`, are outside them. All residues
are drawn uniform by the model. No dealer is written here. `Lines.HiddenLines` and `Lines.Leaders` cover the residues of lines but not the
drawn residues of cubes or the bits of the seed, and `Statement.Dealings` has no pool for these lines. Dealers, lies and stops belong to a
statement of key generation as a program of the engine, which `Prep/Statement/KeyIdeal` and `KeyProgram` give. Nothing here is about shares, messages or checks. -/
noncomputable section
namespace ExactSeeds.KeyBatch
open Classical Finset Common Lines
open scoped BigOperators
variable {c g : ℕ}

/-! ## The run -/

/-- The root that each party computes from an opened cube. -/
def root (u : Fq) : Fq := u ^ 1862315
/-- The digit of a drawn residue `a`. Once the cube is open, it is a linear form in `a` and its kept square. The square of 1898495
is `-3`. -/
def digitOf (a : Fq) : Fq := 1 + (1898495 : Fq)⁻¹ * ((root (a ^ 3))⁻¹ * a - (root (a ^ 3))⁻¹ ^ 2 * a ^ 2)
/-- Coefficient `i` from the digits `τ` at the cubes that are not zero, in order. A digit that is missing counts as 0. -/
def coef {R : Type} [Ring R] (cube : Fin c → Fq) (τ : Fin c → R) (i : ℕ) : R :=
  let l := keptList (cube · ≠ 0) τ id
  3 * l.getD (2 * i) 0 + l.getD (2 * i + 1) 0 - 4
/-- `W + 2^20 - 8191` for the five coefficients of group `j`. -/
def packed (s : ℕ → Fq) (j : ℕ) : Fq := ∑ e : Fin 5, 16 ^ e.val * (s (5 * j + e) + 4) + 2 ^ 20 - 8191

/-- The drawn residues, the hidden residues of lines modulo `q` and modulo `p`, and the drawn bits of the seed. -/
structure Residues (c g : ℕ) where
  (drawn : Fin c → Fq) (wide : Fin g → Fq) (small : Fin (g * 5) → Fp) (bits : Fin 32 → Fin 8 → Bit)
/-- What the dealers' numbers add up to on each line. -/
structure Entries (g : ℕ) where (wide : Fin g → ℕ) (small : Fin (g * 5) → ℕ)
/-- A run under a given function in place of ExpandA. -/
structure Run (c g : ℕ) where (expandA : Rho → Mat) (ξ : Residues c g) (T : Entries g)
/-- What opens before the seed: cubes, differences, and the folds modulo `p` in the two stages of `shown`. -/
structure Early (c g : ℕ) where (cube : Fin c → Fq) (diff : Fin g → Fq) (top : Fin (g * 5) → Option ℕ)
/-- All that opens. -/
structure Opened (c g : ℕ) extends Early c g where (rho : Rho) (t : Option (Vec 6 Fq))
/-- The residues of a key modulo `q` and modulo `p`. -/
abbrev Sharings := (Vec 5 Fq × Vec 6 Fq) × (Vec 5 Fp × Vec 6 Fp)
def sharings (s : Pair) : Sharings := ((modq s.1, modq s.2), fun i => s.1 i, fun i => s.2 i)
/-- Each coefficient has its two digits, and enough coefficients are kept. -/
def Early.Full (o : Early c g) : Prop := 10 * g ≤ #{l | o.cube l ≠ 0} ∧ 2816 ≤ #{i | o.top i ≠ none}
/-- Kept coefficients fill `s₁` and `s₂` in order. -/
def Early.lay {R : Type} [Zero R] (o : Early c g) (v : Fin (g * 5) → R) : Vec 5 R × Vec 6 R :=
  let l := keptList (o.top · ≠ none) v id
  (fun i => l.getD i 0, fun i => l.getD (1280 + i) 0)

namespace Run
variable (x : Run c g)
def cube (l : Fin c) : Fq := x.ξ.drawn l ^ 3
/-- The wire of a coefficient modulo `q`. -/
def wire : ℕ → Fq := coef x.cube fun l => digitOf (x.ξ.drawn l)
def diff (j : Fin g) : Fq := packed x.wire j - x.ξ.wide j
/-- The four digits of the fold modulo `q` that belong to coefficient `i`. -/
def four (i : Fin (g * 5)) : ℕ := num 4 fun e => foldQ (bit (x.T.wide i.divNat)) (4 * i.modNat + e)
/-- The ten digits of the fold modulo `p`, with these four as a further summand. -/
def ten (i : Fin (g * 5)) : ℕ := fold 10 3 (x.T.small i + x.four i) % 2 ^ 10
def early : Early c g := ⟨x.cube, x.diff, fun i => shown 0 (x.ten i)⟩
def rho : Rho := fun i => .ofNat _ (number (x.ξ.bits i))
/-- The output. At a kept line all ten digits are open. -/
def key : Option Sharings := if x.early.Full then
  some (x.early.lay (x.wire ·), x.early.lay fun i => x.ten i - 7 + x.ξ.small i) else none
def opened : Opened c g := ⟨x.early, x.rho, x.key.map fun k => (x.expandA x.rho).app k.1.1 + k.1.2⟩
end Run

/-- The two families of lines. -/
inductive Family | wide | small
  deriving DecidableEq
/-- The ties of a family hold, and its lines are within their bounds for all further summands. Lines modulo `q` absorb `D`. -/
def Entries.True (T : Entries g) (ξ : Residues c g) (D : Fin g → Fq) : Family → Prop
  | .wide => ∀ j, T.wide j / 2 ^ 23 ≤ 126 ∧ (T.wide j : Fq) = ξ.wide j + D j
  | .small => ∀ i, (T.small i + 15) / 2 ^ 10 ≤ 19 ∧ (T.small i : Fp) = -ξ.small i
def Run.True (x : Run c g) : Family → Prop := x.T.True x.ξ x.diff
/-- What has opened once the families in `has` are entered. The folds need both, and the seed and `t` follow them. -/
def Early.upTo (o : Early c g) (has : Family → Prop) : Early c g :=
  { o with top := if ∀ F, has F then o.top else fun _ => none }

/-! ## Distributions -/

/-- Uniform and independent residues. -/
def draw (c g : ℕ) : PMF (Residues c g) := do pure ⟨← unif _, ← unif _, ← unif _, ← unif _⟩
/-- The openings of a simulator: cubes and folds of uniform residues, and uniform differences. -/
def openings (c g : ℕ) : PMF (Early c g) :=
  (fun ξ => ⟨fun l => ξ.drawn l ^ 3, ξ.wide, fun i => shown 0 ((ξ.small i).val + 3)⟩) <$> draw c g
/-- The key `s`, if the openings say that the run gives one. -/
def Early.gives (o : Early c g) (s : Pair) : Option Pair := if o.Full then some s else none
/-- All openings, from those before the seed, the seed, and the key if there is one. -/
def Early.close (o : Early c g) (expandA : Rho → Mat) (rho : Rho) (key : Option Pair) : Opened c g :=
  ⟨o, rho, key.map (image (expandA rho))⟩
/-- The number of kept places before `l`. -/
def rank {n : ℕ} (keep : Fin n → Prop) (l : Fin n) : ℕ := #{k | k < l ∧ keep k}
/-- The digit of cube `l` that the key `s` fixes, if this cube serves a coefficient of the key. -/
def Early.fixed (o : Early c g) (s : Pair) (l : Fin c) : Option ℕ :=
  let k := rank (o.cube · ≠ 0) l
  if h : o.cube l ≠ 0 ∧ ∃ h : k / 2 < g * 5, o.top ⟨k / 2, h⟩ ≠ none then
    (List.ofFn s.1 ++ List.ofFn s.2)[rank (o.top · ≠ none) ⟨k / 2, h.2.1⟩]?.map fun v =>
      if k % 2 = 0 then (v + 4).toNat / 3 else (v + 4).toNat % 3
  else none
/-- The residues, given the openings and the key. A digit that the key does not fix is uniform, and so is the value under 61 that
a dropped line hides. All else follows. The number 949247 is a cube root of 1. -/
def redraw (o : Early c g) (rho : Rho) (key : Option Pair) : PMF (Residues c g) := do
  let spare ← unif (Fin c → Fin 3)
  let low ← unif (Fin (g * 5) → Fin 61)
  let τ (l : Fin c) : ℕ := (key.bind (o.fixed · l)).getD (spare l)
  pure { drawn l := root (o.cube l) * 949247 ^ (τ l + 2)
         wide j := packed (coef o.cube fun l => τ l) j - o.diff j
         small i := coef o.cube (fun l => (τ l : Fp)) i + 4 - (o.top i).elim ((low i).val : Fp) fun h => h - 3
         bits i e := bit (rho i) e }
/-- A rule that picks entries with true ties. It may read all residues. -/
def Picks (expandA : Rho → Mat) (rule : Residues c g → PMF (Entries g)) : Prop :=
  ∀ ξ, ∀ T ∈ (rule ξ).support, ∀ F, Run.True ⟨expandA, ξ, T⟩ F

/-! ## The claims -/

/-- **The two sharings.** With true ties, the residues modulo `q` and modulo `p` are those of one key with coefficients in `[-4, 4]`,
and `t` is `A s₁ + s₂`. -/
def Hands : Prop := ∀ (c g : ℕ) (x : Run c g), (∀ F, x.True F) → ∀ k, x.key = some k →
  ∃ s : Pair, size s.1 ≤ 4 ∧ size s.2 ≤ 4 ∧ k = sharings s ∧ x.opened.t = some (image (x.expandA x.rho) s)
/-- **All names open the same.** What has opened reads the residues alone, if the ties of the families entered so far hold. The
same goes for the key. Before both families are entered, only cubes and differences have opened, and these read no entry. -/
def Opens : Prop := ∀ (c g : ℕ) (expandA : Rho → Mat) (ξ : Residues c g) (T T' : Entries g) (has : Family → Prop),
  let x : Run c g := ⟨expandA, ξ, T⟩; let x' : Run c g := ⟨expandA, ξ, T'⟩
  (∀ F, has F → x.True F ∧ x'.True F) → x.early.upTo has = x'.early.upTo has ∧
    ((∀ F, has F) → x.opened = x'.opened ∧ x.key = x'.key)
/-- **The distribution of a run.** For each rule for the entries, what opens before the seed has the distribution `openings`, which
reads no key. The seed is uniform, the key has the distribution of `Stock.key`, both are independent of these openings, and the
openings say whether there is a key. -/
def Law : Prop := ∀ (c g : ℕ) (expandA : Rho → Mat) (rule : Residues c g → PMF (Entries g)), Picks expandA rule →
  (do let ξ ← draw c g; let T ← rule ξ
      let x : Run c g := ⟨expandA, ξ, T⟩
      pure (x.opened, x.key)) = do
    let o ← openings c g; let rho ← unif Rho; let s ← Stock.key
    pure (o.close expandA rho (o.gives s), (o.gives s).map sharings)
/-- **A spoil.** A simulator that has shown such openings, and then gets the key, draws all residues with their true joint
distribution. The draw of the residues is written out. The entries come from the rule, which is any function of the residues, and
the pieces of dealers that a spoil shows are not modelled. -/
def Spoil : Prop := ∀ (c g : ℕ) (expandA : Rho → Mat) (rule : Residues c g → PMF (Entries g)), Picks expandA rule →
  (do let ξ ← draw c g; let T ← rule ξ
      let x : Run c g := ⟨expandA, ξ, T⟩
      pure (x.opened, x.key, ξ, T)) = do
    let o ← openings c g; let rho ← unif Rho; let s ← Stock.key
    let ξ ← redraw o rho (o.gives s)
    pure (o.close expandA rho (o.gives s), (o.gives s).map sharings, ξ, ← rule ξ)
/-- **Enough are kept.** With 6,308 cubes, 630 lines modulo `q` and 3,150 lines modulo `p`, a run on true ties gives no key with
chance at most `2^-69`. The costs of the design are for the mean count, about 2,995 lines modulo `p`. By a computed sum, a run of that
size gives no key with chance 0.48. -/
def Enough : Prop := ∀ (expandA : Rho → Mat) (rule : Residues 6308 630 → PMF (Entries 630)), Picks expandA rule →
  (do let ξ ← draw 6308 630; let T ← rule ξ; pure (Run.key ⟨expandA, ξ, T⟩)).toOuterMeasure {none} ≤ 1 / 2 ^ 69
end ExactSeeds.KeyBatch
