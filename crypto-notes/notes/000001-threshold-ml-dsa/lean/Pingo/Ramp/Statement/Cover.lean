import Pingo.Ramp.Statement.Table

/-! # Pingo: keys on a covering

A row lists sets of `T' - 1` parties such that each set of `f` parties lies in one of them. Each of the 2,816 coefficients has a permutation
of the parties. For each listed set it has one value, uniform on `[-4, 4]`, which the parties outside the image of this set hold. The key is
the sum of all values. For each coefficient some value has no corrupt holder, and these values form an MLWE secret of ML-DSA-65.

**Model.** One dealer draws exactly, with no seeds. The claims hold for all permutations, but the chance that a key passes depends on
them: with one permutation at all coefficients the longest rests have 4/3 and 235/144 of a stock key's variance, where the rows are sized for 0.570 and 0.665. The store of a party lists,
beside its parts, the pieces that it holds, so a corrupt party shows them. The key gives way at once above `f` corrupt parties, and no
claim here bounds that case. How often a key passes is not stated, so the factor `R` has no bound. -/
noncomputable section
namespace Pingo.Ramp
open Classical Finset Function
open Common Common.Threshold Coin JointTest

/-- The listed sets, a permutation for each coefficient, and the rule for `κ`. -/
structure Cover (N : ℕ) where
  (ι : Type) [finite : Fintype ι] (listed : ι → Finset (Fin N)) (turn : Fin (11 * 256) → Equiv.Perm (Fin N)) (shape : Shape)
attribute [instance] Cover.finite
namespace Cover
variable {N : ℕ} (K : Cover N)
/-- The parties that lack the value of the listed set `u` at the coefficient `c`. -/
def lack (u : K.ι) (c : Fin (11 * 256)) : Finset (Fin N) := (K.listed u).map (K.turn c).toEmbedding
/-- All values. -/
abbrev Values := K.ι → Vec 11 ℤ
def draw : PMF K.Values := indep fun _ => each _ fun _ => interval (-4) 8
/-- The store of `i`. At a set with `i` it holds the part, in which each held value is split among its holders in the set. At a set
without `i` it holds the piece of this set. -/
def store (s : K.Values) (i : Fin N) (W : Finset (Fin N)) : Part :=
  let x : Fin 11 → Fin 256 → ℝ := fun p k => let c := finProdFinEquiv (p, k); ∑ u with i ∉ K.lack u c, s u c / #(W \ K.lack u c)
  if i ∈ W then ⟨(parts fun c => ∑ u with i ∉ K.lack u c, (s u c : Fq) * (#(W \ K.lack u c) : Fq)⁻¹).1, x, K.shape x⟩
  else .holding (parts fun c => ∑ u with K.lack u c = W, s u c)
/-- One deal, with no further public values. -/
def deal : PMF ((Unit × (Fin N → Finset (Fin N) → Part)) × Pair) := (fun s => (((), K.store s), parts (∑ u, s u))) <$> K.draw
/-- The distinguisher for MLWE. At each coefficient `c` it draws all values but that of `x c`, it adds their image to the sample, and it
runs `D` on the stores of `C`. -/
def planting (C : Finset (Fin N)) (x : Fin (11 * 256) → K.ι)
    (D : (Fin N → Finset (Fin N) → Part) → World.rom.Distinguisher (Vec 6 Fq)) : World.rom.Distinguisher (Vec 6 Fq) := fun a t => do
  let s ← sample ((fun s u c => if u = x c then 0 else s u c) <$> K.draw)
  D (fun i => if i ∈ C then K.store s i else fun _ => ⟨0, 0, 0⟩) a (t + image a.2 (parts (∑ u, s u)))
/-- The sets have fewer than `T'` parties, and each set of `f` parties lies in one of them. -/
def Covers (T' f : ℕ) : Prop := (∀ u, #(K.listed u) < T') ∧ ∀ C, #C = f → ∃ u, C ⊆ K.listed u
end Cover
/-- The coverings of proofs/pingo-keys.md, as masks with bit `i` for party `i`, counted from 0. -/
def masks (N : ℕ) : List ℕ := if N = 10 then [246, 748, 715, 483, 559, 343, 795, 888, 924, 437] else
  [7004, 2919, 957, 6207, 6092, 5939, 6603, 7589, 1271, 3755, 3449, 4602, 7770, 4974, 4038, 6897, 5741, 6038, 3486]
def listedCover (ρ : Row) (turn : Fin (11 * 256) → Equiv.Perm (Fin ρ.N)) (shape : Shape) : Cover ρ.N :=
  ⟨Fin (masks ρ.N).length, fun u => {i | (masks ρ.N)[u].testBit i}, turn, shape⟩

/-- The shuffle of code/calc/variants/_shared_keys.py: for `a` from `N - 1` down to 1, take the next byte `x` below `256 - (256 mod (a + 1))`, and swap the places `a`
and `x mod (a + 1)`. -/
def shuffle {N : ℕ} : ℕ → Bytes → Equiv.Perm (Fin N) → Equiv.Perm (Fin N)
  | 0, _, π => π
  | a + 1, l, π => let l := l.dropWhile (256 - 256 % (a + 2) ≤ ·.val)
    if h : a + 1 < N then shuffle a l.tail (π * .swap ⟨a + 1, h⟩ ⟨(l.headD 0).val % (a + 2), (Nat.mod_lt _ (by omega)).trans_le h⟩) else π
/-- The permutations from 136 bytes of a hash of the label pingo/places, `T'`, `N` and the place. Those of proofs/pingo-keys.md take SHAKE256 as the hash. -/
def places (H : Bytes → Out) (ρ : Row) (c : Fin (11 * 256)) : Equiv.Perm (Fin ρ.N) := shuffle (ρ.N - 1) (take 136 (H
  ([112, 105, 110, 103, 111, 47, 112, 108, 97, 99, 101, 115] ++ [ρ.active, ρ.N, c.val % 256, c.val / 256].map (Fin.ofNat 256)))) 1

/-- **A key on a covering.** For each set `C` of at most `f` parties, each coefficient has a value that `C` lacks. The design with a dealer
who deals until all parts pass is proper, and its decision problem is the MLWE instance of ML-DSA-65. Only the two rows on a covering
are sized for such keys. -/
def CoverKey : Prop := ∀ (ρ : Row) (h : ρ.T < prime) (tw : Twists) (K : Cover ρ.N) (C : Finset (Fin ρ.N)),
  ρ ∈ rows → #C ≤ ρ.f → K.Covers ρ.active ρ.f → (∃ x : _ → K.ι, ∀ c, C ⊆ K.lack (x c) c) ∧ ∀ pass,
    let Γ := design ρ h tw Unit ((given K.deal pass).map Prod.swap)
    (tw.Fit → (∀ d ∈ K.deal.support, pass d → AllPass ρ d) → (∃ d ∈ K.deal.support, pass d) →
      Γ.Proper C (ownParts Γ C ()) (given K.deal pass)) ∧
    ∀ x : _ → K.ι, (∀ c, C ⊆ K.lack (x c) c) → ∀ D,
      decides (K.deal.map fun d => ((ownParts Γ C ()).seen d.1, d.2)) D = World.rom.mlwe65 (K.planting C x D)
/-- **The two coverings** list distinct sets of `T' - 1` parties and cover all sets of `f`. With Shape at `D = L` as the rule for `κ`, a
deal that passes its test passes the key check. -/
def Listed : Prop := ∀ ρ ∈ rows, ρ.key = .covering → ∀ turn, let K := listedCover ρ turn (program ρ (scale ρ))
  Injective K.listed ∧ (∀ u, #(K.listed u) = ρ.active - 1) ∧ K.Covers ρ.active ρ.f ∧
  ∀ d ∈ K.deal.support, Spreads ρ d → AllPass ρ d

/-- **A key on a covering meets the premises of an honest run**, as in `RampSigns`, with nothing to take off. A design that never signs
meets this claim. -/
def CoverSigns : Prop := ∀ (ρ : Row) (h : ρ.T < prime) (tw : Twists) (K : Cover ρ.N) pass,
  ρ ∈ rows → (∀ u, #(K.listed u) < ρ.active) → tw.Fit → (∀ d ∈ K.deal.support, pass d → AllPass ρ d) →
  (∃ d ∈ K.deal.support, pass d) → let Γ := design ρ h tw Unit ((given K.deal pass).map Prod.swap)
  ∀ J : Honest.Job Γ, J.off = 0 → J.Deals ∧ ∀ C : Finset (Party Γ), #C ≤ ρ.f →
    0 < J.L.blocks.val * J.L.size → J.L.blocks.val * J.L.size ≤ 2 ^ 16 → J.msg.1.length < 256 →
    (Model.static fun _ => ρ.f : Model (scheme Γ)).adv (rom Γ) C J.broken J.network = 0

/-- **Under a key on a covering, forgery against the protocol with its engine reduces to the two problems of ML-DSA-65.** -/
def WholeCover : Prop := ∀ (ρ : Row) (h : ρ.T < prime) (tw : Twists) (K : Cover ρ.N) (C : Finset (Fin ρ.N)) (x : _ → K.ι) pass
  (some : 0 < ρ.active) (R Z t α α' : ℝ) (N : Budget) (L : ℕ),
  ρ ∈ rows → #C ≤ ρ.f → tw.Fit → K.Covers ρ.active ρ.f → (∀ c, C ⊆ K.lack (x c) c) → (∀ d ∈ K.deal.support, pass d → AllPass ρ d) →
  (K.deal.toOuterMeasure {d | pass d}).toReal * R = 1 →
  let Γ := design ρ h tw Unit ((given K.deal pass).map Prod.swap)
  ∀ (κ : Arith Γ) (A : Adversary (whole κ) (Forgery (types Γ))), κ.Fit → N.Covers A →
  2 ≤ α → α ≤ 2 ^ 12 → 2 ≤ α' → α' ≤ 2 ^ 28 → 0 < L → 1 ≤ Z → 0 ≤ t → Scores.Lacks Γ C Z → Scores.Tails Γ C t →
  let B := forger C (ownParts Γ C ()) some (relay C A) N.relayed L
  κ.forgery C A ≤ N.relayed.bound ρ R Z t α α' L (World.rom.mlwe65 (K.planting C x (accepting B)) +
    World.rom.stmsis65 (solving (K.deal.map fun d => (ownParts Γ C ()).seen d.1) B)) + N.engine κ C
/-- **On the two rows on a covering, with the key check in integers.** The setting is that of `StockSized`. -/
def CoverSized : Prop := ∀ [Nonempty Scores.KeptWords] (ρ : Row) (h : ρ.T < prime) turn (C : Finset (Fin ρ.N)) pass
  (some : 0 < ρ.active) (R : ℝ) (N : Budget), let K := listedCover ρ turn (program ρ (scale ρ))
  ρ ∈ rows → ρ.key = .covering → #C ≤ ρ.f → ∀ x : _ → K.ι, (∀ c, C ⊆ K.lack (x c) c) → (∀ d, pass d → Spreads ρ d) →
  (K.deal.toOuterMeasure {d | pass d}).toReal * R = 1 →
  let Γ := design ρ h Scores.printed Unit ((given K.deal pass).map Prod.swap)
  ∀ (κ : Arith Γ) (A : Adversary (whole κ) (Forgery (types Γ))), κ.Fit → N.Covers A →
  let B := forger C (ownParts Γ C ()) some (relay C A) N.relayed (2 ^ 18)
  N.relayed.Figures ρ R (κ.forgery C A - 1 / 2 ^ 122) (World.rom.mlwe65 (K.planting C x (accepting B)) +
    World.rom.stmsis65 (solving (K.deal.map fun d => (ownParts Γ C ()).seen d.1) B))
end Pingo.Ramp
