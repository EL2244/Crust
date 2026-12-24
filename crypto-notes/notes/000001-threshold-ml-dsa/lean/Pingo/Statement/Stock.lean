import Pingo.Statement.Claim

/-! # Pingo: the design's choices, and a key of stock pieces

`design` fixes what the claims on forgery leave free: the points `1, …, T`, exact draws and the rules of steering of the
specification. `Pieces` is a dealer whose key is a sum of stock keys, each held by a group of parties. If each group meets each
active set and one group has no corrupt member, the decision problem of `Unforgeable` is the MLWE instance of ML-DSA-65
(`StockKey`). The row for 5 of 5 with three active signers takes the complements of all sets of `f` parties as groups (`allSets`).

**Limits.** Only the row 5 of 5 with stock pieces is sized for this dealer, and `Rate.StockRate` bounds how often a deal passes there under the program Shape. Keys on a
ramp are in `Statement/Ramp`. Keys on a covering are in `Ramp/Statement/Cover`. The small families need listed active sets, which the game does not model. The rule for `κ` is any function of the rest. -/
noncomputable section
namespace Pingo
open Classical Finset Function Real
open Common Common.Threshold Coin

/-- The points `1, …, T` modulo the prime. It asks that `T` lie below the prime, as on each row. -/
def counting (T : ℕ) (h : T < prime) : Places T F where
  x j := (j.val + 1 : ℕ)
  inj j l e := Fin.ext (by
    have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 e
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega)
  ne j e := absurd (Nat.le_of_dvd j.val.succ_pos ((ZMod.natCast_eq_zero_iff _ _).1 e)) (by omega)
/-- The design on the row `ρ`, for strings `tw` and a dealer. -/
def design (ρ : Row) (h : ρ.T < prime) (tw : Twists) (X : Type) (deal : PMF (Pair × X × (Fin ρ.N → Finset (Fin ρ.N) → Part))) :
    Family := ⟨ρ, counting ρ.T h, tw, exact ρ tw, X, deal, .spec ρ.active ρ.dev2⟩

/-- A dealer of stock pieces: the groups that hold them, and the rule that gives `κ` for a rest. -/
structure Pieces (N : ℕ) where
  (ι : Type) [finite : Fintype ι] (holders : ι → Finset (Fin N)) (shape : (Fin 11 → Fin 256 → ℝ) → Fin 128 → ℤ)
attribute [instance] Pieces.finite
namespace Pieces
variable {N : ℕ} (K : Pieces N)
/-- Coefficient `k` of polynomial `p` of a pair. -/
def coeff (s : Pair) (p : Fin 11) (k : Fin 256) : ℤ :=
  if h : p.val < 5 then s.1 ⟨256 * p + k, by omega⟩ else s.2 ⟨256 * (p - 5) + k, by omega⟩
/-- The part of `i` in `A`: each piece that it holds, over the number of its holders in `A`. -/
def part (s : K.ι → Pair) (i : Fin N) (A : Finset (Fin N)) : Part :=
  let x : Fin 11 → Fin 256 → ℝ := fun p k => ∑ u with i ∈ K.holders u, coeff (s u) p k / #(A ∩ K.holders u)
  ⟨fun c => ∑ u with i ∈ K.holders u, ((s u).1 c : Fq) * (#(A ∩ K.holders u) : Fq)⁻¹, x, K.shape x⟩
/-- One deal, with no further public values. -/
def deal : PMF ((Unit × (Fin N → Finset (Fin N) → Part)) × Pair) :=
  (fun s => (((), K.part s), ∑ u, s u)) <$> indep fun _ : K.ι => Stock.key
end Pieces
/-- The complements of all sets of `f` parties. -/
def allSets (N f : ℕ) (shape : (Fin 11 → Fin 256 → ℝ) → Fin 128 → ℤ) : Pieces N := ⟨Sets N f, fun U => U.1ᶜ, shape⟩

variable {Γ : Family}
/-- What the proof hands out if the parts of each team sum to the key: the parts of the corrupt parties. -/
def ownParts (Γ : Family) (C : Finset (Party Γ)) (x : Γ.X) : Handed Γ where
  Open := Party Γ → Finset (Party Γ) → Part
  seen d i := if i ∈ C then d.2 i else fun _ => ⟨0, 0, 0⟩
  more _ := x
  part o := o
  rests o A := -∑ i ∈ A.1 ∩ C, (o i A.1).pair
  shares o A := -∑ i ∈ A.1 ∩ C, (o i A.1).share
/-- Each part of each team passes the key check. -/
def AllPass (ρ : Row) {X : Type} (d : (X × (Fin ρ.N → Finset (Fin ρ.N) → Part)) × Pair) : Prop :=
  ∀ A : Finset (Fin ρ.N), #A = ρ.active → ∀ i ∈ A, (d.1.2 i A).Passes ρ
/-- The distinguisher for MLWE: it draws all pieces but `x`, adds their image to the sample, and runs `D` on the parts of `C`. -/
def planting {N : ℕ} (K : Pieces N) (C : Finset (Fin N)) (x : K.ι)
    (D : (Fin N → Finset (Fin N) → Part) → World.rom.Distinguisher (Vec 6 Fq)) : World.rom.Distinguisher (Vec 6 Fq) := fun a t => do
  let s ← sample ((update · x 0) <$> indep fun _ : K.ι => Stock.key)
  D (fun i => if i ∈ C then K.part s i else fun _ => ⟨0, 0, 0⟩) a (t + image a.2 (∑ u, s u))

/-- **A key of stock pieces.** Let each group meet each active set, and let the group `x` have no corrupt member. Then the design
with a dealer who deals until all parts pass is proper, and its decision problem is the MLWE instance of ML-DSA-65. The groups of
`allSets` meet these premises for each set of at most `f` corrupt parties. -/
def StockKey : Prop := (∀ (ρ : Row) (h : ρ.T < prime) (tw : Twists) (K : Pieces ρ.N) (C : Finset (Fin ρ.N)) (x : K.ι),
    ρ ∈ rows → #C ≤ ρ.f → tw.Fit → (∀ u A, #A = ρ.active → (A ∩ K.holders u).Nonempty) → Disjoint (K.holders x) C →
    (∃ d ∈ K.deal.support, AllPass ρ d) →
    let Γ := design ρ h tw Unit ((given K.deal (AllPass ρ)).map Prod.swap)
    Γ.Proper C (ownParts Γ C ()) (given K.deal (AllPass ρ)) ∧
    ∀ D, JointTest.decides (K.deal.map fun d => ((ownParts Γ C ()).seen d.1, d.2)) D = World.rom.mlwe65 (planting K C x D)) ∧
  ∀ (N f T' : ℕ) shape (C : Finset (Fin N)), f < T' → f ≤ N → #C ≤ f →
    (∀ u A, #A = T' → (A ∩ (allSets N f shape).holders u).Nonempty) ∧ ∃ x, Disjoint ((allSets N f shape).holders x) C

/-- **Forgery under a key of stock pieces reduces to the two problems of ML-DSA-65.** -/
def UnforgeableStock : Prop := ∀ (ρ : Row) (h : ρ.T < prime) (tw : Twists) (K : Pieces ρ.N) (C : Finset (Fin ρ.N)) (x : K.ι)
  (some : 0 < ρ.active) (R Z t α α' : ℝ) (N : Budget) (L : ℕ),
  ρ ∈ rows → #C ≤ ρ.f → tw.Fit → (∀ u A, #A = ρ.active → (A ∩ K.holders u).Nonempty) → Disjoint (K.holders x) C →
  (K.deal.toOuterMeasure {d | AllPass ρ d}).toReal * R = 1 →
  let Γ := design ρ h tw Unit ((given K.deal (AllPass ρ)).map Prod.swap)
  ∀ A : Adversary (scheme Γ) (Forgery (types Γ)), N.Holds A →
  2 ≤ α → α ≤ 2 ^ 12 → 2 ≤ α' → α' ≤ 2 ^ 28 → 0 < L → 1 ≤ Z → 0 ≤ t → Scores.Lacks Γ C Z → Scores.Tails Γ C t →
  let B := forger C (ownParts Γ C ()) some A N L
  forgery Γ C A ≤ N.bound ρ R Z t α α' L (World.rom.mlwe65 (planting K C x (JointTest.accepting B)) +
    World.rom.stmsis65 (JointTest.solving (K.deal.map fun d => (ownParts Γ C ()).seen d.1) B))
end Pingo
