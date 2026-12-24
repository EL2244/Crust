import ExactSeeds.Shares.Witness.EngineRings
import SeedEngine.Proof.CheckRing
/-! # Two ways to weigh the rows of a check

By pairs, rows are numbered by distinct pairs `(a, b)`, and a row takes the weight `α_a α'_b` from two uniform vectors. By groups, rows join
along the powers of a generator `X` of the check field, and each group takes one uniform weight. In both ways the weight of a row of Fetch
is a factor of its slot times a factor of its part and `h`, so the rows of one part join. -/
noncomputable section
namespace ExactSeeds.Shares.Witness
open Classical Finset Function Common
open SeedEngine.Witness

/-- Coins and weights for the rows of one attempt, with the two rules that an engine asks of them. -/
structure Weighing (σ : Slots) where
  Wt : Rg → Type
  [wt : ∀ c, Fintype (Wt c)] [wt' : ∀ c, Nonempty (Wt c)]
  weight : ∀ c, Wt c → Place σ c → K c
  left : Wt .short → Seat σ → K .short
  right : Wt .short → (P : Part) → Fin P.height → K .short
  sound : ∀ c (d : Place σ c → c.V), d ≠ 0 →
    mean (unif (Wt c)) (fun w => ind (∑ x, weight c w x * algebraMap c.V (K c) (d x) = 0)) ≤ 2 / Fintype.card (K c)
  joined : ∀ w s h, weight .short w (.fetch s h) = left w s * right w s.1 h

theorem height_le (P : Part) : P.height ≤ 24 := by cases P <;> decide
theorem lifted_ne {R : Type} {c : Rg} {d : R → c.V} (h : d ≠ 0) : (fun x => algebraMap c.V (K c) (d x)) ≠ 0 := fun e =>
  h (funext fun x => (map_eq_zero_iff _ (algebraMap c.V (K c)).injective).1 (congrFun e x))

/-! ## By pairs -/

/-- The first entries of pairs. -/
@[reducible] def Fst (σ : Slots) : Rg → Type | .two => Fin (6 * 256) ⊕ Seat σ | .short => Seat σ | .long => Fin (6 * 256)
/-- The number of second entries. -/
@[reducible] def snd : Rg → ℕ | .two => 4 | .short => 25 | .long => 3
instance (σ : Slots) : (c : Rg) → Fintype (Fst σ c) | .two | .short | .long => inferInstance
/-- The pair of each row. Shift of slot `j` takes `(j, 0)`, and its rows of Fetch take `(j, h + 1)`. -/
def pair (σ : Slots) : (c : Rg) → Place σ c → Fst σ c × Fin (snd c)
  | .two, .top k i => (.inl k, i)
  | .two, .mark s => (.inr s, 0)
  | .short, .shift s => (s, 0)
  | .short, .fetch s h => (s, (h.castLE (height_le _)).succ)
  | .long, .low k => (k, 0)
  | .long, .band k => (k, 1)
  | .long, .release i => (i.castLE (by decide), 2)
theorem pair_injective (σ : Slots) : ∀ c, Injective (pair σ c)
  | .two => by rintro (_ | _) (_ | _) h <;> simp_all [pair]
  | .long => by rintro (_ | _ | _) (_ | _ | _) h <;> simp_all [pair]
  | .short => by
    rintro (⟨s, h⟩ | s) (⟨s', h'⟩ | s') e <;> obtain ⟨rfl, k⟩ := Prod.mk.inj e
    · rw [Fin.castLE_injective _ (Fin.succ_injective _ k)]
    · exact absurd k (Fin.succ_ne_zero _)
    · exact absurd k.symm (Fin.succ_ne_zero _)
    · rfl
/-- Distinct pairs hide false rows with chance at most `2/k`. -/
theorem pairs_sound {A B R : Type} [Fintype A] [Fintype B] [Fintype R] (c : Rg) [Fintype ((A → K c) × (B → K c))]
    (place : R → A × B) (inj : Injective place) (d : R → c.V) (h : d ≠ 0) :
    mean (unif ((A → K c) × (B → K c))) (fun w => ind (∑ x, w.1 (place x).1 * w.2 (place x).2 * algebraMap c.V (K c) (d x) = 0)) ≤
      2 / Fintype.card (K c) := by
  rw [← residues_K]
  convert (SeedEngine.Proof.weights (K c) A B R _ (lifted_ne h)).1 ⟨place, inj⟩ <;> rfl
/-- **Weights by pairs.** -/
def byPairs (σ : Slots) : Weighing σ where
  Wt c := (Fst σ c → K c) × (Fin (snd c) → K c)
  weight c w x := w.1 (pair σ c x).1 * w.2 (pair σ c x).2
  left w s := w.1 s
  right w _ h := w.2 (h.castLE (height_le _)).succ
  sound c := pairs_sound c _ (pair_injective σ c)
  joined _ _ _ := rfl

/-! ## By groups -/

/-- The powers of a generator of a check field, a basis over the values. -/
def basis (c : Rg) : PowerBasis c.V (K c) := Field.powerBasisOfFiniteOfSeparable _ _
theorem basis_dim (c : Rg) : (basis c).dim = degree c := (basis c).finrank.symm.trans (GaloisField.finrank _ (NeZero.ne _))
/-- Rows of one group stand at distinct powers below the degree. Then one uniform weight for each group hides false rows with chance at
most `1/k`. -/
theorem groups_sound {A R : Type} [Fintype A] [Fintype R] (c : Rg) [Fintype (A → K c)] (place : R → A × ℕ) (inj : Injective place)
    (lt : ∀ x, (place x).2 < degree c) (d : R → c.V) (h : d ≠ 0) :
    mean (unif (A → K c)) (fun w => ind (∑ x, w (place x).1 * (basis c).gen ^ (place x).2 * algebraMap c.V (K c) (d x) = 0)) ≤
      1 / Fintype.card (K c) := by
  let row (a : A) : K c := ∑ x with (place x).1 = a, d x • (basis c).gen ^ (place x).2
  have sum (w : A → K c) : ∑ x, w (place x).1 * (basis c).gen ^ (place x).2 * algebraMap c.V (K c) (d x) = ∑ a, w a * row a := by
    rw [← sum_fiberwise univ fun x => (place x).1]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [(mem_filter.1 hx).2, Algebra.smul_def]; ring
  have ne : row ≠ 0 := fun e => h (funext fun x => by
    let lane (y : {y // (place y).1 = (place x).1}) : Fin (basis c).dim := ⟨(place y.1).2, (lt _).trans_eq (basis_dim c).symm⟩
    have free := (basis c).basis.linearIndependent.comp lane fun y y' k =>
      Subtype.ext (inj (Prod.ext (y.2.trans y'.2.symm) (congrArg Fin.val k)))
    refine Fintype.linearIndependent_iff.1 free (fun y => d y.1) ?_ ⟨x, rfl⟩
    refine Eq.trans ?_ (congrFun e (place x).1)
    simp only [comp, PowerBasis.coe_basis, lane, row]
    exact (sum_subtype _ (by simp) fun y => d y • (basis c).gen ^ (place y).2).symm)
  simp only [sum, ← residues_K]
  convert (SeedEngine.Proof.weights (K c) Unit Unit A row ne).2

/-- The groups. -/
@[reducible] def Group : Rg → Type
  | .two => (Fin 6 × Fin 4) ⊕ Part | .short => ((P : Part) × Fin P.height) ⊕ Part | .long => Fin 140 × Fin 3
instance : (c : Rg) → Fintype (Group c) | .two | .short | .long => inferInstance
/-- The group of each row and its power of `X`. The rows of Fetch of one part and one `h` form a group, in which slot `j` takes `X^j`. The rows
of Shift and of Mark form a group for each part. Bits of Top join by 256, and residues modulo `q` by 11. -/
def lane (σ : Slots) : (c : Rg) → Place σ c → Group c × ℕ
  | .two, .top k i => (.inl (⟨k / 256, by omega⟩, i), k % 256)
  | .two, .mark s => (.inr s.1, s.2)
  | .short, .fetch s h => (.inl ⟨s.1, h⟩, s.2)
  | .short, .shift s => (.inr s.1, s.2)
  | .long, .low k => ((⟨k / 11, by omega⟩, 0), k % 11)
  | .long, .band k => ((⟨k / 11, by omega⟩, 1), k % 11)
  | .long, .release i => ((⟨i / 11, by omega⟩, 2), i % 11)
theorem lane_injective (σ : Slots) : ∀ c, Injective (lane σ c)
  | .two => by
    rintro (_ | ⟨P, j⟩) (_ | ⟨P', j'⟩) h <;> simp only [lane, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, Fin.ext_iff,
      reduceCtorEq, false_and, BitPlace.top.injEq] at h ⊢
    · omega
    · obtain ⟨rfl, h⟩ := h; rw [Fin.ext h]
  | .long => by
    rintro (_ | _ | _) (_ | _ | _) h <;> simp [lane, Fin.ext_iff] at h ⊢ <;> omega
  | .short => by
    rintro (⟨⟨P, j⟩, h⟩ | ⟨P, j⟩) (⟨⟨P', j'⟩, h'⟩ | ⟨P', j'⟩) e <;> obtain ⟨l, k⟩ := Prod.mk.inj e <;> cases l <;>
      obtain rfl : j = j' := Fin.ext k <;> rfl
theorem lane_lt {σ : Slots} (h : ∀ P, σ.count P ≤ 26) : ∀ c x, (lane σ c x).2 < degree c
  | .two, .top .. | .long, .low _ | .long, .band _ | .long, .release _ => Nat.mod_lt _ (by decide)
  | .two, .mark s => s.2.2.trans_le ((h _).trans (by decide))
  | .short, .fetch s _ | .short, .shift s => s.2.2.trans_le (h _)
/-- **Weights by groups,** for parts of at most 26 slots. -/
def byGroups (σ : Slots) (h : ∀ P, σ.count P ≤ 26) : Weighing σ where
  Wt c := Group c → K c
  weight c w x := w (lane σ c x).1 * (basis c).gen ^ (lane σ c x).2
  left _ s := (basis .short).gen ^ s.2.val
  right w P i := w (.inl ⟨P, i⟩)
  sound c d ne := (groups_sound c _ (lane_injective σ c) (lane_lt h c) d ne).trans (by gcongr; exact one_le_two)
  joined _ _ _ := mul_comm _ _
theorem design_count : ∀ P, design.count P ≤ 26 := by rintro (_ | _ | _) <;> decide
end ExactSeeds.Shares.Witness
