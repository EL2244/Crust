import ExactSeeds.Prep.Proof.Gates
import ExactSeeds.Prep.Statement.Sized
/-! # Gates for counts, prefixes and offsets -/
noncomputable section
namespace ExactSeeds.Prep.Gates
open Classical Finset Sorter Sizes
open scoped BigOperators

variable {W : World} {S T : Finset (Gate W)} {τ τ' : ℕ}

/-! ## The count of a block -/

theorem fullCarry {a b c : W.Ω → Bit} (ha : Known S τ a) (hb : Known S τ b) (hc : Known S τ c) :
    Makes S (τ + 1) (1, 1) fun ω => carry (a ω) (b ω) (c ω) :=
  ((ha.add hc).mul (hb.add hc)).add_known (hc.mono (Nat.le_succ _))
/-- The four digits of the count, with seven gates. -/
theorem fourDigits {f : W.Ω → Row} (hf : ∀ t < 8, Known S τ (f · t)) :
    Builds S (7, 7) fun T => ∀ i < 4, Known T (τ + i) fun ω => digits (f ω) i := by
  have s₁ := ((hf 0 (by decide)).add (hf 1 (by decide))).add (hf 2 (by decide))
  have s₂ := ((hf 3 (by decide)).add (hf 4 (by decide))).add (hf 5 (by decide))
  have s₃ := ((hf 6 (by decide)).add (hf 7 (by decide))).add s₁
  refine (((((fullCarry (hf 0 (by decide)) (hf 1 (by decide)) (hf 2 (by decide))).and
    (fullCarry (hf 3 (by decide)) (hf 4 (by decide)) (hf 5 (by decide)))).and
    (fullCarry (hf 6 (by decide)) (hf 7 (by decide)) s₁)).and (s₂.mul s₃)).bind fun T s ⟨⟨⟨c₁, c₂⟩, c₃⟩, c₄⟩ =>
      ((fullCarry c₁ c₂ c₃).and (c₄.mul ((c₁.add c₂).add c₃))).bind fun U u ⟨m₁, m₂⟩ =>
        (m₁.mul m₂).imp fun V v d i hi => ?_).mono (by decide)
  interval_cases i
  exacts [(s₂.add s₃).up (s.trans (u.trans v)), (((c₁.add c₂).add c₃).add c₄).up (u.trans v), (m₁.add m₂).up v, d]
theorem forms_eq (d : Row) : forms d 0 = 1 ∧ forms d 1 = d 0 ∧ forms d 2 = d 1 ∧ forms d 3 = d 0 * d 1 ∧ forms d 4 = d 2 ∧
    forms d 5 = d 0 * d 2 ∧ forms d 6 = d 1 * d 2 ∧ forms d 7 = d 0 * d 1 * d 2 ∧ forms d 8 = d 3 := by
  simp [forms, prod_filter, prod_range_succ, Nat.testBit, Nat.shiftRight_eq_div_pow]
/-- The row of the count of eight flags. -/
theorem counted (cap : ℕ) {f : W.Ω → Row} (hf : ∀ t < 8, Known S τ (f · t)) :
    Builds S (11, 11) (Flat · (τ + 3) fun ω => count cap (f ω)) := by
  refine ((fourDigits hf).bind fun T _ d => ?_).mono (c := (7, 7) + ((1, 1) + (1, 1) + ((1, 1) + (1, 1)))) (by decide)
  have d₀ := (d 0 (by decide)).mono (Nat.add_le_add_left (by decide : 0 ≤ 1) τ)
  have d₁ := d 1 (by decide)
  have d₂ := d 2 (by decide)
  refine ((((d₀.mono (Nat.le_succ _)).mul d₂).and ((d₁.mono (Nat.le_succ _)).mul d₂)).and
    ((d₀.mul d₁).seq fun U u e => e.mul (d₂.up u))).imp fun U u ⟨⟨e₅, e₆⟩, e₃, e₇⟩ k => ?_
  refine .cond (fun _ => .sum _ fun r hr => ?_) fun _ => .zero
  have hr := mem_range.1 (mem_filter.1 hr).1
  interval_cases r
  · exact Known.one.congr fun ω => (forms_eq _).1
  · exact ((d₀.up u).mono (by omega)).congr fun ω => (forms_eq _).2.1
  · exact ((d₁.up u).mono (by omega)).congr fun ω => (forms_eq _).2.2.1
  · exact (e₃.mono (by omega)).congr fun ω => (forms_eq _).2.2.2.1
  · exact ((d₂.up u).mono (by omega)).congr fun ω => (forms_eq _).2.2.2.2.1
  · exact e₅.congr fun ω => (forms_eq _).2.2.2.2.2.1
  · exact e₆.congr fun ω => (forms_eq _).2.2.2.2.2.2.1
  · exact e₇.congr fun ω => (forms_eq _).2.2.2.2.2.2.2.1
  · exact ((d 3 (by decide)).up u).congr fun ω => (forms_eq _).2.2.2.2.2.2.2.2

/-! ## Convolutions and prefixes -/

theorem flat_unit : Flat S τ fun _ => Sorter.unit := fun _ => .const _
/-- A convolution with the row of the count 0 takes no gate. -/
theorem conv_unit (cap : ℕ) {a : W.Ω → Row} (ha : Flat S τ a) : Flat S τ fun ω => conv cap Sorter.unit (a ω) := fun _ =>
  .cond (fun _ => .sum _ fun _ _ => .const_mul _ (ha _)) fun _ => .zero
theorem convolved (cap : ℕ) {a b : W.Ω → Row} (ha : Flat S τ a) (hb : Flat S τ b) :
    Builds S (convSize cap) (Flat · (τ + 1) fun ω => conv cap (a ω) (b ω)) :=
  ((Builds.below (cap + 1) fun s _ => dot (range (s + 1)) (f := a) (g := fun ω i => b ω (s - i)) (fun i _ => ha i)
    fun _ _ => hb _).imp fun _ _ h s => Known.cond (fun le => h s (Nat.lt_succ_of_le le)) fun _ => .zero).mono
      (by simp only [card_range, convSize, le_refl])
/-- The joins of the first 0, 1, .., `m` children. -/
theorem prefixed (cap : ℕ → ℕ) {child : W.Ω → ℕ → Row} (m : ℕ) (h : ∀ k < m, Flat S τ (child · k)) :
    Builds S (∑ k ∈ range (m - 1), convSize (cap (k + 1))) fun T =>
      ∀ k ≤ m, Flat T (τ + (k - 1)) fun ω => prefixes cap (child ω) k := by
  induction m with
  | zero => exact .pure fun T _ k hk => Nat.le_zero.1 hk ▸ flat_unit
  | succ m ih =>
    cases m with
    | zero =>
      refine .pure fun T s k hk => ?_
      interval_cases k
      exacts [flat_unit, conv_unit _ ((h 0 one_pos).up s)]
    | succ m =>
      rw [Nat.add_sub_cancel, sum_range_succ]
      refine ((ih fun k hk => h k (by omega)).seq fun T s a => convolved (cap (m + 1)) (a _ le_rfl)
        (((h _ (Nat.lt_succ_self _)).up s).mono (Nat.le_add_right ..))).imp fun T _ ⟨a, b⟩ k hk => ?_
      rcases Nat.of_le_succ hk with hk | rfl
      exacts [a k hk, b]

/-! ## The tree below the root -/

/-- The prefixes of all nodes from node `u` down are known. -/
def Grown (T : Finset (Gate W)) (τ : ℕ) (leaf : W.Ω → ℕ → Row) : List (ℕ × ℕ) → ℕ → Prop
  | [], _ => True
  | (m, c) :: L, u => (∀ k ≤ m, Flat T τ fun ω => prefixes (fun _ => c) (fun k => node (leaf ω) L (m * u + k)) k) ∧
      ∀ k < m, Grown T τ leaf L (m * u + k)
variable {leaf : W.Ω → ℕ → Row}
theorem Grown.lift {L u} (h : Grown S τ leaf L u) (sub : S ⊆ T) (le : τ ≤ τ') : Grown T τ' leaf L u := by
  induction L generalizing u with
  | nil => trivial
  | cons x L ih => exact ⟨fun k hk => ((h.1 k hk).up sub).mono le, fun k hk => ih (h.2 k hk)⟩
/-- Step 2 below the root. -/
theorem grown {n : ℕ} (h : ∀ b < n, Flat S τ (leaf · b)) (L : List (ℕ × ℕ)) (u : ℕ) (hu : blocks L * (u + 1) ≤ n) :
    Builds S (treeSize id L) fun T => let e := τ + (L.map (·.1 - 1)).sum
      (Flat T e fun ω => node (leaf ω) L u) ∧ Grown T e leaf L u := by
  induction L generalizing u with
  | nil => exact .pure fun T s => ⟨(h u (by simpa [blocks] using hu)).up s, trivial⟩
  | cons x L ih =>
    obtain ⟨m, c⟩ := x
    have fits (k) (hk : k < m) : blocks L * (m * u + k + 1) ≤ n :=
      calc _ ≤ blocks L * (m * (u + 1)) := Nat.mul_le_mul_left _ (by rw [mul_add]; omega)
        _ = m * blocks L * (u + 1) := by ring
        _ ≤ n := hu
    refine (((Builds.each m fun k hk => ih _ (fits k hk)).seq fun T _ a =>
      prefixed (fun _ => c) (child := fun ω k => node (leaf ω) L (m * u + k)) m fun k hk => (a k hk).1).imp
        fun T _ ⟨a, b⟩ => ?known).mono ?size
    case known =>
      have all (k) (hk : k ≤ m) := (b k hk).mono (τ' := τ + (((m, c) :: L).map (·.1 - 1)).sum) (by simp; omega)
      exact ⟨all m le_rfl, all, fun k hk => (a k hk).2.lift Subset.rfl (by simp)⟩
    case size =>
      rw [sum_const, card_range, add_comm]
      exact le_rfl
/-- Step 3 below the root: the offsets of all blocks under node `u`, from the offset `o` of this node. -/
theorem descended (cap : ℕ) (L : List (ℕ × ℕ)) (u : ℕ) {o : W.Ω → Row} (hg : Grown S τ leaf L u) (ho : Flat S τ o) :
    Builds S (treeSize (fun _ => cap) L) fun T => ∀ b, 0 < blocks L → b / blocks L = u →
      Flat T (τ + L.length) fun ω => offset (leaf ω) cap b L (o ω) := by
  induction L generalizing S τ u o with
  | nil => exact .pure fun T s _ _ _ => ho.up s
  | cons x L ih =>
    obtain ⟨m, c⟩ := x
    let next (k : ℕ) (ω : W.Ω) : Row :=
      if k = 0 then o ω else conv cap (o ω) (prefixes (fun _ => c) (fun k => node (leaf ω) L (m * u + k)) k)
    refine ((Builds.each (m - 1) fun k hk => convolved cap ho (hg.1 (k + 1) (by omega))).bind fun T s a =>
      Builds.each m fun k hk => ih (m * u + k) (o := next k) ((hg.2 k hk).lift s (Nat.le_succ _)) ?_).imp fun T _ a b pos e => ?_
    · cases k with
      | zero => exact (ho.up s).mono (Nat.le_succ _)
      | succ k => exact a k (by omega)
    · change 0 < m * blocks L at pos
      change b / (m * blocks L) = u at e
      rw [mul_comm, ← Nat.div_div_eq_div_mul] at e
      have := a _ (Nat.mod_lt (b / blocks L) (Nat.pos_of_mul_pos_right pos)) b (Nat.pos_of_mul_pos_left pos)
        (by rw [← e, Nat.div_add_mod])
      simp only [offset, e]
      exact this.mono (by simp; omega)

/-- Steps 1 to 3 of the sorting. -/
theorem offsets (L : Layout) {φ : W.Ω → Row} (hφ : Flat S τ φ) : Builds S (L.size • (11, 11) +
    ∑ k ∈ range (L.starts.length + 1), (treeSize id L.inner + treeSize (fun _ => min (L.slots - 1) (L.late k)) L.inner) +
    ∑ k ∈ range L.starts.length, convSize (L.late (k + 1))) fun T =>
      let o := τ + (sortRounds L - 10)
      (∀ b < L.size, Flat T o fun ω => L.leaf (φ ω) b) ∧ (∀ b ≤ L.size, Flat T o fun ω => L.before (φ ω) b) ∧
        Flat T o fun ω => L.total (φ ω) := by
  let e := τ + 3 + (L.inner.map (·.1 - 1)).sum + L.starts.length
  have time : τ + (sortRounds L - 10) = e + L.inner.length := by simp only [sortRounds, e]; omega
  rw [time]
  let start (k : ℕ) (ω : W.Ω) : Row :=
    if k = 0 then Sorter.unit else conv (min (L.slots - 1) (L.late k)) Sorter.unit (L.root (φ ω) k)
  refine (((Builds.each L.size fun b _ => counted L.block (f := fun ω t => φ ω (8 * b + t)) fun _ _ => hφ _).seq fun T _ a =>
    (Builds.each (L.starts.length + 1) fun k hk => grown (leaf := fun ω => L.leaf (φ ω)) a L.inner k
      ((Nat.mul_le_mul_left _ hk).trans_eq (mul_comm ..))).bind fun U _ g =>
    (prefixed L.late (child := fun ω => node (L.leaf (φ ω)) L.inner) _ fun k hk => (g k hk).1).seq fun V v p =>
    Builds.below (L.starts.length + 1) fun k hk => descended (τ := e) (min (L.slots - 1) (L.late k)) L.inner k (o := start k)
      ((g k hk).2.lift v (Nat.le_add_right ..)) ?first).imp fun T _ ⟨a, p, d⟩ => ?known).mono ?size
  case first =>
    by_cases h : k = 0
    · exact fun i => (flat_unit i).congr fun _ => congrFun (if_pos h) i
    · exact fun i => (((conv_unit _ (p k hk.le)).mono (by omega)) i).congr fun _ => congrFun (if_neg h) i
  case known =>
    have total : Flat T (e + L.inner.length) fun ω => L.total (φ ω) := (p _ le_rfl).mono (by omega)
    refine ⟨fun b hb => (a b hb).mono (by omega), fun b hb i => ?_, total⟩
    by_cases h : b < L.size
    · have pos : 0 < blocks L.inner := Nat.pos_of_mul_pos_left (h.pos : 0 < (L.starts.length + 1) * blocks L.inner)
      exact (d _ (Nat.div_lt_of_lt_mul (h.trans_eq (mul_comm ..))) b pos rfl i).congr fun _ => congrFun (if_pos h) i
    · exact (total i).congr fun _ => congrFun (if_neg h) i
  case size =>
    rw [sum_add_distrib, sum_const, card_range, Nat.add_sub_cancel]
    exact le_of_eq (by abel)
end ExactSeeds.Prep.Gates
