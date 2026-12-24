import LowerBounds.Copies.Statement.Secret
import LowerBounds.Copies.Proof.SecretArcs
/-! # Disjoint sets that seldom both finish: proofs

The bound for the arcs of one cyclic order, its mean over all orders, and its form for the next block of a uniform order. -/
noncomputable section
namespace LowerBounds.Copies.Secret
open Finset Equiv

variable {Ω : Type} [Fintype Ω] {μ : Ω → ℝ} {ε : ℝ} {n r : ℕ}

/-- The arcs of one cyclic order. -/
theorem cycle_bound [NeZero n] (hr : 0 < r) (h : 2 * r ≤ n) (hμ : IsDist μ) (a : Ω → ZMod n → ℝ)
    (ha : ∀ ω i, 0 ≤ a ω i ∧ a ω i ≤ 1)
    (hε : ∀ i j, Disjoint (arc r i) (arc r j) → ∑ ω, μ ω * (a ω i * a ω j) ≤ ε) :
    ∑ i, ∑ ω, μ ω * a ω i ≤ r + n * (n - 2 * r + 1) * ε / 2 := by
  have h0 : 0 ≤ ε := (sum_nonneg fun ω _ => mul_nonneg (hμ.1 ω) (mul_nonneg (ha ω _).1 (ha ω _).1)).trans
    (hε 0 _ (disjoint_arc h 0))
  have each : ∀ ω, ∑ i, a ω i ≤
      r + (∑ z : ZMod n × ZMod n with Disjoint (arc r z.1) (arc r z.2), a ω z.1 * a ω z.2) / 2 := fun ω =>
    sum_le_of_indep (fun i j : ZMod n => Disjoint (arc r i) (arc r j)) (fun _ _ h => h.symm)
      (fun i hd => by
        have := card_arc (r := r) (by omega) i
        rw [disjoint_self_iff_empty] at hd
        rw [hd, card_empty] at this; omega)
      (katona h) (a ω) (ha ω)
  have pairs : ∑ z : ZMod n × ZMod n with Disjoint (arc r z.1) (arc r z.2), ∑ ω, μ ω * (a ω z.1 * a ω z.2) ≤
      n * (n - 2 * r + 1) * ε := by
    rw [sum_filter, Fintype.sum_prod_type]
    calc _ ≤ ∑ _i : ZMod n, (n - 2 * r + 1 : ℝ) * ε := sum_le_sum fun i _ => by
            rw [← sum_filter]
            refine (sum_le_card_nsmul _ _ ε fun j hj => hε i j (mem_filter.1 hj).2).trans ?_
            rw [nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ h0
            have : (#{j | Disjoint (arc r i) (arc r j)} + 2 * r : ℝ) ≤ n + 1 := by
              exact_mod_cast card_disjoint_arc hr h i
            linarith
      _ = _ := by rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]; ring
  rw [sum_comm]
  calc ∑ ω, ∑ i, μ ω * a ω i
      ≤ ∑ ω, μ ω * (r + (∑ z : ZMod n × ZMod n with Disjoint (arc r z.1) (arc r z.2), a ω z.1 * a ω z.2) / 2) :=
        sum_le_sum fun ω _ => by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (each ω) (hμ.1 ω)
    _ = r + (∑ z : ZMod n × ZMod n with Disjoint (arc r z.1) (arc r z.2), ∑ ω, μ ω * (a ω z.1 * a ω z.2)) / 2 := by
        simp only [mul_add, sum_add_distrib, ← sum_mul, hμ.2, one_mul]
        rw [sum_comm, sum_div]
        congr 1
        exact sum_congr rfl fun ω _ => by rw [← mul_sum]; ring
    _ ≤ _ := by linarith

variable {α : Type} [Fintype α] [DecidableEq α]

/-- The image of a set under a uniform permutation has a distribution that depends only on the size of the set. -/
theorem sum_perm_congr {A B : Finset α} (h : #A = #B) (F : Finset α → ℝ) :
    ∑ τ : Perm α, F (A.map τ.toEmbedding) = ∑ τ : Perm α, F (B.map τ.toEmbedding) := by
  obtain ⟨ρ, rfl⟩ := Perm.exists_map_finset_eq A B h
  rw [← Equiv.sum_comp (Equiv.mulRight ρ)]
  exact sum_congr rfl fun τ _ => by rw [map_map]; rfl

/-- The mean over all cyclic orders. -/
theorem perm_bound (hn : Fintype.card α = n) (hr : 0 < r) (h : 2 * r ≤ n) (hμ : IsDist μ) (p : Ω → Finset α → ℝ)
    (hp : ∀ ω X, 0 ≤ p ω X ∧ p ω X ≤ 1)
    (hε : ∀ X X', #X = r → #X' = r → Disjoint X X' → ∑ ω, μ ω * (p ω X * p ω X') ≤ ε) {B : Finset α} (hB : #B = r) :
    ∑ τ : Perm α, ∑ ω, μ ω * p ω (B.map τ.toEmbedding) ≤ n.factorial * (r / n + (n - 2 * r + 1) * ε / 2) := by
  have : NeZero n := ⟨by omega⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let e : ZMod n ≃ α := Fintype.equivOfCardEq (by rw [ZMod.card, hn])
  let A : ZMod n → Finset α := fun i => (arc r i).map e.toEmbedding
  have hA : ∀ i, #(A i) = r := fun i => by rw [card_map, card_arc (by omega)]
  have one : ∀ τ : Perm α, ∑ i, ∑ ω, μ ω * p ω ((A i).map τ.toEmbedding) ≤ r + n * (n - 2 * r + 1) * ε / 2 := fun τ =>
    cycle_bound hr h hμ (fun ω i => p ω ((A i).map τ.toEmbedding)) (fun _ _ => hp _ _) fun i j hd =>
      hε _ _ (by rw [card_map, hA]) (by rw [card_map, hA]) (by rwa [disjoint_map, disjoint_map])
  have all := sum_le_sum fun τ (_ : τ ∈ univ) => one τ
  rw [sum_comm, sum_congr rfl fun i _ =>
    sum_perm_congr ((hA i).trans hB.symm) fun X => ∑ ω, μ ω * p ω X] at all
  rw [sum_const, sum_const, card_univ, card_univ, ZMod.card, Fintype.card_perm, hn, nsmul_eq_mul, nsmul_eq_mul] at all
  refine le_of_mul_le_mul_left (all.trans_eq ?_) hn0
  field_simp

theorem disjointSets : DisjointSets := by
  intro N r Ω _ μ p ε hr h hμ hp hε
  obtain ⟨B, -, hB⟩ := exists_subset_card_eq (s := (univ : Finset (Fin N))) (n := r) (by simp; omega)
  have hb := perm_bound (Fintype.card_fin N) hr h hμ p hp hε hB
  set F : Finset (Fin N) → ℝ := fun X => ∑ ω, μ ω * p ω X with hF
  have turn : ∀ τ : Perm (Fin N), ∑ X ∈ powersetCard r univ, F (X.map τ.toEmbedding) = ∑ X ∈ powersetCard r univ, F X :=
    fun τ => sum_equiv τ.finsetCongr (by simp) (by simp)
  have count : (N.factorial : ℝ) * ∑ X ∈ powersetCard r univ, F X =
      N.choose r * ∑ τ : Perm (Fin N), F (B.map τ.toEmbedding) := by
    calc _ = ∑ τ : Perm (Fin N), ∑ X ∈ powersetCard r univ, F (X.map τ.toEmbedding) := by
            simp [turn, Fintype.card_perm]
      _ = ∑ _X ∈ powersetCard r (univ : Finset (Fin N)), ∑ τ : Perm (Fin N), F (B.map τ.toEmbedding) := by
            rw [sum_comm]
            exact sum_congr rfl fun X hX => sum_perm_congr ((mem_powersetCard.1 hX).2.trans hB.symm) F
      _ = _ := by simp
  have c0 : (0 : ℝ) < N.choose r := by exact_mod_cast Nat.choose_pos (by omega)
  have f0 : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  rw [div_le_iff₀ c0]
  refine le_of_mul_le_mul_left ?_ f0
  rw [count]
  nlinarith [mul_le_mul_of_nonneg_left hb c0.le]

/-- The parties at places `a` to `a + b - 1` of the order `σ`. -/
def block {N : ℕ} (a b : ℕ) (σ : Perm (Fin N)) : Finset (Fin N) := {x | a ≤ σ x ∧ σ x < a + b}

theorem mem_block {N a b : ℕ} {σ : Perm (Fin N)} {x : Fin N} : x ∈ block a b σ ↔ a ≤ σ x ∧ σ x < a + b := by
  simp [block]

theorem card_places {N : ℕ} (σ : Perm (Fin N)) (φ : ℕ → Prop) [DecidablePred φ] :
    #{x | φ (σ x)} = #{y ∈ range N | φ y} := by
  refine card_bij (fun x _ => (σ x : ℕ)) (fun x hx => by simpa using hx) (fun x _ y _ e => σ.injective (Fin.ext e))
    fun y hy => ?_
  rw [mem_filter, mem_range] at hy
  exact ⟨σ.symm ⟨y, hy.1⟩, by simpa using hy.2, by simp⟩

theorem card_from {N : ℕ} (σ : Perm (Fin N)) (a : ℕ) : #{x | a ≤ (σ x : ℕ)} = N - a := by
  rw [card_places σ (a ≤ ·), ← Nat.card_Ico]
  congr 1; ext y; simp [and_comm]

theorem card_block {N a b : ℕ} (h : a + b ≤ N) (σ : Perm (Fin N)) : #(block a b σ) = b := by
  rw [block, card_places σ fun y => a ≤ y ∧ y < a + b]
  have : {y ∈ range N | a ≤ y ∧ y < a + b} = Ico a (a + b) := by ext y; simp; omega
  rw [this, Nat.card_Ico]; omega

/-- Two orders that agree on the places below `a`. -/
def Agree {N : ℕ} (a : ℕ) (σ σ' : Perm (Fin N)) : Prop := ∀ x, (σ x : ℕ) = σ' x ∨ a ≤ σ x ∧ a ≤ σ' x

/-- **The next block of a uniform order.** Given the places below `a`, the next `b` parties are a uniform set of `b` among the
other `N - a`. -/
theorem block_bound {N a b : ℕ} (hb : 0 < b) (h : a + 2 * b ≤ N) (hμ : IsDist μ)
    (G : Perm (Fin N) → Ω → Finset (Fin N) → ℝ) (hG : ∀ σ ω X, 0 ≤ G σ ω X ∧ G σ ω X ≤ 1)
    (same : ∀ σ σ', Agree a σ σ' → G σ = G σ')
    (hε : ∀ σ X X', (∀ x ∈ X, a ≤ σ x) → (∀ x ∈ X', a ≤ σ x) → #X = b → #X' = b → Disjoint X X' →
      ∑ ω, μ ω * (G σ ω X * G σ ω X') ≤ ε) :
    (∑ σ, ∑ ω, μ ω * G σ ω (block a b σ)) / N.factorial ≤ b / (N - a) + (N - a - 2 * b + 1) * ε / 2 := by
  let β := {y : Fin N // a ≤ y}
  have hβ : Fintype.card β = N - a := by rw [Fintype.card_subtype]; exact card_from 1 a
  let B : Finset β := {y | (y.1 : ℕ) < a + b}
  let up : Perm (Fin N) → Finset β → Finset (Fin N) := fun σ Y =>
    (Y.map (Function.Embedding.subtype _)).map σ.symm.toEmbedding
  have mem_up : ∀ σ Y x, x ∈ up σ Y ↔ ∃ hx : a ≤ σ x, (⟨σ x, hx⟩ : β) ∈ Y := fun σ Y x => by
    rw [mem_map_equiv, symm_symm, mem_map]
    exact ⟨fun ⟨y, hy, e⟩ => by obtain ⟨y, h⟩ := y; obtain rfl : y = σ x := e; exact ⟨h, hy⟩,
      fun ⟨hx, hy⟩ => ⟨_, hy, rfl⟩⟩
  have inside : ∀ (τ : Perm β) (y : Fin N) (hy : a ≤ y), Perm.ofSubtype τ y = τ ⟨y, hy⟩ := fun τ y hy =>
    Perm.ofSubtype_apply_of_mem τ hy
  have outside : ∀ (τ : Perm β) (y : Fin N), ¬ a ≤ y → Perm.ofSubtype τ y = y := fun τ y hy =>
    Perm.ofSubtype_apply_of_not_mem τ hy
  have hB : #B = b := by
    have : up 1 B = block a b 1 := by ext x; simp [mem_up, B, mem_block]
    rw [← card_block (by omega : a + b ≤ N) 1, ← this, card_map, card_map]
  have turn : ∀ (τ : Perm β) σ, Agree a σ ((Perm.ofSubtype τ⁻¹) * σ) ∧
      block a b ((Perm.ofSubtype τ⁻¹) * σ) = up σ (B.map τ.toEmbedding) := fun τ σ => by
    constructor
    · intro x
      by_cases hx : a ≤ σ x
      · exact .inr ⟨hx, by rw [Perm.mul_apply, inside _ _ hx]; exact (τ⁻¹ ⟨σ x, hx⟩).2⟩
      · exact .inl (by rw [Perm.mul_apply, outside _ _ hx])
    · ext x
      rw [mem_up, mem_block, Perm.mul_apply]
      by_cases hx : a ≤ σ x
      · rw [inside _ _ hx]
        have := (τ⁻¹ ⟨σ x, hx⟩).2
        simpa [hx, B, mem_map_equiv] using fun _ => this
      · rw [outside _ _ hx]; simp [hx]
  have one : ∀ σ, ∑ τ : Perm β, ∑ ω, μ ω * G σ ω (up σ (B.map τ.toEmbedding)) ≤
      (N - a).factorial * (b / (N - a : ℕ) + ((N - a : ℕ) - 2 * b + 1) * ε / 2) := fun σ =>
    perm_bound hβ hb (by omega) hμ (fun ω Y => G σ ω (up σ Y)) (fun _ _ => hG _ _ _) (fun Y Y' h1 h2 hd =>
      hε σ _ _ (fun x hx => ((mem_up σ Y x).1 hx).1) (fun x hx => ((mem_up σ Y' x).1 hx).1)
        (by rw [card_map, card_map, h1]) (by rw [card_map, card_map, h2])
        (by rwa [disjoint_map, disjoint_map])) hB
  have all := sum_le_sum fun σ (_ : σ ∈ univ) => one σ
  have shift : ∀ τ : Perm β, ∑ σ, ∑ ω, μ ω * G σ ω (up σ (B.map τ.toEmbedding)) =
      ∑ σ, ∑ ω, μ ω * G σ ω (block a b σ) := fun τ => by
    rw [← Equiv.sum_comp (Equiv.mulLeft (Perm.ofSubtype τ⁻¹)) fun σ => ∑ ω, μ ω * G σ ω (block a b σ)]
    exact sum_congr rfl fun σ _ => by rw [coe_mulLeft, (turn τ σ).2, ← same _ _ (turn τ σ).1]
  rw [sum_comm, sum_congr rfl fun τ _ => shift τ, sum_const, sum_const, card_univ, card_univ, Fintype.card_perm,
    Fintype.card_perm, hβ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub (by omega)] at all
  have f0 : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  have f1 : (0 : ℝ) < (N - a).factorial := by exact_mod_cast (N - a).factorial_pos
  rw [div_le_iff₀ f0]
  refine le_of_mul_le_mul_left (all.trans_eq ?_) f1
  ring
end LowerBounds.Copies.Secret
