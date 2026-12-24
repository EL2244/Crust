import CompressedOracle.Runs
/-! Runs in which calls are told from queries. -/
open Finset Classical Matrix
noncomputable section
namespace QueryPcd
variable {F Cu Y C Pt ι L Ω : Type} [AddCommGroup F] [Fintype F] [AddCommGroup Y] [Fintype Y] [Fintype C] [Fintype Cu] [Fintype ι]
  [Fintype Ω]
/-- the log, and the points called so far: off the cube, and on it -/
structure Mem (M L Pt Cu : Type) where
  log : M → L
  Q : M → Finset Pt
  S : M → Finset Cu
/-- CallRun M μ n tq N t n' T v: as Run, with tq the sum of √k over the t queries, n' their weight off the cube, and T the number
of points called. A call adds its points to the record μ, which steps keep. -/
inductive CallRun (π : Pic F Cu Y C Pt) (cl : Cu → ι) (out : L → Finset ι) (l0 : L) (ok : L → Req cl Y L Ω → ℕ → Prop) :
    (M : Type) → [Fintype M] → Mem M L Pt Cu → ℕ → ℝ → ℕ → ℕ → ℕ → ℕ → (Ix C cl Y M → ℂ) → Prop
  | start {M : Type} [Fintype M] (m0 : M) : CallRun π cl out l0 ok M ⟨fun _ => l0, fun _ => ∅, fun _ => ∅⟩ 0 0 0 0 0 0
      (π.plain fun x => if x.2 = m0 then ((√(Fintype.card F))⁻¹ : ℝ) else 0)
  | query {M M' : Type} [Fintype M] [Fintype M'] {μ μ' n tq N t n' T v} (O : F → Matrix M' M ℂ) {J S J' S'} (k o : ℕ) :
      CallRun π cl out l0 ok M μ n tq N t n' T v → π.Reads O J S J' S' → (∀ f, (O f)ᴴ * O f = 1) →
      (∀ f m' m, O f m' m ≠ 0 → μ'.log m' = μ.log m ∧ μ'.Q m' = μ.Q m ∧ μ'.S m' = μ.S m) →
      (∀ m, π.weight cl (out (μ.log m)) (J m) (S m) ≤ k) → (∀ m, π.iota * #(J m) ≤ o) →
      CallRun π cl out l0 ok M' μ' (n + k) (tq + √k) N (t + 1) (n' + o) T (π.hat O *ᵥ v)
  | call {M M' : Type} [Fintype M] [Fintype M'] {μ μ' n tq N t n' T v} (O : F → Matrix M' M ℂ) {J S J' S'} (k p : ℕ) :
      CallRun π cl out l0 ok M μ n tq N t n' T v → π.Reads O J S J' S' → (∀ f, (O f)ᴴ * O f = 1) →
      (∀ f m' m, O f m' m ≠ 0 → μ'.log m' = μ.log m ∧ μ'.Q m' = μ.Q m ∪ J m ∧ μ'.S m' = μ.S m ∪ S m) →
      (∀ m, π.weight cl (out (μ.log m)) (J m) (S m) ≤ k) → (∀ m, #(J m) + #(S m) ≤ p) →
      CallRun π cl out l0 ok M' μ' (n + k) tq N t n' (T + p) (π.hat O *ᵥ v)
  | sim {M : Type} [Fintype M] {μ n tq N t n' T v} (q : M → Req cl Y L Ω) (k : ℕ) :
      CallRun π cl out l0 ok M μ n tq N t n' T v → (∀ m, ok (μ.log m) (q m) k) →
      CallRun π cl out l0 ok (M × Ω × DB cl Y) ⟨fun x => (q x.1).nl x.2.1, fun x => μ.Q x.1, fun x => μ.S x.1⟩
        (n + k) tq (N + 1) t n' T (prog q v)
end QueryPcd
