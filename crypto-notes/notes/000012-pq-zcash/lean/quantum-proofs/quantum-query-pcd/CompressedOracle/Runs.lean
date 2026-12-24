import CompressedOracle.Picture
/-! Runs with queries in superposition and programmed cells, and what the analysis asks of a format. -/
open Finset Classical Matrix
noncomputable section
namespace QueryPcd
variable {F Cu Y C Pt ι L Ω T : Type} [AddCommGroup F] [Fintype F] [AddCommGroup Y] [Fintype Y] [Fintype C] [Fintype Cu] [Fintype ι]
  [Fintype Ω] {cl : Cu → ι}
/-- One run of the simulator: with probability μ ω it programs the cells X ω with the values y ω, and the log becomes nl ω. -/
structure Req (cl : Cu → ι) (Y L Ω : Type) where
  μ : Ω → ℝ
  X : Ω → Finset ι
  y : Ω → ∀ i, Val cl Y i
  nl : Ω → L
def Req.pr (q : Req cl Y L Ω) (E : Ω → Prop) : ℝ := ∑ ω, if E ω then q.μ ω else 0
def Req.put (q : Req cl Y L Ω) (ω : Ω) (D : DB cl Y) : DB cl Y := fun i => if i ∈ q.X ω then some (q.y ω i) else D i
/-- Programming in the plain picture. The registers of X are swapped with spare ones, z, which join the memory with the draw ω. -/
def prog {M : Type} (q : M → Req cl Y L Ω) (v : Ix C cl Y M → ℂ) : Ix C cl Y (M × Ω × DB cl Y) → ℂ := fun (c, D, m, ω, z) =>
  if (∀ i ∈ (q m).X ω, D i = some ((q m).y ω i)) ∧ ∀ i ∉ (q m).X ω, z i = none then
    (√((q m).μ ω) : ℝ) * v (c, (fun i => if i ∈ (q m).X ω then z i else D i), m) else 0

/-- Run M log n t N v: the state v, in the plain picture with memory M, is reached by steps whose weights k sum to n and whose
√k sum to t, and by N runs of the simulator, whose cells count in n. The log lists what was programmed, and steps keep it. -/
inductive Run (π : Pic F Cu Y C Pt) (cl : Cu → ι) (out : L → Finset ι) (l0 : L) (ok : L → Req cl Y L Ω → ℕ → Prop) :
    (M : Type) → [Fintype M] → (M → L) → ℕ → ℝ → ℕ → (Ix C cl Y M → ℂ) → Prop
  | start {M : Type} [Fintype M] (m0 : M) :
      Run π cl out l0 ok M (fun _ => l0) 0 0 0 (π.plain fun x => if x.2 = m0 then ((√(Fintype.card F))⁻¹ : ℝ) else 0)
  | step {M M' : Type} [Fintype M] [Fintype M'] {log log' n t N v} (O : F → Matrix M' M ℂ) {J S J' S'} (k : ℕ) :
      Run π cl out l0 ok M log n t N v → π.Reads O J S J' S' → (∀ f, (O f)ᴴ * O f = 1) →
      (∀ f m' m, O f m' m ≠ 0 → log' m' = log m) → (∀ m, π.weight cl (out (log m)) (J m) (S m) ≤ k) →
      Run π cl out l0 ok M' log' (n + k) (t + √k) N (π.hat O *ᵥ v)
  | sim {M : Type} [Fintype M] {log n t N v} (q : M → Req cl Y L Ω) (k : ℕ) :
      Run π cl out l0 ok M log n t N v → (∀ m, ok (log m) (q m) k) →
      Run π cl out l0 ok (M × Ω × DB cl Y) (fun x => (q x.1).nl x.2.1) (n + k) t (N + 1) (prog q v)

/-- What steps (1), (2) and (5) of the proof use. tr ξ D is what lies under ξ, and Unc says that D is unclean. -/
structure Ana (π : Pic F Cu Y C Pt) (cl : Cu → ι) (L T : Type) (n : ℕ) (ε η η2 : ℝ) where
  app : ι
  out : L → Finset ι
  l0 : L
  out0 : out l0 = {app}
  tr : ι → DB cl Y → T
  tr_self : ∀ ξ D o, tr ξ (Function.update D ξ o) = tr ξ D
  tr_thin : ∀ ξ D i, i ≠ app → Thin (fun o => tr ξ (Function.update D i o)) η
  u : ℕ
  J : ι → T → Finset Pt
  J_card : ∀ ξ t, #(J ξ t) ≤ u
  Bad : ∀ ξ, T → F → Val cl Y ξ → Prop
  Bad_inv : ∀ ξ t f g v, g ∈ π.van (J ξ t) → Bad ξ t f v → Bad ξ t (f + g) v
  Bad_far : ∀ ξ t f v, Bad ξ t f v → ∀ p, cl p = ξ → p ∉ π.R' (J ξ t)
  Bad_den : ∀ ξ t f, LowDegreeOracle.P (Bad ξ t f) ≤ ε
  Unc : L → DB cl Y → Prop
  unc0 : ∀ D, dom app D = ∅ → ¬ Unc l0 D
  unc_thin : ∀ l D i, app ∈ out l → i ∉ out l → #(insert i (dom app D)) ≤ n → Thin (fun o => Unc l (Function.update D i o)) η2

namespace Ana
variable {π : Pic F Cu Y C Pt} {n : ℕ} {ε η η2 : ℝ} (A : Ana π cl L T n ε η η2)
def W (ξ : ι) (t : T) (f : F) : Prop := A.Bad ξ t f (cellOf cl (π.r f) ξ)
structure OK (l : L) (q : Req cl Y L Ω) (k : ℕ) : Prop where
  nonneg : ∀ ω, 0 ≤ q.μ ω
  total : ∑ ω, q.μ ω = 1
  card : ∀ ω, #(q.X ω) ≤ k
  app : ∀ ω, A.app ∉ q.X ω
  out : ∀ ω, A.out (q.nl ω) = A.out l ∪ q.X ω
  hit : ∀ i, q.pr (fun ω => i ∈ q.X ω) ≤ η
  tr : ∀ D ξ, q.pr (fun ω => (∀ i ∈ q.X ω, D i = none) ∧ ξ ∉ q.X ω ∧ A.tr ξ (q.put ω D) ≠ A.tr ξ D) ≤ k * η
  unc : ∀ D, #(dom A.app D) + k ≤ n → (∀ i ∈ A.out l, D i ≠ none) →
    q.pr (fun ω => (∀ i ∈ q.X ω, D i = none) ∧ ¬ A.Unc l D ∧ A.Unc (q.nl ω) (q.put ω D)) ≤ k * η2
/-- What steps (3) and (4) use: the record ϖ of the extractor, and the cases. -/
structure Record {M : Type} (log : M → L) (Top : M → F → Prop) (R : Type) (η1 : ℝ) where
  ϖ : M → DB cl Y → R
  fail : R → Prop
  miss : R → Option (Cu × Finset Y)
  unc : R → Prop
  lst : R → Finset (ι × T)
  thin : ∀ m D i, A.app ∈ A.out (log m) → i ∉ A.out (log m) → #(insert i (dom A.app D)) ≤ n + (π.iota * A.u + 1) →
    Thin (fun o => ϖ m (Function.update D i o)) η1
  lst_ok : ∀ m D, ∀ x ∈ lst (ϖ m D), x.1 ∉ A.out (log m) ∧ D x.1 ≠ none ∧ A.tr x.1 D = x.2
  miss_ok : ∀ m D w S, miss (ϖ m D) = some (w, S) → cl w ≠ A.app ∧ (#S : ℝ) / Fintype.card Y ≤ η ∧
    ∀ v, D (cl w) = some v → v ⟨w, rfl⟩ ∉ S
  unc_ok : ∀ m D, unc (ϖ m D) → A.Unc (log m) D
  cases : ∀ m D f, A.app ∈ A.out (log m) → fail (ϖ m D) → (∀ i ∈ A.out (log m), D i = some (cellOf cl (π.r f) i)) → Top m f →
    (∃ x ∈ lst (ϖ m D), A.W x.1 x.2 f) ∨ (∃ w S, miss (ϖ m D) = some (w, S) ∧ π.r f w ∈ S) ∨ unc (ϖ m D)
end Ana
/-- κ_q -/
def kappa (t n N k0 ub ε η η1 η2 : ℝ) : ℝ :=
  4 * (t * √ε + 2.1 * √(n ^ 3 * η) + 2.1 * ub * √(n * η1) + N * √(n * ub * η)) ^ 2 + 8 * n ^ 2 * η2 + (18 * k0 ^ 2 + 2 * n + 2) * η1
end QueryPcd
