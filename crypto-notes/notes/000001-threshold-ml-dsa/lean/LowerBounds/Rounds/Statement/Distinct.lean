import LowerBounds.Rounds.Statement.Network
/-! # Delays and votes, counted in the coalition's distinct points

The theorems of `Network` charge each list with `q`, the queries of all hosts in useful steps, and count a point once for
each corrupt host that queries it. Where all signers hash the same point, both counts grow with the number of hosts,
and the attack does not. The coalition runs its own hosts alone and asks each point once. So here `L` counts the distinct
points of the coalition's own steps and `K` those with a class, and a scheme with one point for each message has
$K = L = 1$ on any number of hosts. The model is that of `Network`, with one row for each message. -/
noncomputable section
namespace LowerBounds.Rounds
open Classical Function Finset LowerBounds.Oracle

/-- The same program, which keeps its answers: it looks a point up in `seen`, and queries it only if it is new. -/
def once {L X Y O : Type} : Tree L X Y O → (X → Option Y) → Tree L X Y O
  | .ret o, _ => .ret o
  | .ask l x k, seen => (seen x).elim (.ask l x fun y => once (k y) (update seen x (some y))) fun y => once (k y) seen

namespace Network
variable {n : ℕ} {Ω Key St Msg M W Y C Z Cl : Type} (N : Network n Ω Key St Msg M W Y C Z) [Inhabited St]
  (D : ℕ) (J F : Fin n → Prop) (cls : Key × (Fin n → St) → W → Option Cl)

/-- The lister of `Network`, which now queries each point once and names each point once. -/
def listerOnce (v : Key × (Fin n → St)) (μ : M) : Tree Unit W Y (List (W × Y)) :=
  once ((N.lister D J F cls v μ).map List.dedup) fun _ => none

/-- The steps that the coalition runs for a list query at most `L` distinct points, and the hosts `F` query at most `K`
distinct points with a class in them. -/
def Distinct (K L : ℕ) : Prop :=
  ∀ ω μ R,
    let v := (N.against D J).view ω
    let t := (N.session μ (fun r h => N.Useful D r h ∧ N.Clean J r h) v.2 D).tr R
    {w | ∃ g, (w, g) ∈ t}.ncard ≤ L ∧ {w | (∃ g, F g ∧ (w, g) ∈ t) ∧ cls v w ≠ none}.ncard ≤ K
end Network

/-- **A signer that hashes the point, in rows.** Let `D` be below each triangle through an honest host of `J` and a host of
`F`. With chance at least `σ`, let each session sign at a point that a host of `F` queries, with a signature that moves. Then the
birthday forger costs under $2^{192}$ calls for each success unless $K L P / \sigma^2 \gt 2^{154.6}$. The number of hosts does
not enter. -/
def NamedPoints65 : Prop :=
  ∀ (n : ℕ) (Ω Key St Msg M W Y C Z Cl : Type) [Inhabited St] [Fintype Ω] [Nonempty Ω] [Fintype M] [Fintype W]
    [Fintype Y] [Nonempty Y] [Fintype Cl] [Nonempty Cl] (N : Network n Ω Key St Msg M W Y C Z) (D K L Q : ℕ)
    (J F : Fin n → Prop) (T : Convert (Key × (Fin n → St)) W C Z Cl) (σ : ℝ),
    let P := Fintype.card Cl
    let B := ballSize 49
    let m := requests K L P B
    let m' := targets K L P B
    ∀ (μ : Fin m → M) (μ' : Fin m' → M), Injective (Sum.elim μ μ') → (∀ j g, J j → F g → D < N.triangle j g) →
    N.Distinct D J F T.cls K L → (∀ k, (N.fmt k).Balanced (0.999 / B) (1.001 / B)) →
    0 < K → K ≤ L → Q ≤ 2 ^ 100 → 0 < σ → (∀ μ, σ ≤ N.hashes D F (N.Moves D J T μ) μ) →
    K * L * P / σ ^ 2 ≤ (2 : ℝ) ^ (154.6 : ℝ) →
    ∃ Λ : Lister (N.against D J) K L, Λ.prog = N.listerOnce D J F T.cls ∧
      (Q + m * L + m' : ℝ) < 2 ^ 192 * success Λ T μ μ'

/-- **The coordinator with `f` corrupt signers, in distinct points.** Take the premises of `FewCorrupt65`, where the bound `q`
on all useful steps now serves the omitted-query forgers alone. Then the birthday forger pays for the distinct points of its
own steps. -/
def FewPoints65 : Prop :=
  ∀ (n : ℕ) (Ω Key St Msg M W Y C Z Cl : Type) [Inhabited St] [Fintype Ω] [Nonempty Ω] [Fintype M] [Fintype W]
    [Fintype Y] [Nonempty Y] [Fintype Cl] [Nonempty Cl] (N : Network n Ω Key St Msg M W Y C Z) (f D K L q Q : ℕ)
    (T : Convert (Key × (Fin n → St)) W C Z Cl) (σ η : ℝ),
    let P := Fintype.card Cl
    let B := ballSize 49
    let m := requests K L P B
    let m' := targets K L P B
    let sets := (univ.erase N.coord).powersetCard f
    ∀ (μ : Fin m → M) (μ' : Fin m' → M), Injective (Sum.elim μ μ') →
    (∀ j g, j ≠ N.coord → g ≠ N.coord → j ≠ g → D < N.triangle j g) →
    (∀ ω μ R, ((N.session μ (N.Useful D) (N.init ω) D).tr R).length ≤ q) →
    (∀ F ∈ sets, N.Distinct D (N.outside F) (· ∈ F) T.cls K L) →
    (∀ k, (N.fmt k).Balanced (0.999 / B) (1.001 / B)) → 0 < f → f + 1 < n → 0 < K → K ≤ L → Q ≤ 2 ^ 100 → η < σ →
    (∀ μ, σ ≤ N.signs D (fun ω R w => ∀ F ∈ sets, N.Asks D (· ∈ F) μ ω R w →
      N.Moves D (N.outside F) T μ ω R w) μ) →
    (∀ μ, N.omitted D (· ≠ N.coord) q μ ≤ η) → K * L * P / (f * (σ - η) / (n - 1)) ^ 2 ≤ (2 : ℝ) ^ (154.6 : ℝ) →
    ∃ F ∈ sets, ∃ Λ : Lister (N.against D (N.outside F)) K L, Λ.prog = N.listerOnce D (N.outside F) (· ∈ F) T.cls ∧
      (Q + m * L + m' : ℝ) < 2 ^ 192 * success Λ T μ μ'

/-- With the coordinator and `f` of the `T` other hosts corrupt, a product $K L P / (\sigma - \eta)^2$ of at most `b` bits meets the bound of `FewPoints65`. -/
def Share (f T : ℕ) (b : ℝ) : Prop :=
  ∀ x s : ℝ, 0 < s → x / s ^ 2 ≤ 2 ^ b → x / (f * s / T) ^ 2 ≤ (2 : ℝ) ^ (154.6 : ℝ)

/-- **The figures.** Among the `2f` voters of a quorum, `f - 1` corrupt ones leave 150.6, 152.2 and 152.5 bits at
$f = 2$, 8 and 33. One corrupt signer of 17 leaves 146.4. -/
def ShareFigures : Prop := Share 1 4 150.6 ∧ Share 7 16 152.2 ∧ Share 32 66 152.5 ∧ Share 1 17 146.4

end LowerBounds.Rounds
