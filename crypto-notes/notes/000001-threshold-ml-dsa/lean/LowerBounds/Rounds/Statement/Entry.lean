import LowerBounds.Rounds.Statement.Network
/-! # A message that reaches several hosts at once

In `Network` the message enters at the coordinator's host. Here it enters at tick 0 at each host of a set, as from a
chain, and the coordinator only outputs. All other hosts sleep until something reaches them. The bound on delays holds
with the distance from the nearest host of the set in place of the distance from the coordinator. On a mesh in which the
message reaches every signer at once, that leaves two delays. Where it reaches only some hosts, two delays are still too
few against each signer that it does not reach, with all other hosts corrupt, if the key needs the share of a second signer on a host other than the coordinator's
(`EntryDelays65`). With only `f` hosts corrupt and the message at some signer of a mesh, `Entry65` speaks of one delay. The coalition must still pick the message, among
as many fresh ones as the search takes (about $2^{113.7}$ at $K = q = P = 1$). The claims are in the row model and count
calls for a given conversion, which must be efficient. `Q` is to bound the calls of set-up and session, which the row
model does not count. -/
noncomputable section
namespace LowerBounds.Rounds
open Classical Function Finset LowerBounds.Oracle

/-- A protocol on a network, with the hosts at which the message enters. -/
structure Entry (n : ℕ) (Ω Key St Msg M W Y C Z : Type) extends Network n Ω Key St Msg M W Y C Z where
  enters : Fin n → Prop

namespace Entry
variable {n : ℕ} {Ω Key St Msg M W Y C Z Cl : Type} (N : Entry n Ω Key St Msg M W Y C Z)

/-- The ticks before tick `r`. The hosts at which the message enters are awake from tick 0. -/
def upTo (μ : M) (acts : ℕ → Fin n → Prop) (st : Fin n → St) : ℕ → Tree (Fin n) W Y (Config n St Msg)
  | 0 => .ret ⟨st, N.enters, fun _ _ => none⟩
  | r + 1 => (upTo μ acts st r).bind (N.tick μ (acts r))
/-- The session up to tick `D`, with the coordinator's output. -/
def session (μ : M) (acts : ℕ → Fin n → Prop) (st : Fin n → St) (D : ℕ) : Tree (Fin n) W Y (Option (Y × Z)) :=
  (N.upTo μ acts st (D + 1)).map fun x => N.out (x.st N.coord)
/-- A step is *clean* if it comes too early to depend on any of the honest hosts `J`. -/
def Clean (J : Fin n → Prop) (r : ℕ) (h : Fin n) : Prop :=
  ∀ j, J j → ∀ i, N.enters i → r < N.G.dist i j + N.G.dist j h
/-- The deadline `D` is below each walk from a host at which the message enters to `j`, on to `g` and to the coordinator. -/
def Below (D : ℕ) (j g : Fin n) : Prop := ∀ i, N.enters i → D < N.G.dist i j + N.G.dist j g + N.G.dist g N.coord

variable [Inhabited St]
/-- The next definitions are those of `Network`, on these sessions. -/
def against (D : ℕ) (J : Fin n → Prop) : Scheme Ω (Key × (Fin n → St)) M W Y C Z where
  view ω := (N.key ω, fun h => if J h then default else N.init ω h)
  fmt v := N.fmt v.1
  session ω μ R := (N.session μ (fun _ _ => True) (N.init ω) D).run R
def lister (D : ℕ) (J F : Fin n → Prop) (cls : Key × (Fin n → St) → W → Option Cl) (v : Key × (Fin n → St)) (μ : M) :
    Tree Unit W Y (List (W × Y)) :=
  ((N.session μ (fun r h => N.Useful D r h ∧ N.Clean J r h) v.2 D).logged.map fun r =>
    (r.2.filter fun e => F e.2.1 ∧ cls v e.1 ≠ none).map fun e => (e.1, e.2.2)).relabel (fun _ => ()) id
def Bounded (D : ℕ) (J F : Fin n → Prop) (cls : Key × (Fin n → St) → W → Option Cl) (K q : ℕ) : Prop :=
  ∀ ω μ R, ((N.session μ (N.Useful D) (N.init ω) D).tr R).length ≤ q ∧
    ((N.session μ (N.Useful D) (N.init ω) D).tr R).countP
      (fun e => F e.2 ∧ cls ((N.against D J).view ω) e.1 ≠ none) ≤ K
def sig (D : ℕ) (μ : M) (ω : Ω) (R : W → Y) : Option (Y × Z) := (N.session μ (fun _ _ => True) (N.init ω) D).run R
def Asks (D : ℕ) (F : Fin n → Prop) (μ : M) (ω : Ω) (R : W → Y) (w : W) : Prop :=
  ∃ g, F g ∧ (w, g) ∈ (N.session μ (N.Useful D) (N.init ω) D).tr R
def Moves (D : ℕ) (J : Fin n → Prop) (T : Convert (Key × (Fin n → St)) W C Z Cl) (μ : M) (ω : Ω) (R : W → Y) (w : W) :
    Prop :=
  T.Moves (N.fmt (N.key ω)) ((N.against D J).view ω) (N.sig D μ ω R) w

variable [Fintype Ω] [Fintype W] [Fintype Y]
def signs (D : ℕ) (E : Ω → (W → Y) → W → Prop) (μ : M) : ℝ :=
  pr fun x : Ω × (W → Y) => ∃ w, (N.fmt (N.key x.1)).Lands x.2 (N.sig D μ x.1 x.2) w ∧ E x.1 x.2 w
def omitted (D : ℕ) (F : Fin n → Prop) (q : ℕ) (μ : M) : ℝ :=
  ∑ t ∈ range (q + 1), pr fun x : Ω × (W → Y) × (W → Y) =>
    (N.fmt (N.key x.1)).Valid x.2.2 (redirect F x.2.1 x.2.2 t (N.session μ (N.Useful D) (N.init x.1) D))
end Entry

/-- **One delay is below each walk.** For two hosts other than the coordinator's, each deadline of at most one
delay is below the walks, wherever the message enters. On a mesh, a deadline of two is not, if it enters at `j`, so the
bounds below are then silent. If it does not enter at `j`, a deadline of two is below the walks. -/
def EntryWalks : Prop :=
  ∀ (n : ℕ) (Ω Key St Msg M W Y C Z : Type) (N : Entry n Ω Key St Msg M W Y C Z) (j g : Fin n),
    g ≠ N.coord → j ≠ g → N.Below 1 j g ∧ (N.G = ⊤ → N.enters j → ¬N.Below 2 j g) ∧ (¬N.enters j → N.Below 2 j g)

/-- **All hosts but one corrupt.** Let `D` be below each walk through `j` and `g`, let each session sign with chance at least
`σ` with a signature that moves, and let `η` bound the omitted-query forgers against `g`. Then the birthday forger against
`j` costs under $2^{192}$ calls for each success at ML-DSA-65, unless $K q P / (\sigma - \eta)^2 \gt 2^{154.6}$. -/
def EntryDelays65 : Prop :=
  ∀ (n : ℕ) (Ω Key St Msg M W Y C Z Cl : Type) [Inhabited St] [Fintype Ω] [Nonempty Ω] [Fintype M] [Fintype W]
    [Fintype Y] [Nonempty Y] [Fintype Cl] [Nonempty Cl] (N : Entry n Ω Key St Msg M W Y C Z) (D K q Q : ℕ)
    (j g : Fin n) (T : Convert (Key × (Fin n → St)) W C Z Cl) (σ η : ℝ),
    let P := Fintype.card Cl
    let B := ballSize 49
    let m := requests K q P B
    let m' := targets K q P B
    ∀ (μ : Fin m → M) (μ' : Fin m' → M), Injective (Sum.elim μ μ') → N.Below D j g →
    N.Bounded D (· = j) (· = g) T.cls K q → (∀ k, (N.fmt k).Balanced (0.999 / B) (1.001 / B)) →
    0 < K → K ≤ q → Q ≤ 2 ^ 100 → η < σ →
    (∀ μ, σ ≤ N.signs D (N.Moves D (· = j) T μ) μ) →
    (∀ μ, N.omitted D (· = g) q μ ≤ η) → K * q * P / (σ - η) ^ 2 ≤ (2 : ℝ) ^ (154.6 : ℝ) →
    ∃ Λ : Lister (N.against D (· = j)) K q, Λ.prog = N.lister D (· = j) (· = g) T.cls ∧
      (Q + m * q + m' : ℝ) < 2 ^ 192 * success Λ T μ μ'

/-- **The coordinator and `f` hosts corrupt.** Let `D` be below each walk through two hosts other
than the coordinator's. Let `η` bound the omitted-query forgers that hold the coordinator alone, and let each session
sign with chance at least `σ`, with a signature that moves for each coalition with a host that queries the point in a
useful step. Then some set `F` of `f` hosts gives the coordinator and `F` a birthday forger that costs under $2^{192}$
calls for each success at ML-DSA-65, unless $K q P / p^2 \gt 2^{154.6}$ with $p = f (\sigma - \eta)/(n - 1)$. -/
def Entry65 : Prop :=
  ∀ (n : ℕ) (Ω Key St Msg M W Y C Z Cl : Type) [Inhabited St] [Fintype Ω] [Nonempty Ω] [Fintype M] [Fintype W]
    [Fintype Y] [Nonempty Y] [Fintype Cl] [Nonempty Cl] (N : Entry n Ω Key St Msg M W Y C Z) (f D K q Q : ℕ)
    (T : Convert (Key × (Fin n → St)) W C Z Cl) (σ η : ℝ),
    let P := Fintype.card Cl
    let B := ballSize 49
    let m := requests K q P B
    let m' := targets K q P B
    let sets := (univ.erase N.coord).powersetCard f
    ∀ (μ : Fin m → M) (μ' : Fin m' → M), Injective (Sum.elim μ μ') →
    (∀ j g, j ≠ N.coord → g ≠ N.coord → j ≠ g → N.Below D j g) →
    (∀ F ∈ sets, N.Bounded D (N.outside F) (· ∈ F) T.cls K q) →
    (∀ k, (N.fmt k).Balanced (0.999 / B) (1.001 / B)) → 0 < f → f + 1 < n → 0 < K → K ≤ q → Q ≤ 2 ^ 100 → η < σ →
    (∀ μ, σ ≤ N.signs D (fun ω R w => ∀ F ∈ sets, N.Asks D (· ∈ F) μ ω R w →
      N.Moves D (N.outside F) T μ ω R w) μ) →
    (∀ μ, N.omitted D (· ≠ N.coord) q μ ≤ η) → K * q * P / (f * (σ - η) / (n - 1)) ^ 2 ≤ (2 : ℝ) ^ (154.6 : ℝ) →
    ∃ F ∈ sets, ∃ Λ : Lister (N.against D (N.outside F)) K q, Λ.prog = N.lister D (N.outside F) (· ∈ F) T.cls ∧
      (Q + m * q + m' : ℝ) < 2 ^ 192 * success Λ T μ μ'

end LowerBounds.Rounds
