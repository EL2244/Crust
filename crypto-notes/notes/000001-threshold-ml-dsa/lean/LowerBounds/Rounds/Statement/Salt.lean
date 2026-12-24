import LowerBounds.Rounds.Statement.Search
/-! # A request with a free part

A binding factor is a hash of the request that picks one of `G` commitments. If the request is the message alone, each
entry of the birthday search meets a factor of its own, and the search costs about $\sqrt{G B}$ calls. Here the request
also holds a *salt*: any field that the coalition picks, that enters the hash of the factor and that does not enter the
challenge hash. A list of attempts, or the commitments of corrupt signers, can be such a field. The coalition then fixes
one factor, searches with the one commitment that it gives, and only after the match tries salts until the hash gives
that factor. If the field takes about `G` values, the cost is about $2\sqrt{B} + G$, so the factor must carry nearly the bits
of the level itself. With `R` salts this forger wins with chance at most `R/G`, and the better search for few salts, which
collects `G/R` matches, is Theorem 27 of `proofs/lower-bounds/rounds-factor.md`.

The claims are in the row model of `Statement/Search`. The factors of all requests form one more uniform table. A session
reads the row of its message and the factor of its own request. `Q` is to bound the calls of set-up and session, which
the row model does not count, and the coalition must find the commitment `w₀` from its view, and make each salt, by cheap work.
That the salt stays out of the challenge hash enters through `SignsAt` alone. -/
noncomputable section
namespace LowerBounds.Rounds
open Classical Function Finset LowerBounds.Oracle

/-- A scheme whose requests are a message with one of `R` salts. A session gets the factor of its request. -/
structure Salted (Ω V M W Y C Z : Type) (R G : ℕ) where
  view : Ω → V
  fmt : V → Format W Y C Z
  session : Ω → M → Fin R → Fin G → (W → Y) → Option (Y × Z)

variable {Ω V M W Y C Z : Type} {R G : ℕ}

/-- The coalition hashes the request with each salt, and keeps the first salt that gives the factor `g₀`. -/
def grind (R : ℕ) (g₀ : Fin G) : Tree Unit (Fin R) (Fin G) (Option (Fin R)) :=
  (Tree.all R fun s => .ask () s .ret).map fun f => Fin.find? fun s => decide (f s = g₀)

/-- The scheme as the forger meets it. Once a message is picked, the coalition runs `grind` on the factors of that message,
and requests a signature with the salt found. The session then runs with the true factor of the request. -/
def Salted.ground (S : Salted Ω V M W Y C Z R G) (g₀ : Fin G) : Scheme (Ω × (M → Fin R → Fin G)) V M W Y C Z where
  view x := S.view x.1
  fmt := S.fmt
  session x μ row := ((grind R g₀).run (x.2 μ)).bind fun s => S.session x.1 μ s (x.2 μ s) row

/-- The lister that names the commitment `w₀`, with one call. -/
def single (w₀ : V → W) (v : V) (_ : M) : Tree Unit W Y (List (W × Y)) :=
  .ask () (w₀ v) fun y => .ret [(w₀ v, y)]

/-- The plain conversion with one class: that commitment, which is its own target. -/
def plainOn (w₀ : V → W) : Convert V W C Z Unit where
  cls v w := if w = w₀ v then some () else none
  target v _ := w₀ v
  φ _ _ := Equiv.refl _
  conv _ σ := σ.2

/-- Under the factor `g₀`, a session on any message with any salt signs at `w₀` with chance at least `p`. -/
def Salted.SignsAt [Fintype Ω] [Fintype W] [Fintype Y] (S : Salted Ω V M W Y C Z R G) (g₀ : Fin G) (w₀ : V → W) (p : ℝ) :
    Prop :=
  ∀ ν s, p ≤ pr fun x : Ω × (W → Y) => (S.fmt (S.view x.1)).Lands x.2 (S.session x.1 ν s g₀ x.2) (w₀ (S.view x.1))

/-- **A free salt.** With `m` requests, `m'` targets and `R` salts, the forger makes at most `m + m'` calls for the search
and `R` for the salts. It wins with chance at least
$\frac{lo}{hi}\bigl(1 - (1 - m\,hi)^{m'}\bigr)\bigl(p\,(1 - (1 - 1/G)^R) - (m - 1)\,hi/2\bigr)$. -/
def FreeSalt : Prop :=
  ∀ (Ω V M W Y C Z : Type) [Fintype Ω] [Nonempty Ω] [Fintype M] [Fintype W] [Fintype Y] [Nonempty Y] (R G m m' : ℕ)
    (S : Salted Ω V M W Y C Z R G) (g₀ : Fin G) (w₀ : V → W) (μ : Fin m → M) (μ' : Fin m' → M) (lo hi p : ℝ),
    Injective (Sum.elim μ μ') → 0 ≤ lo → (∀ v, (S.fmt v).Balanced lo hi) → 0 < m → m * hi ≤ 1 → 0 ≤ p →
    S.SignsAt g₀ w₀ p →
    ∃ Λ : Lister (S.ground g₀) 1 1, Λ.prog = single w₀ ∧
      (∀ π x H, (((birthday Λ (plainOn w₀) μ μ' π).pick ((S.ground g₀).view x)).tr H).length ≤ m + m') ∧
      (∀ F, ((grind R g₀).tr F).length ≤ R) ∧
      lo / hi * (1 - (1 - m * hi) ^ m') * (p * (1 - (1 - 1 / G) ^ R) - (m - 1) * hi / 2) ≤ success Λ (plainOn w₀) μ μ'

/-- **A free salt at ML-DSA-65.** With `G` salts at hand and $p \ge 2^{-60}$, the forger costs under $2^{192}$ calls for each
success unless $G/p \gt 3 \cdot 2^{189}$, which is about $2^{190.58}$. -/
def FreeSalt65 : Prop :=
  ∀ (Ω V M W Y C Z : Type) [Fintype Ω] [Nonempty Ω] [Fintype M] [Fintype W] [Fintype Y] [Nonempty Y] (G Q : ℕ)
    (S : Salted Ω V M W Y C Z G G) (g₀ : Fin G) (w₀ : V → W) (p : ℝ),
    let B := ballSize 49
    let m := requests 1 1 1 B
    let m' := targets 1 1 1 B
    ∀ (μ : Fin m → M) (μ' : Fin m' → M), Injective (Sum.elim μ μ') →
    (∀ v, (S.fmt v).Balanced (0.999 / B) (1.001 / B)) → Q ≤ 2 ^ 100 → 1 / 2 ^ 60 ≤ p → S.SignsAt g₀ w₀ p →
    G / p ≤ 3 * 2 ^ 189 →
    ∃ Λ : Lister (S.ground g₀) 1 1, Λ.prog = single w₀ ∧
      (Q + G + m + m' : ℝ) < 2 ^ 192 * success Λ (plainOn w₀) μ μ'

end LowerBounds.Rounds
