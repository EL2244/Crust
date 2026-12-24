import LowerBounds.Common.Oracle
/-! # One round after the message: the omitted query and the birthday search

**The oracle.** Each fresh message `μ` has its own *row* of the random oracle, a uniform function `W → Y`. The row holds
every hash input that names the message: the challenge hash $H(\mu, \mathbf{w}_1)$, and any other hash of the request,
such as a binding factor. A session on `μ` reads the row of `μ` and no other fresh row. Keys, preprocessing, other hashes
and all coins lie in one uniform value `ω` that is drawn before the rows. So the model leaves out the chance that a
party guesses a fresh message that nobody sent it.

**Forgers.** Programs are query trees, whose hash calls are counted and whose other work is not. A bound of the form
"some forger exists" would be empty, since a tree may search for the key with no call. So each claim below is about one
forger that is written out here. It runs the scheme's own code, looks values up, compares them, and applies a given
lister and a given conversion. Nothing here bounds the work of these two, or hash calls that do not name the message.
So the bits in each claim are a fact about a scheme together with an efficient lister and conversion. -/
noncomputable section
namespace LowerBounds.Rounds
open Classical Function Finset LowerBounds.Oracle

/-- A signature format in the style of Fiat and Shamir, under one public key. A signature is a hash value `y` (for
ML-DSA, $\tilde{c}$) with a response `z` (for ML-DSA, $\mathbf{z}$ and the hint). -/
structure Format (W Y C Z : Type) where
  /-- The challenge that a hash value names (SampleInBall). -/
  chal : Y → C
  /-- The commitment that the verifier recomputes from challenge and response, or `none` if a norm check fails. -/
  commit : C → Z → Option W

variable {Ω V M W Y C Z Cl L : Type}

/-- The output `o` is a signature that verifies on the message whose row is `R`, and its point is `w`: the verifier
recomputes `w`, and the signature's hash value is the row's value there. -/
def Format.Lands (F : Format W Y C Z) (R : W → Y) (o : Option (Y × Z)) (w : W) : Prop :=
  ∃ z, o = some (R w, z) ∧ F.commit (F.chal (R w)) z = some w
/-- The output is a signature that verifies on the message whose row is `R`. -/
def Format.Valid (F : Format W Y C Z) (R : W → Y) (o : Option (Y × Z)) : Prop := ∃ w, F.Lands R o w
/-- A uniform hash value names each challenge with a probability between `lo` and `hi`. For SampleInBall on a random
stream both lie very near $1/\lvert B_\tau \rvert$, but for a negligible chance. That fact is a hypothesis here. -/
def Format.Balanced [Fintype Y] (F : Format W Y C Z) (lo hi : ℝ) : Prop :=
  ∀ c, lo ≤ pr (fun y => F.chal y = c) ∧ pr (fun y => F.chal y = c) ≤ hi

/-! ## The omitted query

A session of any number of rounds is one tree. Each query carries the name of the party that makes it, and `hon` marks
the honest names. -/

/-- The rest of a run in which corrupt parties take `y` for the value at `w`. Every other answer comes from `R`. -/
def pinned {O : Type} (hon : L → Prop) (R : W → Y) (w : W) (y : Y) : Tree L W Y O → O
  | .ret o => o
  | .ask l x k => pinned hon R w y (k (if ¬hon l ∧ x = w then y else R x))

/-- The forger with guess `t`. The session runs on the message with row `R`. The corrupt parties follow the scheme for
their first `t` queries. At the point of their next query, and at each repeat, they feed their own code the value of a
second message's row `R'`. Honest parties always read `R`. The forger counts and changes corrupt queries alone. -/
def redirect {O : Type} (hon : L → Prop) (R R' : W → Y) : ℕ → Tree L W Y O → O
  | _, .ret o => o
  | 0, .ask l x k => if hon l then redirect hon R R' 0 (k (R x)) else pinned hon R x (R' x) (k (R' x))
  | t + 1, .ask l x k => redirect hon R R' (if hon l then t + 1 else t) (k (R x))

/-- **Omitted query.** Let the corrupt parties make at most `q` queries. The chance that the session signs at a point
that no honest party queries is at most the sum, over the `q + 1` guesses, of the chance that the forger's output
verifies on the second message. So a uniform guess forges with at least that chance over `q + 1`. -/
def OmittedQuery : Prop :=
  ∀ (L W Y C Z : Type) [Fintype W] [Fintype Y] [Nonempty Y] (F : Format W Y C Z) (hon : L → Prop)
    (P : Tree L W Y (Option (Y × Z))) (q : ℕ), (∀ R, (P.tr R).countP (fun e => ¬hon e.2) ≤ q) →
    pr (fun R : W → Y => ∃ w, F.Lands R (P.run R) w ∧ ∀ l, hon l → (w, l) ∉ P.tr R) ≤
      ∑ t ∈ range (q + 1), pr fun x : (W → Y) × (W → Y) => F.Valid x.2 (redirect hon x.1 x.2 t P)

/-! ## The birthday search -/

/-- A signing scheme as a coalition of all parties but one signer meets it. -/
structure Scheme (Ω V M W Y C Z : Type) where
  /-- What the coalition holds when the steps before the message are over. -/
  view : Ω → V
  /-- The verifier under the public key, which the coalition knows. -/
  fmt : V → Format W Y C Z
  /-- The output of a session on a message, with the message's row, when all parties follow the scheme. -/
  session : Ω → M → (W → Y) → Option (Y × Z)

/-- A forger that follows the scheme. It picks the message of one session from its view and from hash calls, sees the
signature, and names a message and a signature with no further call. -/
structure Forger (V M W Y Z : Type) where
  Note : Type
  pick : V → Tree Unit (M × W) Y (Option (M × Note))
  finish : V → Note → Y × Z → M × Y × Z

/-- The forger wins if its signature verifies on a message other than the session's. -/
def Scheme.Wins (S : Scheme Ω V M W Y C Z) (A : Forger V M W Y Z) (ω : Ω) (H : M → W → Y) : Prop :=
  ∃ μ note σ, (A.pick (S.view ω)).run (uncurry H) = some (μ, note) ∧ S.session ω μ (H μ) = some σ ∧
    let out := A.finish (S.view ω) note σ
    out.1 ≠ μ ∧ (S.fmt (S.view ω)).Valid (H out.1) (some out.2)

/-- A *lister*: from the coalition's view alone, with at most `L` calls on a message's row, it names at most `K` points
that it has queried, each with its value. (With `K₂` calls for each listed point, `L = K K₂`.) -/
structure Lister (S : Scheme Ω V M W Y C Z) (K L : ℕ) where
  prog : V → M → Tree Unit W Y (List (W × Y))
  calls : ∀ ω μ R, ((prog (S.view ω) μ).tr R).length ≤ L
  size : ∀ ω μ R, ((prog (S.view ω) μ).run R).length ≤ K
  queried : ∀ ω μ R, ∀ e ∈ (prog (S.view ω) μ).run R, (e.1, ()) ∈ (prog (S.view ω) μ).tr R ∧ e.2 = R e.1

/-- How the coalition *converts* signatures. Some commitments have a *class* in `Cl`, and each class has one *target*
commitment. A response at a commitment `w` with challenge `c` is converted by `conv`, and should then verify at the
target of its class with the challenge `φ w c`. The bijection `φ` is fixed before any challenge is read. In the plain
case the classes are the possible commitments themselves, and `φ` and `conv` change nothing. A shift of the response
or a factor $\pm X^i$ joins several commitments in one class, and a binding factor raises the number of classes.

The conversion is any function of the coalition's view. One that finds the key puts all commitments in one class, so a
bound has content only for an efficient one. It reads the view with the point or the signature, and neither the
list nor the oracle, so an offset or a factor must be fixed by these. -/
structure Convert (V W C Z Cl : Type) where
  cls : V → W → Option Cl
  target : V → Cl → W
  φ : V → W → Equiv.Perm C
  conv : V → C × Z → Z

/-- The signature `o` at the commitment `w` *moves*: `w` has a class, and the converted signature verifies at the
class's target. A conversion need not succeed on every signature. A shift fails on a response that it pushes past the
norm bound, and this event asks success only of the session's own signature. -/
def Convert.Moves (T : Convert V W C Z Cl) (F : Format W Y C Z) (v : V) (o : Option (Y × Z)) (w : W) : Prop :=
  ∃ π y z, o = some (y, z) ∧ T.cls v w = some π ∧
    F.commit (T.φ v w (F.chal y)) (T.conv v (F.chal y, z)) = some (T.target v π)

variable {S : Scheme Ω V M W Y C Z} {K L' : ℕ}

/-- The chance that the session on `μ` *ends on its list*: it signs at a listed point, and its signature moves. -/
def ends [Fintype Ω] [Fintype W] [Fintype Y] (Λ : Lister S K L') (T : Convert V W C Z Cl) (μ : M) : ℝ :=
  pr fun x : Ω × (W → Y) => ∃ w, (S.fmt (S.view x.1)).Lands x.2 (S.session x.1 μ x.2) w ∧
    T.Moves (S.fmt (S.view x.1)) (S.view x.1) (S.session x.1 μ x.2) w ∧ (w, x.2 w) ∈ (Λ.prog (S.view x.1) μ).run x.2

/-- Some listed point has the class `π`, and its challenge moves to the challenge of the value `y'` at the target. -/
def Convert.Meets (T : Convert V W C Z Cl) (F : Format W Y C Z) (v : V) (l : List (W × Y)) (π : Cl) (y' : Y) : Prop :=
  ∃ e ∈ l, T.cls v e.1 = some π ∧ T.φ v e.1 (F.chal e.2) = F.chal y'

/-- **The birthday forger.** It runs the lister on the messages `μ i`, and hashes the target of class `π u` for each
message `μ' u`. It takes the first target that meets a list and the first list that it meets, requests that list's
message, and converts the signature. The match is a sort: each listed point gives the key of its class and the
challenge that `φ` names, each target the key of its class and its challenge, so `m K + m'` keys in all. -/
def birthday (Λ : Lister S K L') (T : Convert V W C Z Cl) {m m' : ℕ} (μ : Fin m → M) (μ' : Fin m' → M)
    (π : Fin m' → Cl) : Forger V M W Y Z where
  Note := M × Y
  pick v :=
    (Tree.all m fun i => (Λ.prog v (μ i)).relabel id (μ i, ·)).bind fun lists =>
    (Tree.all m' fun u => .ask () (μ' u, T.target v (π u)) .ret).map fun ys =>
      match (univ.filter fun p : Fin m' ×ₗ Fin m =>
          T.Meets (S.fmt v) v (lists (ofLex p).2) (π (ofLex p).1) (ys (ofLex p).1)).min with
      | (p : Fin m' ×ₗ Fin m) => some (μ (ofLex p).2, μ' (ofLex p).1, ys (ofLex p).1)
      | ⊤ => none
  finish v note σ := (note.1, note.2, T.conv v ((S.fmt v).chal σ.1, σ.2))

/-- The birthday forger's chance to win, over its uniform choice of classes, the state `ω` and the oracle. -/
def success [Fintype Ω] [Fintype M] [Fintype W] [Fintype Y] [Fintype Cl] (Λ : Lister S K L') (T : Convert V W C Z Cl)
    {m m' : ℕ} (μ : Fin m → M) (μ' : Fin m' → M) : ℝ :=
  pr fun x : (Fin m' → Cl) × Ω × (M → W → Y) => S.Wins (birthday Λ T μ μ' x.1) x.2.1 x.2.2

/-- **Birthday search.** Take `m` requests and `m'` targets on distinct messages, `P` classes, and a mean chance `p` that
a session ends on its list. The forger makes at most `m L + m'` calls, and wins with chance at least
$\frac{lo}{hi}\,\bigl(1 - (1 - m K\, hi / P)^{m'}\bigr)\,\bigl(p - (m - 1) K L\, hi / 2\bigr) / K$. -/
def Birthday : Prop :=
  ∀ (Ω V M W Y C Z Cl : Type) [Fintype Ω] [Nonempty Ω] [Fintype M] [Fintype W] [Fintype Y] [Nonempty Y] [Fintype Cl]
    [Nonempty Cl] (S : Scheme Ω V M W Y C Z) (K L m m' : ℕ) (Λ : Lister S K L) (T : Convert V W C Z Cl)
    (μ : Fin m → M) (μ' : Fin m' → M) (lo hi p : ℝ),
    Injective (Sum.elim μ μ') → 0 ≤ lo → (∀ v, (S.fmt v).Balanced lo hi) → 0 < K → 0 < m →
    m * K * hi ≤ Fintype.card Cl → m * p ≤ ∑ i, ends Λ T (μ i) →
    (∀ π ω H, (((birthday Λ T μ μ' π).pick (S.view ω)).tr H).length ≤ m * L + m') ∧
    lo / hi * (1 - (1 - m * K * hi / Fintype.card Cl) ^ m') * (p - (m - 1) * K * L * hi / 2) / K ≤ success Λ T μ μ'

/-- The number of requests that balances the search, $\lceil \sqrt{P B / (K L)} \rceil$. -/
def requests (K L P B : ℕ) : ℕ := ⌈√(P * B / (K * L) : ℝ)⌉₊
/-- The number of targets that gives one match on average, $\lceil P B / (m K) \rceil$. -/
def targets (K L P B : ℕ) : ℕ := ⌈(P * B / (requests K L P B * K) : ℝ)⌉₊

/-- **Cost.** Let the challenge space have `B` elements, balanced within a factor $1 \pm \theta$, and let the coalition
spend `Q` calls on the set-up and the session. Put $\Gamma = \sqrt{K L P B}/p$, which is $K\sqrt{K_2 P B}/p$. All calls
over the chance to win are then at most $4\Gamma$. The claim asks that $\Gamma \le 0.3 B$ (above that, a search with
the public key alone costs about `B`), and that `Q` is small beside the search. -/
def Cost : Prop :=
  ∀ (Ω V M W Y C Z Cl : Type) [Fintype Ω] [Nonempty Ω] [Fintype M] [Fintype W] [Fintype Y] [Nonempty Y] [Fintype Cl]
    [Nonempty Cl] (S : Scheme Ω V M W Y C Z) (K L B Q : ℕ) (Λ : Lister S K L) (T : Convert V W C Z Cl) (θ p : ℝ),
    let P := Fintype.card Cl
    let m := requests K L P B
    let m' := targets K L P B
    ∀ (μ : Fin m → M) (μ' : Fin m' → M), Injective (Sum.elim μ μ') →
    0 ≤ θ → θ ≤ 1 / 1000 → (∀ v, (S.fmt v).Balanced ((1 - θ) / B) ((1 + θ) / B)) →
    0 < K → 0 < L → 0 < p → m * p ≤ ∑ i, ends Λ T (μ i) →
    √(K * L * P * B) / p ≤ 0.3 * B → 1000 * (Q + 1) * K ≤ √(K * L * P * B) →
    (Q + m * L + m' : ℝ) ≤ 4 * (√(K * L * P * B) / p) * success Λ T μ μ'

/-- The number of challenges with `τ` coefficients $\pm 1$ among 256. -/
def ballSize (τ : ℕ) : ℕ := Nat.choose 256 τ * 2 ^ τ

/-- **Sizes.** The challenge spaces of ML-DSA-44, -65 and -87 have about 192.8, 225.3 and 257.0 bits. A product
$K^2 K_2 P / p^2$ of `b` bits leaves the cost $4\Gamma$ under $2^\lambda$ when $16 \cdot 2^b B \lt 2^{2\lambda}$. That holds
for 59.2 bits at level 128, for 154.6 bits at level 192 and for 250.9 bits at level 256, and for 122.9 bits when
ML-DSA-87 is held to level 192. -/
def Sizes : Prop :=
  ((2 : ℝ) ^ (192.7 : ℝ) < ballSize 39 ∧ 16 * 2 ^ (59.2 : ℝ) * (ballSize 39 : ℝ) < 2 ^ 256) ∧
  ((2 : ℝ) ^ (225.3 : ℝ) < ballSize 49 ∧ 16 * 2 ^ (154.6 : ℝ) * (ballSize 49 : ℝ) < 2 ^ 384) ∧
  ((2 : ℝ) ^ (257 : ℝ) < ballSize 60 ∧ 16 * 2 ^ (250.9 : ℝ) * (ballSize 60 : ℝ) < 2 ^ 512 ∧
    16 * 2 ^ (122.9 : ℝ) * (ballSize 60 : ℝ) < 2 ^ 384)

/-- With `τ` signs in a challenge, balanced within a thousandth, and at most $2^e$ calls for the set-up and the session,
the birthday forger costs under $2^\lambda$ calls for each success unless $K L P / p^2 \gt 2^b$. -/
def Level (τ e lam : ℕ) (b : ℝ) : Prop :=
  ∀ (Ω V M W Y C Z Cl : Type) [Fintype Ω] [Nonempty Ω] [Fintype M] [Fintype W] [Fintype Y] [Nonempty Y] [Fintype Cl]
    [Nonempty Cl] (S : Scheme Ω V M W Y C Z) (K L Q : ℕ) (Λ : Lister S K L) (T : Convert V W C Z Cl) (p : ℝ),
    let P := Fintype.card Cl
    let B := ballSize τ
    let m := requests K L P B
    let m' := targets K L P B
    ∀ (μ : Fin m → M) (μ' : Fin m' → M), Injective (Sum.elim μ μ') →
    (∀ v, (S.fmt v).Balanced (0.999 / B) (1.001 / B)) →
    0 < K → K ≤ L → Q ≤ 2 ^ e → 0 < p → m * p ≤ ∑ i, ends Λ T (μ i) → K * L * P / p ^ 2 ≤ (2 : ℝ) ^ b →
    (Q + m * L + m' : ℝ) < 2 ^ lam * success Λ T μ μ'

/-- **Levels.** One round needs 154.6 more bits for ML-DSA-65 at level 192, 59.2 bits for ML-DSA-44 at level 128, and
250.9 bits for ML-DSA-87 at level 256, or 122.9 bits if ML-DSA-87 is held to level 192. The search for 250.9 bits
takes about $2^{255}$ messages with rows of their own, where 64-byte digests collide. Lemma 7 of `proofs/lower-bounds/rounds.md` then gives 249.9. -/
def Levels : Prop := Level 49 100 192 154.6 ∧ Level 39 80 128 59.2 ∧ Level 60 100 256 250.9 ∧ Level 60 100 192 122.9

end LowerBounds.Rounds
