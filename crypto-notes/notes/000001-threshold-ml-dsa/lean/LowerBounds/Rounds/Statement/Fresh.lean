import LowerBounds.Rounds.Statement.Search
/-! # Fresh messages on the whole oracle

`Statement/Search` gives each message a row of its own, and lets a session read that row alone. Here nothing is kept
apart. The set-up, the listers and the session may query any point `(μ, w)` of one oracle. The forgers draw their
messages uniformly from `M`, which stands for the set of 64-byte digests $\mu$. The same bounds hold, less terms for the
chance that a run names a drawn message which nobody gave it. As there, the bits are a fact about a scheme together with
an efficient lister and conversion. The file ends with the search that needs the public key alone. -/
noncomputable section
namespace LowerBounds.Rounds
open Classical Function Finset LowerBounds.Oracle
variable {Ω S V M W Y C Z Cl L O : Type}

/-! ## The omitted query -/

/-- The program as one on the row of `μ`: queries at other rows are answered by `H`. -/
def onRow (μ : M) (H : M → W → Y) : Tree L (M × W) Y O → Tree L W Y O
  | .ret o => .ret o
  | .ask l x k => if x.1 = μ then .ask l x.2 fun y => onRow μ H (k y) else onRow μ H (k (H x.1 x.2))

/-- **Omitted query, on the whole oracle.** The run `P ω μ` holds the set-up, any earlier sessions and the session on `μ`.
Its result names the verifier, the signature and the messages on which sessions were held. It makes at most `Q` queries
and holds at most `Q` sessions, and corrupt parties make at most `q` queries in the row of `μ`. The forger draws a second
message `μ'`, and wins if its output verifies on `μ'` and no session was held on `μ'`. -/
def FreshOmitted : Prop :=
  ∀ (Ω L M W Y C Z O : Type) [Fintype Ω] [Nonempty Ω] [Fintype M] [Nonempty M] [Fintype W] [Fintype Y] [Nonempty Y]
    (fmt : O → Format W Y C Z) (sig : O → Option (Y × Z)) (held : O → List M) (hon : L → Prop)
    (P : Ω → M → Tree L (M × W) Y O) (q Q : ℕ),
    (∀ ω μ H, ((P ω μ).tr H).countP (fun e => ¬hon e.2 ∧ e.1.1 = μ) ≤ q) →
    (∀ ω μ H, ((P ω μ).tr H).length ≤ Q ∧ (held ((P ω μ).run H)).length ≤ Q) →
    pr (fun x : Ω × M × (M → W → Y) =>
      let o := (P x.1 x.2.1).run (uncurry x.2.2)
      ∃ w, (fmt o).Lands (x.2.2 x.2.1) (sig o) w ∧ ∀ l, hon l → ((x.2.1, w), l) ∉ (P x.1 x.2.1).tr (uncurry x.2.2)) ≤
    (∑ t ∈ range (q + 1), pr fun x : M × Ω × M × (M → W → Y) =>
      let (μ', ω, μ, H) := x
      let o := redirect hon (H μ) (H μ') t (onRow μ H (P ω μ))
      μ' ≠ μ ∧ μ' ∉ held o ∧ (fmt o).Valid (H μ') (sig o)) + (2 * Q + 1) / Fintype.card M

/-! ## The birthday search -/

/-- A signing scheme on the whole oracle, as a coalition meets it. The set-up and each session make at most `Q` calls. -/
structure Whole (Ω S V M W Y C Z : Type) (Q : ℕ) where
  /-- All steps before the message, earlier sessions included. They give the joint state, with the coins of later steps. -/
  setup : Ω → Tree Unit (M × W) Y S
  /-- The coalition's part of the joint state. -/
  view : S → V
  fmt : V → Format W Y C Z
  /-- A session on a message, when all parties follow the scheme. -/
  session : S → M → Tree Unit (M × W) Y (Option (Y × Z))
  setup_calls : ∀ ω H, ((setup ω).tr H).length ≤ Q
  session_calls : ∀ s μ H, ((session s μ).tr H).length ≤ Q

namespace Whole
variable {Q K L' : ℕ} {A : Whole Ω S V M W Y C Z Q}

/-- A lister makes at most `L` calls, and names at most `K` points in the row of its message that it has queried. -/
structure Lister (A : Whole Ω S V M W Y C Z Q) (K L : ℕ) where
  prog : V → M → Tree Unit (M × W) Y (List (W × Y))
  calls : ∀ s μ H, ((prog (A.view s) μ).tr H).length ≤ L
  size : ∀ s μ H, ((prog (A.view s) μ).run H).length ≤ K
  queried : ∀ s μ H, ∀ e ∈ (prog (A.view s) μ).run H, ((μ, e.1), ()) ∈ (prog (A.view s) μ).tr H ∧ e.2 = H (μ, e.1)

/-- The forger wins if its signature verifies on a message other than the session's, whose row the set-up never
touched, so that no earlier session was held on it. -/
def Wins (A : Whole Ω S V M W Y C Z Q) (F : Forger V M W Y Z) (ω : Ω) (H : M → W → Y) : Prop :=
  let s := (A.setup ω).run (uncurry H)
  ∃ μ note σ, (F.pick (A.view s)).run (uncurry H) = some (μ, note) ∧ (A.session s μ).run (uncurry H) = some σ ∧
    let out := F.finish (A.view s) note σ
    out.1 ≠ μ ∧ (∀ e ∈ (A.setup ω).tr (uncurry H), e.1.1 ≠ out.1) ∧ (A.fmt (A.view s)).Valid (H out.1) (some out.2)

/-- The chance that a session on a uniform message ends on its list, and its signature moves. -/
def ends [Fintype Ω] [Fintype M] [Fintype W] [Fintype Y] (Λ : A.Lister K L') (T : Convert V W C Z Cl) : ℝ :=
  pr fun x : M × Ω × (M → W → Y) =>
    let (μ, ω, H) := x
    let s := (A.setup ω).run (uncurry H)
    ∃ w, (A.fmt (A.view s)).Lands (H μ) ((A.session s μ).run (uncurry H)) w ∧
      T.Moves (A.fmt (A.view s)) (A.view s) ((A.session s μ).run (uncurry H)) w ∧
      (w, H μ w) ∈ (Λ.prog (A.view s) μ).run (uncurry H)

/-- The birthday forger, with requests `ν (inl i)` and targets `ν (inr u)`. It is the forger of `Statement/Search`. -/
def birthday (Λ : A.Lister K L') (T : Convert V W C Z Cl) {m m' : ℕ} (ν : Fin m ⊕ Fin m' → M) (π : Fin m' → Cl) :
    Forger V M W Y Z where
  Note := M × Y
  pick v :=
    (Tree.all m fun i => Λ.prog v (ν (.inl i))).bind fun lists =>
    (Tree.all m' fun u => .ask () (ν (.inr u), T.target v (π u)) .ret).map fun ys =>
      match (univ.filter fun p : Fin m' ×ₗ Fin m =>
          T.Meets (A.fmt v) v (lists (ofLex p).2) (π (ofLex p).1) (ys (ofLex p).1)).min with
      | (p : Fin m' ×ₗ Fin m) => some (ν (.inl (ofLex p).2), ν (.inr (ofLex p).1), ys (ofLex p).1)
      | ⊤ => none
  finish v note σ := (note.1, note.2, T.conv v ((A.fmt v).chal σ.1, σ.2))

/-- Its chance to win, over uniform messages and classes, the coins and the oracle. -/
def success [Fintype Ω] [Fintype M] [Fintype W] [Fintype Y] [Fintype Cl] (Λ : A.Lister K L') (T : Convert V W C Z Cl)
    (m m' : ℕ) : ℝ :=
  pr fun x : (Fin m ⊕ Fin m' → M) × (Fin m' → Cl) × Ω × (M → W → Y) =>
    A.Wins (birthday Λ T x.1 x.2.1) x.2.2.1 x.2.2.2
end Whole

/-- **Birthday search, on the whole oracle.** The bound of `Birthday` holds with `p` lowered by $(n + 1) Q / \lvert M \rvert$
and the result lowered by $n (n + Q + m L) / \lvert M \rvert$, where $n = m + m'$ counts the drawn messages. -/
def FreshBirthday : Prop :=
  ∀ (Ω S V M W Y C Z Cl : Type) [Fintype Ω] [Nonempty Ω] [Fintype M] [Nonempty M] [Fintype W] [Fintype Y] [Nonempty Y]
    [Fintype Cl] [Nonempty Cl] (Q K L m m' : ℕ) (A : Whole Ω S V M W Y C Z Q) (Λ : A.Lister K L)
    (T : Convert V W C Z Cl) (lo hi : ℝ), 0 ≤ lo → (∀ v, (A.fmt v).Balanced lo hi) → 0 < K → 0 < m →
    m * K * hi ≤ Fintype.card Cl →
    (∀ ν π s H, (((Whole.birthday Λ T (m := m) (m' := m') ν π).pick (A.view s)).tr H).length ≤ m * L + m') ∧
    lo / hi * (1 - (1 - m * K * hi / Fintype.card Cl) ^ m') *
        (Whole.ends Λ T - (m + m' + 1) * Q / Fintype.card M - (m - 1) * K * L * hi / 2) / K -
      (m + m') * (m + m' + Q + m * L) / Fintype.card M ≤ Whole.success Λ T m m'

/-- **The level of ML-DSA-65, on the whole oracle.** With digests of 64 bytes, and at most $2^{100}$ calls each for the
set-up and the session, the birthday forger costs under $2^{192}$ calls for each success unless
$K L P / p^2 \gt 2^{154.6}$. -/
def FreshLevel65 : Prop :=
  ∀ (Ω S V M W Y C Z Cl : Type) [Fintype Ω] [Nonempty Ω] [Fintype M] [Nonempty M] [Fintype W] [Fintype Y] [Nonempty Y]
    [Fintype Cl] [Nonempty Cl] (Q K L : ℕ) (A : Whole Ω S V M W Y C Z Q) (Λ : A.Lister K L) (T : Convert V W C Z Cl)
    (p : ℝ),
    let P := Fintype.card Cl
    let B := ballSize 49
    let m := requests K L P B
    let m' := targets K L P B
    2 ^ 512 ≤ Fintype.card M → (∀ v, (A.fmt v).Balanced (0.999 / B) (1.001 / B)) →
    0 < K → K ≤ L → Q ≤ 2 ^ 100 → 0 < p → p ≤ Whole.ends Λ T → K * L * P / p ^ 2 ≤ (2 : ℝ) ^ (154.6 : ℝ) →
    (2 * Q + m * L + m' : ℝ) < 2 ^ 192 * Whole.success Λ T m m'

/-! ## The search with the public key alone -/

/-- The forger knows a challenge `c` and a response `z` from which the verifier recomputes `w`. (For ML-DSA, any `c` with
$\mathbf{z} = 0$ and no hint.) It hashes `n` messages with `w`, and signs the first whose challenge is `c`. -/
def keyOnly (F : Format W Y C Z) (c : C) (z : Z) (w : W) {n : ℕ} (μ : Fin n → M) :
    Tree Unit (M × W) Y (Option (M × Y × Z)) :=
  (Tree.all n fun i => .ask () (μ i, w) .ret).map fun ys =>
    ((List.finRange n).find? fun i => F.chal (ys i) = c).map fun i => (μ i, ys i, z)

/-- **Key only.** With `n` calls the forger wins with chance at least $1 - (1 - lo)^n$. If the set-up takes `Q` calls, then
$n = 1000 (Q + 1)$ gives a cost of at most $1.01 B$ for each success. That is below $4\Gamma$ when $\Gamma \gt 0.3 B$, the
case that `Cost` leaves out. -/
def KeyOnly : Prop :=
  ∀ (M W Y C Z : Type) [Fintype M] [Fintype W] [Fintype Y] [Nonempty Y] (F : Format W Y C Z) (c : C) (z : Z) (w : W)
    (n : ℕ) (μ : Fin n → M) (lo hi : ℝ), Injective μ → F.commit c z = some w → F.Balanced lo hi →
    let win := pr fun H : M → W → Y =>
      ∃ out, (keyOnly F c z w μ).run (uncurry H) = some out ∧ F.Valid (H out.1) (some out.2)
    (∀ H, ((keyOnly F c z w μ).tr H).length = n) ∧ 1 - (1 - lo) ^ n ≤ win ∧
    ∀ Q B : ℕ, lo = 0.999 / B → n = 1000 * (Q + 1) → 1000 * n ≤ B → (Q + n : ℝ) ≤ 1.01 * B * win

end LowerBounds.Rounds
