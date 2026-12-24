import Quantum.Extract.Statement.Front
import Common.Tools.Coupled

/-! # Two tools on compressed databases

`Rarely` bounds an event that needs a bad database of digests or an unlucky challenge. The digests come from the compressed oracle of
`Quantum/Extract`, and the challenges from a second, true random oracle. Whether a challenge is unlucky may depend on the whole database,
as on a hash tree below the root that the challenge names. Neither notion needs to be monotone in the database. The term for challenges
has the depth, and the term for digests has none.

One use covers one round of a Fiat-Shamir argument, since an unlucky value may not depend on another challenge. An argument with several rounds uses
`Rarely` once for each challenge, with the earlier ones fixed in the host, and pays the term for digests each time. The bound is on the simulated game,
and the step to that game has a price of its own with no depth (`Quantum/Extract`). At `2¹²⁸` queries the bound is void for digests of 48 bytes, and the
term for digests is small at 57 and 64 bytes (`DigestSizes`). The bound has content only if `d q ε` is small too, since the term for challenges is near `2 π² d q ε`.
Glaze at 192 bits has digests of 48 bytes and `ε = 2⁻¹⁹⁸` in its last round. There this term is at least `1/4` at `d q = 2¹⁹²`, for digests of any length. The figures
are for one use, and Glaze makes four.

`Follows` carries a coupling of two fronts, one message at a time, to the two simulated games.

Neither tool is a claim on Glaze. `Quantum/Statement/Argument` and `Quantum/Statement/Pool` hold the claims that they are made for. -/
noncomputable section
namespace Glaze.Game.Quantum.Databases
open Classical Common Function _root_.Quantum _root_.Quantum.Extract
open scoped ENNReal
variable {C T Q X Y W α β β' : Type} {R : Q → Type} {S : Regs}

/-! ## Bad databases and unlucky challenges -/
/-- A player whose other calls hold the calls of a second oracle, from `X` to `W`. -/
abbrev Twofold (S : Regs) (C T Y X W : Type) (R : Q → Type) := Player S C T Y (Two R fun _ : X => W)
/-- The same player, which also returns its extractions and its classical queries of both oracles. -/
def noted : Twofold S C T Y X W R α → List (T × Option C) → List (C × Y) → List (X × W) →
    Twofold S C T Y X W R (α × List (T × Option C) × List (C × Y) × List (X × W))
  | .ret a, E, H, G => .ret (a, E, H, G)
  | .draw p k, E, H, G => .draw p fun b => noted (k b) E H G
  | .ask (.extract t) k, E, H, G => .ask (.extract t) fun c => noted (k c) ((t, c) :: E) H G
  | .ask (.hash c) k, E, H, G => .ask (.hash c) fun y => noted (k y) E ((c, y) :: H) G
  | .ask (.other (.inl x)) k, E, H, G => .ask (.other (.inl x)) fun r => noted (k r) E H G
  | .ask (.other (.inr x)) k, E, H, G => .ask (.other (.inr x)) fun w => noted (k w) E H ((x, w) :: G)
  | .act m op k, E, H, G => .act m op fun i => noted (k i) E H G
  | .layer l f k, E, H, G => .layer l f (noted k E H G)
variable [Fintype C] [LinearOrder C] [Fintype Y] [Inhabited Y] [Fintype W] [Inhabited W]
/-- `B E D` says that the database `D` is bad after the extractions `E`, and `U x w D` that the value `w` at `x` is unlucky for `D`. An extraction
makes no database bad. Unlucky values have a share of at most `ε`. A new entry of a database with at most `n` entries changes neither `B` nor
`U` at `k` given points, outside a share `ρ` of its values. -/
structure Graded (mark : C → Y → T) (B : List (T × Option C) → DB C Y → Prop) (U : X → W → DB C Y → Prop) (n k l : ℕ) (ρ ε : ℝ) : Prop where
  signs : 0 ≤ ρ ∧ 0 ≤ ε
  start : ¬ B [] fun _ => none
  found : ∀ τ E D, B ((τ, first mark τ D) :: E) D → B E D
  rare : ∀ x D, Textbook.pr (unif W) (U x · D) ≤ ε
  slow : ∀ E c (D : DB C Y) (N : Finset X), E.length ≤ l → D c = none → (Finset.univ.filter fun c => D c ≠ none).card ≤ n → N.card ≤ k →
    ∃ P : Y → Prop, Textbook.pr (unif Y) P ≤ ρ ∧ ∀ y, ¬ P y →
      (B E (update D c (some y)) ↔ B E D) ∧ ∀ x ∈ N, ∀ w, (U x w (update D c (some y)) ↔ U x w D)
/-- The player has `q` slots in `d` layers, `h₁` classical queries of digests, `h₂` of challenges and `l` extractions. A bad result implies, for each
database that holds the classical queries, that it is bad or that a challenge which was read classically is unlucky. In the second bound
these reads count once and not in squares. -/
def Rarely : Prop := ∀ (C T Q X Y W α σ : Type) (R : Q → Type) (S : Regs) [Fintype C] [LinearOrder C] [Fintype Y] [Inhabited Y] [Countable X]
  [Fintype W] [Inhabited W] (mark : C → Y → T) (t : Twofold S C T Y X W R α) ψ (o : Q → Bool) (q d h₁ h₂ l : ℕ) B U (ρ ε : ℝ)
  (host : (x : Q) → σ → PMF (R x × σ)) s (bad : α → Prop), let m := Sum.elim o fun _ : X => true
  mass ψ = 1 → Fits m 1 q d h₁ l t → t.Caps (· matches .other (.inr _)) (Slot m 1) q d h₂ → Still o host →
  Graded mark B U (q + h₁) (q + h₂) l ρ ε →
  Ends (fun r => bad r.1 → (∀ g ∈ r.2.2.2, ∀ g' ∈ r.2.2.2, g.1 = g'.1 → g.2 = g'.2) → ∀ D, (∀ v ∈ r.2.2.1, D v.1 = some v.2) →
    B r.2.1 D ∨ ∃ g ∈ r.2.2.2, U g.1 g.2 D) (noted t [] [] []) →
  let p := chance host s (fun r => bad r.1) (aside (fun _ : X => unif W) (simulated mark t ψ))
  let x := Real.pi * √(d * q * ε) + 6 * (q + h₁) * √ρ
  p ≤ (x + 3 * h₂ * √ε) ^ 2 ∧ p ≤ (√2 * x + √(5 * h₂ * ε)) ^ 2
/-- **The two terms in numbers.** A new digest can meet one of `s` entries, so a notion that holds collisions has `ρ` of at least `s` over the number of digests. The
clauses allow six times that, as hash trees ask. With 48 bytes both bounds pass 1 from `2¹²⁸` queries on, at each depth. The next clauses give the term for digests in the second bound: at `2¹²⁸` queries of
both kinds together for 57 and 64 bytes, and at `2⁹⁶` for 48 bytes. The last give the term for challenges at `d q = 2¹⁹²`, for `ε = 2⁻¹⁹⁸` and `ε = 2⁻²²⁸`. -/
def DigestSizes : Prop :=
  (∀ (q d h₁ h₂ : ℕ) (ρ ε : ℝ), 2 ^ 128 ≤ q → q / 2 ^ 384 ≤ ρ → let x := Real.pi * √(d * q * ε) + 6 * (q + h₁) * √ρ
    1 ≤ (x + 3 * h₂ * √ε) ^ 2 ∧ 1 ≤ (√2 * x + √(5 * h₂ * ε)) ^ 2) ∧
  (∀ s ρ : ℝ, 0 ≤ s → let t := (√2 * (6 * s * √ρ)) ^ 2
    (s ≤ 2 ^ 128 → (ρ ≤ 6 * s / 2 ^ 456 → t ≤ 1 / 2 ^ 63) ∧ (ρ ≤ 6 * s / 2 ^ 512 → t ≤ 1 / 2 ^ 119)) ∧
    (s ≤ 2 ^ 96 → ρ ≤ 6 * s / 2 ^ 384 → t ≤ 1 / 2 ^ 87)) ∧
  let u (ε : ℝ) := (√2 * (Real.pi * √(2 ^ 192 * ε))) ^ 2
  1 / 4 ≤ u (1 / 2 ^ 198) ∧ u (1 / 2 ^ 198) ≤ 1 / 3 ∧ u (1 / 2 ^ 228) ≤ 1 / 2 ^ 31

/-! ## Two fronts, one message at a time -/
/-- Under each host of their calls, the two programs are coupled up to the error `δ`. Results meet `Out`, or they meet `Rel` and the host ends
in one state. Since all hosts count, `δ` comes from the draws of the programs alone, and errors on values of oracles go by `Out`. -/
def Linked {P : Type} {RP : P → Type} (Out Rel : β → β' → Prop) (δ : ℝ≥0∞) (p : Prog P RP β) (p' : Prog P RP β') : Prop :=
  ∀ (τ : Type) (g : (y : P) → τ → PMF (RP y × τ)) u,
    Coupled (fun r r' => Out r.1 r'.1 ∨ Rel r.1 r'.1 ∧ r.2 = r'.2) 1 δ (lawWith g p u) (lawWith g p' u)
/-- Each result that the program can give, under any host, meets `E`. -/
def Surely {P : Type} {RP : P → Type} (E : β → Prop) (p : Prog P RP β) : Prop :=
  ∀ (τ : Type) (g : (y : P) → τ → PMF (RP y × τ)) u, ∀ r ∈ (lawWith g p u).support, E r.1
/-- Two fronts serve one adversary, which sends at most `N` messages on each branch, dead ones too. On related states they answer an oracle call by one
routine, and a message by linked code. From a lost state the first front never gives `E`, and from a won state the second always gives `E'`.
Then `E` is at most `(N + 1) δ` more likely in the first simulated game than `E'` in the second. -/
def Follows : Prop := ∀ (P Q C T Y α β β' σ : Type) (RP : P → Type) (R : Q → Type) [Fintype C] [LinearOrder C] [Fintype Y] [Inhabited Y]
  (mark : C → Y → T) (F : Front RP α C T Y R β) (F' : Front RP α C T Y R β') (A : Attacker Unit P RP α) a o (k q d h N : ℕ) (δ : ℝ≥0∞)
  (host : (x : Q) → σ → PMF (R x × σ)) s (E : β → Prop) (E' : β' → Prop) (Rel : F.σ → F'.σ → Prop) (Lost : F.σ → Prop) (Won : F'.σ → Prop),
  A.Caps a 1 q d h → Law.Calls (!a ·) (A.tree ()).skel N → F.Answers a o k → F'.Answers a o k → Still o host → δ ≠ ⊤ →
  Rel F.start F'.start → (∀ x s s', a x → Rel s s' → Prod.fst <$> F.host x s = Prod.fst <$> F'.host x s') →
  (∀ x s s', ¬ a x → Rel s s' → Linked (fun r r' => Lost r.2 ∨ Won r'.2) (fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2) δ (F.host x s) (F'.host x s')) →
  (∀ r s s', Rel s s' → Linked (fun b b' => E b → E' b') (fun _ _ => False) δ (F.last r s) (F'.last r s')) →
  (∀ s, Lost s → (∀ x, Surely (Lost ·.2) (F.host x s)) ∧ ∀ r, Surely (¬ E ·) (F.last r s)) →
  (∀ s', Won s' → (∀ x, Surely (Won ·.2) (F'.host x s')) ∧ ∀ r, Surely E' (F'.last r s')) →
  chance host s (fun r => E r.1) (simulated mark (F.player A ()) A.start) ≤
    chance host s (fun r => E' r.1) (simulated mark (F'.player A ()) A.start) + (N + 1) * δ.toReal

end Glaze.Game.Quantum.Databases
