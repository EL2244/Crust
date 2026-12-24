import OneRound.Tickets
import OneRound.HashCommit

/-! Theorems 1, 3 and 5 and Corollary 6 of the paper, without proof. Model.lean has every definition under Theorem 3. -/

open scoped Classical
open Finset Fintype

namespace OneRound.Claim

/-- Theorem 3(a): for `f₀ < T ≤ 2 f₀` and two or more passwords, one online attempt passes the optimal bound `1 / |D|`. -/
def lower_bound : Prop :=
  ∀ {X : Type} {Y : X → Type} [Fintype X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)]
    {Server D K : Type} [Fintype Server] [Fintype D] [Fintype K] [Nonempty K]
    (P : Protocol Y Server D K) {q f₀ : ℕ} {π : ℝ}, P.Queries q → 1 ≤ q →
    f₀ < Fintype.card Server → Fintype.card Server ≤ 2 * f₀ → 2 ≤ Fintype.card D →
    (∀ pw, π ≤ Pr (P.Recovers pw)) →
    ∃ M : Finset Server, M.card ≤ f₀ ∧ ∃ A : P.Adversary M, A.Queries (2 ^ 28 * q ^ 3) ∧
      (1 + 1 / 32) / Fintype.card D - (1 - π) - 2 / Fintype.card K ≤ A.advantage

/-- Theorem 3(b): for three or more passwords it also passes the weaker bound `(q_U + 1) / |D|`. -/
def lower_bound_recoveries : Prop :=
  ∀ {X : Type} {Y : X → Type} [Fintype X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)]
    {Server D K : Type} [Fintype Server] [Fintype D] [Fintype K] [Nonempty K]
    (P : Protocol Y Server D K) {q f₀ : ℕ} {π : ℝ}, P.Queries q → 1 ≤ q →
    f₀ < Fintype.card Server → Fintype.card Server ≤ 2 * f₀ → 3 ≤ Fintype.card D →
    (∀ pw, π ≤ Pr (P.Recovers pw)) →
    ∃ M : Finset Server, M.card ≤ f₀ ∧ ∃ A : P.Adversary M, A.Queries (2 ^ 28 * q ^ 3) ∧
      (A.recoveries + 1 + 1 / 32) / Fintype.card D - (1 - π) - 2 / Fintype.card K ≤ A.advantage

namespace Tickets
open OneRound.Tickets

/-- A recovery on the password returns the key if the counts of the servers of `S` are below the cap and some index is
marked at none of them. -/
def correct : Prop :=
  ∀ {X : Type} {Y : X → Type} {Server : Type} [Fintype Server] {W V Key : Type} [AddCommGroup V] [Fintype V]
    [Fintype Key] [Nonempty Key] {T L B : ℕ}, 1 ≤ T →
    ∀ (O : Oracle (Value Y Server W V Key T L)) (pw : W) (r₀) (S : Sets Server T)
      (marks : Server → Finset (Ticket Server T L)) (count : Server → ℕ), (∀ k ∈ S.1, count k < B) →
    ∀ j : Fin L, (∀ k ∈ S.1, (S, j) ∉ marks k) →
    (scheme Y Server W V Key T L B).Recovers O ((setup pw r₀).run O).2 pw () ((setup pw r₀).run O).1
      (.fresh S) (fun _ => none) fun k => ((marks k, count k), ∅)

/-- Theorem 1, first claim. Users type the password under the index `m₀` and another wrong one under each other index. -/
def secure : Prop :=
  ∀ {X : Type} {Y : X → Type} [Fintype X] [∀ x, Fintype (Y x)] {Server : Type} [Fintype Server] {M : Finset Server}
    {C D I : Type} [Fintype C] [Fintype D] [Nonempty D] {W V Key : Type} [Fintype W] [AddCommGroup V] [Fintype V]
    [Fintype Key] [Nonempty Key] {T L B : ℕ} {F : Key → Input Server V T L → Alg Y V} {word : D ↪ W}
    {typed : I → D → W} {qS qH qU : ℕ}, #M < T →
    ∀ m₀ : I, typed m₀ = word → (∀ m m' pw, typed m pw = typed m' pw → m = m') →
    ∀ A : (game B F M C word typed).Adversary, Scheme.Game.Within A qS qH qU →
    ∀ {ε : ℝ}, (∀ real J k, prfAdv F (hybrid F (keys A qS qH qU real) J k) ≤ ε) →
    Scheme.Game.advantage A ≤ (qS / (T - #M) : ℕ) / card D + (2 * qH + qS + 3 * qU) / card V +
      2 * (card Server - #M : ℕ) * ε

/-- The same for `F(σ; x) = H(σ, x)` and an adversary of at most `n` moves: no assumption remains. -/
def secure_hashed : Prop :=
  ∀ {X : Type} {Y : X → Type} [Fintype X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)] {Server : Type} [Fintype Server]
    {M : Finset Server} {C D I : Type} [Fintype C] [Fintype D] [Nonempty D] {W V Key : Type} [Fintype W]
    [AddCommGroup V] [Fintype V] [Fintype Key] [Nonempty Key] {T L B : ℕ} {word : D ↪ W} {typed : I → D → W}
    {qS qH qU : ℕ}, #M < T →
    ∀ m₀ : I, typed m₀ = word → (∀ m m' pw, typed m pw = typed m' pw → m = m') →
    ∀ A : (game (Y := Both Y fun _ : Key × Input Server V T L => V) B hashPRF M C word typed).Adversary,
    Scheme.Game.Within A qS qH qU → ∀ {n : ℕ}, (∀ key st, (A key st).Queries n) →
    Scheme.Game.advantage A ≤ (qS / (T - #M) : ℕ) / card D + (2 * qH + qS + 3 * qU) / card V +
      2 * (card Server - #M : ℕ) * ((1 + (card Server).choose T * L * (2 * T + 1) + n : ℕ) / card Key)

/-- Theorem 1, second claim: whatever users type, honest clients return only the key or `⊥`. -/
def right_key : Prop :=
  ∀ {X : Type} {Y : X → Type} [Fintype X] [∀ x, Fintype (Y x)] {Server : Type} [Fintype Server] {M : Finset Server}
    {C D I : Type} [Fintype C] [Fintype D] {W V Key : Type} [Fintype W] [AddCommGroup V] [Fintype V]
    [Fintype Key] [Nonempty Key] {T L B : ℕ} {F : Key → Input Server V T L → Alg Y V} {word : D ↪ W}
    {typed : I → D → W} {qS qH qU : ℕ}, #M < T →
    ∀ A : (game B F M C word typed).Adversary, Scheme.Game.Within A qS qH qU →
    ∀ real : Bool, Pr (fun ω => (Scheme.Game.result A real ω).2.wrong) ≤ (qH + qU) / card V

end Tickets

namespace Sharing
open OneRound.Sharing

/-- Theorem 5(a): a recovery on the password returns the key if the counts of the servers of `S` are below the cap. -/
def correct : Prop :=
  ∀ {X : Type} {Y : X → Type} {Server : Type} [Fintype Server] {F V Key : Type} [Field F] [Fintype F] [Fintype Key]
    [Nonempty Key] {π : Params Y Server F}, 2 * π.f₀ < π.T → (∀ k, π.point k ≠ 0) →
    ∀ (O : Oracle (Value π V Key)) (pw : F) (r₀ r) (S : Sets Server π.T) (count : Server → ℕ),
    (∀ k ∈ S.1, count k < π.B) →
    (scheme π V Key).Recovers O ((setup π pw r₀).run O).2 pw r ((setup π pw r₀).run O).1
      (.fresh S) (fun _ => none) fun k => (count k, false)

/-- Theorem 5(b): whatever users type, honest clients return only the key or `⊥`. -/
def right_key : Prop :=
  ∀ {X : Type} {Y : X → Type} [Fintype X] [∀ x, Fintype (Y x)] {Server : Type} [Fintype Server] {M : Finset Server}
    {C D I : Type} [Fintype C] [Fintype D] {F V Key : Type} [Field F] [Fintype F] [Fintype V] [Nonempty V]
    [Fintype Key] [Nonempty Key] {π : Params Y Server F} {PRF : Key → Label π → Alg Y F} {word : D ↪ F}
    {typed : I → D → F} {qS qH qU : ℕ}, #M < π.T →
    ∀ A : (game π V PRF M C word typed).Adversary, Scheme.Game.Within A qS qH qU →
    ∀ real : Bool, Pr (fun ω => (Scheme.Game.result A real ω).2.wrong) ≤ (qH + qU) / card V

/-- Theorem 5(c). Under each index users type the password, or always a wrong one. -/
def secure : Prop :=
  ∀ {X : Type} {Y : X → Type} [Fintype X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)] {Server : Type} [Fintype Server]
    {M : Finset Server} {C D I : Type} [Fintype C] [Fintype D] [Nonempty D] {F V Key : Type} [Field F] [Fintype F]
    [Fintype V] [Nonempty V] [Fintype Key] [Nonempty Key] {π : Params Y Server F} {PRF : Key → Label π → Alg Y F}
    {word : D ↪ F} {typed : I → D → F} {qS qH qU : ℕ}, 2 * π.f₀ < π.T → (∀ k, π.point k ≠ 0) →
    ∀ star : Sets Server π.f₀, M ⊆ star.1 → (∀ m, typed m = word ∨ ∀ pw, typed m pw ≠ word pw) → card C ≤ qU →
    ∀ A : (game π V PRF M C word typed).Adversary, Scheme.Game.Within A qS qH qU →
    ∀ {εprf εhide εbind : ℝ}, (∀ J n, prfAdv PRF (hybrid PRF (keys A qS qH qU star) J n) ≤ εprf) →
    (∀ J i, hideAdv π.Com (hider A qS qH qU star J i) ≤ εhide) → 0 ≤ εhide →
    bindAdv π.Com (binder A qS qH qU star) ≤ εbind →
    Scheme.Game.advantage A ≤ (qS / (π.T - #M) : ℕ) / card D + qH / card F + (qH + qU) / card V +
      (1 + (card Server - #M).choose 2 : ℕ) * εprf + π.T * qU * εhide + εbind

/-- Corollary 6: for an adversary of at most `n` moves, Theorem 5(c) holds with `ε_prf = Q / |Key|`,
`ε_hide = Q / |Rand|` and `ε_bind = Q² / (2 |Γ|)`, where `Q = q (n + 1)`. -/
def secure_hashed : Prop :=
  ∀ {X : Type} {Y : X → Type} [Fintype X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)] {Server : Type} [Fintype Server]
    {M : Finset Server} {C D I : Type} [Fintype C] [Fintype D] [Nonempty D] {F V Key Ctx Rand Γ : Type} [Field F]
    [Fintype F] [Fintype V] [Nonempty V] [Fintype Key] [Nonempty Key] [Fintype Ctx] [Fintype Rand] [Inhabited Rand]
    [Fintype Γ] [Nonempty Γ] {T f₀ B : ℕ} {index : Server ↪ ℕ} {point : Server ↪ F}
    {ctx : Sets Server T → Server → Ctx} {word : D ↪ F} {typed : I → D → F} {qS qH qU : ℕ},
    2 * f₀ < T → (∀ k, point k ≠ 0) →
    ∀ star : Sets Server f₀, M ⊆ star.1 → (∀ m, typed m = word ∨ ∀ pw, typed m pw ≠ word pw) → card C ≤ qU →
    ∀ A : (game (Key := Key) (hashed Y Rand Γ Key f₀ B index point ctx) V domainPRF M C word typed).Adversary,
    Scheme.Game.Within A qS qH qU → ∀ {n : ℕ}, (∀ key st, (A key st).Queries n) →
    let q := 2 + T * ((card Server - 1).choose f₀ + T + 1)
    let Q : ℝ := (q * (n + 1) : ℕ)
    Scheme.Game.advantage A ≤ (qS / (T - #M) : ℕ) / card D + qH / card F + (qH + qU) / card V +
      (1 + (card Server - #M).choose 2 : ℕ) * (Q / card Key) + T * qU * (Q / card Rand) + Q ^ 2 / (2 * card Γ)

end Sharing

end OneRound.Claim
