import OneRound.TicketsProof
import OneRound.TicketsKey
import OneRound.SharingSteps4
import OneRound.Hashed
import OneRound.Correct

/-! Correctness and security of the two protocols in the full game (Theorems 1 and 5). -/

open scoped BigOperators Classical
open Finset Fintype

namespace OneRound

variable {X : Type} {Y : X → Type} [Fintype X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)]
  {Server : Type} [Fintype Server] {M : Finset Server} {C D I : Type} [Fintype C] [Fintype D] [Nonempty D]

namespace Tickets

variable {W V Key : Type} [Fintype W] [AddCommGroup V] [Fintype V] [Fintype Key] [Nonempty Key] {T L B : ℕ}
  {F : Key → Input Server V T L → Alg Y V} {word : D ↪ W} {typed : I → D → W} {qS qH qU : ℕ}

omit [Fintype X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)] [Fintype W] in
/-- A recovery on the password returns the key if the counts of the servers of `S` are below the cap and some index is
marked at none of them. -/
theorem correct (hT : 1 ≤ T) (O : Oracle (Value Y Server W V Key T L)) (pw : W) (r₀) (S : Sets Server T)
    (marks : Server → Finset (Ticket Server T L)) (count : Server → ℕ) (low : ∀ k ∈ S.1, count k < B) (j : Fin L)
    (free : ∀ k ∈ S.1, (S, j) ∉ marks k) :
    (scheme Y Server W V Key T L B).Recovers O ((setup pw r₀).run O).2 pw () ((setup pw r₀).run O).1
      (.fresh S) (fun _ => none) fun k => ((marks k, count k), ∅) :=
  recovers O pw hT r₀ S marks count low j free

omit [∀ x, Nonempty (Y x)] in
/-- Theorem 1, first claim. Users type the password under the index `m₀` and another wrong one under each other index. -/
theorem secure (hM : #M < T) (m₀ : I) (right : typed m₀ = word) (new : ∀ m m' pw, typed m pw = typed m' pw → m = m')
    (A : (game B F M C word typed).Adversary) (hA : Scheme.Game.Within A qS qH qU) {ε : ℝ}
    (prf : ∀ real J k, prfAdv F (hybrid F (keys A qS qH qU real) J k) ≤ ε) :
    Scheme.Game.advantage A ≤ (qS / (T - #M) : ℕ) / card D + (2 * qH + qS + 3 * qU) / card V +
      2 * (card Server - #M : ℕ) * ε :=
  advantage_le A hM new m₀ right hA prf

/-- The same for `F(σ; x) = H(σ, x)` and an adversary of at most `n` moves: no assumption remains. -/
theorem secure_hashed (hM : #M < T) (m₀ : I) (right : typed m₀ = word)
    (new : ∀ m m' pw, typed m pw = typed m' pw → m = m')
    (A : (game (Y := Both Y fun _ : Key × Input Server V T L => V) B hashPRF M C word typed).Adversary)
    (hA : Scheme.Game.Within A qS qH qU) {n : ℕ} (moves : ∀ key st, (A key st).Queries n) :
    Scheme.Game.advantage A ≤ (qS / (T - #M) : ℕ) / card D + (2 * qH + qS + 3 * qU) / card V +
      2 * (card Server - #M : ℕ) * ((1 + (card Server).choose T * L * (2 * T + 1) + n : ℕ) / card Key) :=
  secure hM m₀ right new A hA fun real J k => prfAdv_hashPRF _ <|
    .hybrid (F := hashPRF) (fun _ _ _ => trivial) (queries_keys (F := hashPRF) (fun _ _ _ => trivial) A moves qS qH qU real) J k

/-- For 3 servers with one corrupt, `T = 2`, ten tickets for each set, values of 128 bits and `2⁶⁴` moves, the terms after the
first add up to less than `2⁻⁶⁰`. -/
theorem secure_hashed_example (three : card Server = 3) (one : #M = 1) (hV : card V = 2 ^ 128) (hK : card Key = 2 ^ 128)
    (m₀ : I) (right : typed m₀ = word) (new : ∀ m m' pw, typed m pw = typed m' pw → m = m')
    (A : (game (Y := Both Y fun _ : Key × Input Server V 2 10 => V) B hashPRF M C word typed).Adversary)
    (few : qS ≤ 2 ^ 64) (hA : Scheme.Game.Within A qS (2 ^ 64) (2 ^ 64)) (moves : ∀ key st, (A key st).Queries (2 ^ 64)) :
    Scheme.Game.advantage A ≤ qS / card D + 1 / 2 ^ 60 := by
  have := secure_hashed (by omega) m₀ right new A hA moves
  have few : (qS : ℝ) ≤ 2 ^ 64 := by exact_mod_cast few
  simp only [three, one, hV, hK] at this
  norm_num [Nat.choose] at this ⊢
  linarith

omit [∀ x, Nonempty (Y x)] [Nonempty D] in
/-- Theorem 1, second claim: whatever users type, honest clients return only the key or `⊥`. -/
theorem right_key (hM : #M < T) (A : (game B F M C word typed).Adversary) (hA : Scheme.Game.Within A qS qH qU)
    (real : Bool) : Pr (fun ω => (Scheme.Game.result A real ω).2.wrong) ≤ (qH + qU) / card V :=
  Pr_wrong hM A hA real

omit [∀ x, Nonempty (Y x)] [Nonempty D] in
/-- The cap bounds the answers. -/
theorem capped (A : (game B F M C word typed).Adversary) (real ω) :
    (Scheme.Game.result A real ω).2.answers ≤ B * (card Server - #M) :=
  Scheme.Game.answers_le (P := scheme Y Server W V Key T L B) Prod.snd B rfl (fun O k st a b req => by
    cases req with
    | salt S j =>
      have : ((serve B k st a b (.salt S j)).run O).2.1.2 = a.2 := by simp only [serve]; (repeat' split) <;> simp
      simp [this]
    | digest z d => simp only [serve]; split_ifs <;> simp_all) A real ω

end Tickets

namespace Sharing

variable {F V Key : Type} [Field F] [Fintype F] [Fintype V] [Nonempty V] [Fintype Key] [Nonempty Key]
  {π : Params Y Server F} {PRF : Key → Label π → Alg Y F} {word : D ↪ F} {typed : I → D → F} {qS qH qU : ℕ}

omit [Fintype X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)] [Fintype V] [Nonempty V] in
/-- Theorem 5(a): a recovery on the password returns the key if the counts of the servers of `S` are below the cap. -/
theorem correct (high : 2 * π.f₀ < π.T) (nonzero : ∀ k, π.point k ≠ 0) (O : Oracle (Value π V Key)) (pw : F) (r₀ r)
    (S : Sets Server π.T) (count : Server → ℕ) (low : ∀ k ∈ S.1, count k < π.B) :
    (scheme π V Key).Recovers O ((setup π pw r₀).run O).2 pw r ((setup π pw r₀).run O).1
      (.fresh S) (fun _ => none) fun k => (count k, false) :=
  recovers high nonzero O pw r₀ r S count low

omit [∀ x, Nonempty (Y x)] [Nonempty D] in
/-- Theorem 5(b): whatever users type, honest clients return only the key or `⊥`. -/
theorem right_key (hM : #M < π.T) (A : (game π V PRF M C word typed).Adversary)
    (hA : Scheme.Game.Within A qS qH qU) (real : Bool) :
    Pr (fun ω => (Scheme.Game.result A real ω).2.wrong) ≤ (qH + qU) / card V :=
  Pr_wrong hM A hA real

/-- Theorem 5(c). Under each index users type the password, or always a wrong one. -/
theorem secure (high : 2 * π.f₀ < π.T) (nonzero : ∀ k, π.point k ≠ 0) (star : Sets Server π.f₀) (hM : M ⊆ star.1)
    (typo : ∀ m, typed m = word ∨ ∀ pw, typed m pw ≠ word pw) (hC : card C ≤ qU)
    (A : (game π V PRF M C word typed).Adversary) (hA : Scheme.Game.Within A qS qH qU) {εprf εhide εbind : ℝ}
    (prf : ∀ J n, prfAdv PRF (hybrid PRF (keys A qS qH qU star) J n) ≤ εprf)
    (hide : ∀ J i, hideAdv π.Com (hider A qS qH qU star J i) ≤ εhide) (pos : 0 ≤ εhide)
    (bind : bindAdv π.Com (binder A qS qH qU star) ≤ εbind) :
    Scheme.Game.advantage A ≤ (qS / (π.T - #M) : ℕ) / card D + qH / card F + (qH + qU) / card V +
      (1 + (card Server - #M).choose 2 : ℕ) * εprf + π.T * qU * εhide + εbind :=
  advantage_le_sum high nonzero star hM typo hC A hA prf hide pos bind

omit [∀ x, Nonempty (Y x)] [Nonempty D] [Nonempty V] in
/-- The cap bounds the answers. -/
theorem capped (A : (game π V PRF M C word typed).Adversary) (real ω) :
    (Scheme.Game.result A real ω).2.answers ≤ π.B * (card Server - #M) :=
  Scheme.Game.answers_le (P := scheme π V Key) id π.B rfl (fun O k st a b req => by
    simp only [run_serve]
    split_ifs with h <;> simp_all [Passes]
    exact fun _ => h.choose_spec.2.1.2.2) A real ω

end Sharing

end OneRound
