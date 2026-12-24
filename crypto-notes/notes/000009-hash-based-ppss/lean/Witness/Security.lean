import Challenge
import OneRound.Coins

/-! Challenge.lean's statements on the two protocols, instantiated at concrete parameters, including the edges of
their hypotheses. The thresholds in the bounds on the advantage differ from the constants of these bounds. -/

open scoped Classical
open Finset Fintype

namespace OneRound.Witness

variable {X : Type} {Y : X → Type} [Fintype X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)] {Server : Type}
  [Fintype Server] {M : Finset Server} {C D I : Type} [Fintype C] [Fintype D] [Nonempty D] {V Key : Type} [Fintype V]
  [Fintype Key] [Nonempty Key]

/-! Two rounds: correctness for sets of one and of three servers; the bounds for 5 of 7 and 5 of 5, with four tickets a set. -/
namespace Tickets
open OneRound.Tickets

variable {W : Type} [Fintype W] [AddCommGroup V] {B : ℕ} {word : D ↪ W} {typed : I → D → W}

omit [Fintype X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)] [Fintype W] in
/-- One answer left and all tickets but one marked, also for sets of one server. -/
theorem correct (h : Claim.Tickets.correct) {T} (hT : T = 1 ∨ T = 3) (O : Oracle (Value Y Server W V Key T 5)) (pw : W) (r₀)
    (S : Sets Server T) :
    (scheme Y Server W V Key T 5 4).Recovers O ((setup pw r₀).run O).2 pw () ((setup pw r₀).run O).1 (.fresh S)
      (fun _ => none) fun k => (if k ∈ S.1 then ({(S, 2)}ᶜ, 3) else (univ, 4), ∅) := by
  have := h (B := 4) (by omega) O pw r₀ S (fun k => if k ∈ S.1 then {(S, 2)}ᶜ else univ) (fun k => if k ∈ S.1 then 3 else 4)
    (fun k hk => by simp [hk]) 2 fun k hk => by simp [hk]
  convert this using 3
  split <;> rfl

omit [∀ x, Nonempty (Y x)] in
theorem secure (h : Claim.Tickets.secure) (hD : card D = 100) (hV : card V = 1000)
    {F : Key → Input Server V 5 4 → Alg Y V} (m₀ : I) (right : typed m₀ = word)
    (new : ∀ m m' pw, typed m pw = typed m' pw → m = m') (A : (game B F M C word typed).Adversary)
    (hA : Scheme.Game.Within A 11 13 17) (prf : ∀ real J k, prfAdv F (hybrid F (keys A 11 13 17 real) J k) ≤ 1 / 500) :
    (card Server = 7 → #M = 0 → Scheme.Game.advantage A ≤ 2 / 100 + 88 / 1000 + 14 / 500) ∧
      (card Server = 7 → #M = 4 → Scheme.Game.advantage A ≤ 11 / 100 + 88 / 1000 + 6 / 500) ∧
      (card Server = 5 → #M = 1 → Scheme.Game.advantage A ≤ 2 / 100 + 88 / 1000 + 8 / 500) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro hN hM <;> refine (h (by omega) m₀ right new A hA prf).trans ?_ <;> norm_num [hN, hM, hD, hV]

theorem secure_hashed (h : Claim.Tickets.secure_hashed) (hD : card D = 100) (hV : card V = 1000)
    (hK : card Key = 10 ^ 6) (m₀ : I) (right : typed m₀ = word) (new : ∀ m m' pw, typed m pw = typed m' pw → m = m')
    (A : (game (Y := Both Y fun _ : Key × Input Server V 5 4 => V) B hashPRF M C word typed).Adversary)
    (hA : Scheme.Game.Within A 11 13 17) (moves : ∀ key st, (A key st).Queries 74) :
    (card Server = 7 → #M = 0 → Scheme.Game.advantage A ≤ 2 / 100 + 88 / 1000 + 14 * 999 / 10 ^ 6) ∧
      (card Server = 7 → #M = 4 → Scheme.Game.advantage A ≤ 11 / 100 + 88 / 1000 + 6 * 999 / 10 ^ 6) ∧
      (card Server = 5 → #M = 1 → Scheme.Game.advantage A ≤ 2 / 100 + 88 / 1000 + 8 * 119 / 10 ^ 6) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro hN hM <;> refine (h (by omega) m₀ right new A hA moves).trans ?_ <;>
    norm_num [hN, hM, hD, hV, hK, Nat.choose]

omit [∀ x, Nonempty (Y x)] [Nonempty D] in
theorem right_key (h : Claim.Tickets.right_key) (hV : card V = 1000) (hM : #M = 4)
    {F : Key → Input Server V 5 4 → Alg Y V} (A : (game B F M C word typed).Adversary)
    (hA : Scheme.Game.Within A 11 13 17) (real) : Pr (fun ω => (Scheme.Game.result A real ω).2.wrong) ≤ 30 / 1000 :=
  (h (by omega) A hA real).trans (by norm_num [hV])

omit [∀ x, Nonempty (Y x)] in
/-- Both bounds for an adversary with coins, if the hypotheses hold for each value of the coins. -/
theorem coins (h : Claim.Tickets.secure) (h' : Claim.Tickets.right_key) (hN : card Server = 7) (hM : #M = 4)
    (hD : card D = 100) (hV : card V = 1000) {F : Key → Input Server V 5 4 → Alg Y V} (m₀ : I) (right : typed m₀ = word)
    (new : ∀ m m' pw, typed m pw = typed m' pw → m = m') {R : Type} [Fintype R] [Nonempty R]
    (A : R → (game B F M C word typed).Adversary) (hA : ∀ r, Scheme.Game.Within (A r) 11 13 17)
    (prf : ∀ r real J k, prfAdv F (hybrid F (keys (A r) 11 13 17 real) J k) ≤ 1 / 500) :
    let run (real) (x : R × (game B F M C word typed).Ω × (game B F M C word typed).Draw) :=
      Scheme.Game.result (A x.1) real x.2
    |Pr (fun x => (run true x).1 = true) - Pr fun x => (run false x).1 = true| ≤ 11 / 100 + 88 / 1000 + 6 / 500 ∧
      ∀ real, Pr (fun x => (run real x).2.wrong) ≤ 30 / 1000 :=
  ⟨(Scheme.Game.advantage_coins A).trans (expect_le univ_nonempty fun r _ =>
      (secure h hD hV m₀ right new (A r) (hA r) (prf r)).2.1 hN hM),
    fun real => (Scheme.Game.wrong_coins A real).trans_le (expect_le univ_nonempty fun r _ =>
      right_key h' hV hM (A r) (hA r) real)⟩

end Tickets

/-! One round: 7 of 9 and 7 of 7 servers, `f₀ = 3` or `f₀ = 1`, 17 honest clients. -/
namespace Sharing
open OneRound.Sharing

variable {F Ctx : Type} [Field F] [Fintype F] {B : ℕ} {index : Server ↪ ℕ} {point : Server ↪ F}
  {ctx : Sets Server 7 → Server → Ctx} {word : D ↪ F} {typed : I → D → F}

section
variable {Com : Commitment Y Ctx F} {f : ℕ}

local notation "π₇" B => Params.mk 7 f B index point Ctx Com ctx

omit [Fintype X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)] [Fintype V] in
/-- One answer left. -/
theorem correct (h : Claim.Sharing.correct) (hf : f = 1 ∨ f = 3) (nonzero : ∀ k, point k ≠ 0) (O : Oracle (Value (π₇ 4) V Key)) (pw : F) (r₀ r)
    (S : Sets Server 7) :
    (scheme (π₇ 4) V Key).Recovers O ((setup (π₇ 4) pw r₀).run O).2 pw r ((setup (π₇ 4) pw r₀).run O).1 (.fresh S)
      (fun _ => none) fun k => (if k ∈ S.1 then 3 else 4, false) :=
  h (π := π₇ 4) (show 2 * f < 7 by omega) nonzero O pw r₀ r S _ fun k hk => by simp [hk]

variable [Nonempty V]

omit [∀ x, Nonempty (Y x)] [Nonempty D] in
theorem right_key (h : Claim.Sharing.right_key) (hV : card V = 1000) (hM : #M = 6) {PRF : Key → Label (π₇ B) → Alg Y F}
    (A : (game (π₇ B) V PRF M C word typed).Adversary) (hA : Scheme.Game.Within A 11 13 17) (real) :
    Pr (fun ω => (Scheme.Game.result A real ω).2.wrong) ≤ 30 / 1000 :=
  (h (π := π₇ B) (by simp [hM]) A hA real).trans (by norm_num [hV])

theorem secure (h : Claim.Sharing.secure) (hf : f = 1 ∨ f = 3) (hD : card D = 100) (hF : card F = 101)
    (hV : card V = 1000) {PRF : Key → Label (π₇ B) → Alg Y F} (nonzero : ∀ k, point k ≠ 0) (star : Sets Server f)
    (sub : M ⊆ star.1) (hC : card C = 17)
    (typo : ∀ m, typed m = word ∨ ∀ pw, typed m pw ≠ word pw) (A : (game (π₇ B) V PRF M C word typed).Adversary)
    (hA : Scheme.Game.Within A 11 13 17) {ε : ℝ} (pos : 0 ≤ ε)
    (prf : ∀ J n, prfAdv PRF (hybrid PRF (keys A 11 13 17 star) J n) ≤ 1 / 500)
    (hide : ∀ J i, hideAdv Com (hider A 11 13 17 star J i) ≤ ε) (bind : bindAdv Com (binder A 11 13 17 star) ≤ 1 / 70) :
    (card Server = 9 → #M = 0 → Scheme.Game.advantage A ≤ 1 / 100 + 13 / 101 + 30 / 1000 + 37 / 500 + 119 * ε + 1 / 70) ∧
      (card Server = 9 → #M = 3 → Scheme.Game.advantage A ≤ 2 / 100 + 13 / 101 + 30 / 1000 + 16 / 500 + 119 * ε + 1 / 70) ∧
      (card Server = 7 → #M = 1 → Scheme.Game.advantage A ≤ 1 / 100 + 13 / 101 + 30 / 1000 + 16 / 500 + 119 * ε + 1 / 70) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro hN hM <;>
    refine (h (π := π₇ B) (show 2 * f < 7 by omega) nonzero star sub typo hC.le A hA prf hide pos bind).trans ?_ <;>
    norm_num [hN, hM, hD, hF, hV, Nat.choose]

end

theorem secure_hashed (h : Claim.Sharing.secure_hashed) [Nonempty V] {Rand Γ : Type}
    [Fintype Ctx] [Fintype Rand] [Inhabited Rand] [Fintype Γ] [Nonempty Γ] (hD : card D = 100) (hF : card F = 101)
    (hV : card V = 1000) (hK : card Key = 10 ^ 8) (hR : card Rand = 10 ^ 9) (hΓ : card Γ = 10 ^ 11)
    (nonzero : ∀ k, point k ≠ 0) (star : Sets Server 3) (sub : M ⊆ star.1) (hC : card C = 17)
    (typo : ∀ m, typed m = word ∨ ∀ pw, typed m pw ≠ word pw)
    (A : (game (Key := Key) (hashed Y Rand Γ Key 3 B index point ctx) V domainPRF M C word typed).Adversary)
    (hA : Scheme.Game.Within A 11 13 17) (moves : ∀ key st, (A key st).Queries 49) :
    (card Server = 9 → #M = 0 → Scheme.Game.advantage A ≤ 1 / 100 + 13 / 101 + 30 / 1000 +
        37 * 22500 / 10 ^ 8 + 119 * 22500 / 10 ^ 9 + 22500 ^ 2 / (2 * 10 ^ 11)) ∧
      (card Server = 9 → #M = 3 → Scheme.Game.advantage A ≤ 2 / 100 + 13 / 101 + 30 / 1000 +
        16 * 22500 / 10 ^ 8 + 119 * 22500 / 10 ^ 9 + 22500 ^ 2 / (2 * 10 ^ 11)) ∧
      (card Server = 7 → #M = 1 → Scheme.Game.advantage A ≤ 1 / 100 + 13 / 101 + 30 / 1000 +
        16 * 9900 / 10 ^ 8 + 119 * 9900 / 10 ^ 9 + 9900 ^ 2 / (2 * 10 ^ 11)) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro hN hM <;> refine (h (by norm_num) nonzero star sub typo hC.le A hA moves).trans ?_ <;>
    norm_num [hN, hM, hD, hF, hV, hK, hR, hΓ, Nat.choose]

/-- The same with `f₀ = 1`. -/
theorem secure_hashed_one (h : Claim.Sharing.secure_hashed) [Nonempty V] {Rand Γ : Type}
    [Fintype Ctx] [Fintype Rand] [Inhabited Rand] [Fintype Γ] [Nonempty Γ] (hD : card D = 100) (hF : card F = 101)
    (hV : card V = 1000) (hK : card Key = 10 ^ 8) (hR : card Rand = 10 ^ 9) (hΓ : card Γ = 10 ^ 11)
    (nonzero : ∀ k, point k ≠ 0) (star : Sets Server 1) (sub : M ⊆ star.1) (hC : card C = 17)
    (typo : ∀ m, typed m = word ∨ ∀ pw, typed m pw ≠ word pw)
    (A : (game (Key := Key) (hashed Y Rand Γ Key 1 B index point ctx) V domainPRF M C word typed).Adversary)
    (hA : Scheme.Game.Within A 11 13 17) (moves : ∀ key st, (A key st).Queries 49) (hN : card Server = 9) (hM : #M = 1) :
    Scheme.Game.advantage A ≤ 1 / 100 + 13 / 101 + 30 / 1000 +
      29 * 5700 / 10 ^ 8 + 119 * 5700 / 10 ^ 9 + 5700 ^ 2 / (2 * 10 ^ 11) :=
  (h (by norm_num) nonzero star sub typo hC.le A hA moves).trans (by norm_num [hN, hM, hD, hF, hV, hK, hR, hΓ, Nat.choose])

end Sharing

end OneRound.Witness
