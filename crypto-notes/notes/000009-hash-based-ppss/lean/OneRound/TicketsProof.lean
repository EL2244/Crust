import OneRound.TicketsProofBets

/-! Theorem 1, first claim. -/

open scoped BigOperators Classical
open Finset

set_option linter.unusedSectionVars false

namespace OneRound.Tickets

variable {X : Type} {Y : X → Type} [Fintype X] [∀ x, Fintype (Y x)] {Server W V Key : Type} [Fintype Server]
  [Fintype W] [AddCommGroup V] [Fintype V] [Fintype Key] [Nonempty Key] {T L B : ℕ}
  {F : Key → Input Server V T L → Alg Y V} {M : Finset Server} {C D I : Type} [Fintype C] [Fintype D] {word : D ↪ W}
  {typed : I → D → W}

local notation "𝒢" => game B F M C word typed
local notation "Book'" => Book X Server W V Key C I T L
local notation "World'" => World Y W V Key D I T L M

theorem within_of_step {X' : Type} {Y' : X' → Type} (H : (𝒢).Parties Y') (O : Oracle Y') {qS qH qU} (s : (𝒢).Run) (x)
    (h : ((H.step s x).run O).2.Within qS qH qU) : s.Within qS qH qU := by
  suffices s.answers ≤ ((H.step s x).run O).2.answers ∧ s.hashes ≤ ((H.step s x).run O).2.hashes ∧
      s.tests ≤ ((H.step s x).run O).2.tests from ⟨this.1.trans h.1, this.2.1.trans h.2.1, this.2.2.trans h.2.2⟩
  cases x <;> simp only [Scheme.Game.Parties.step] <;> (try split) <;> (try split_ifs) <;>
    simp [Scheme.Game.Parties.handle, Scheme.Game.Run.answers, Scheme.Game.Run.hashes, Scheme.Game.Run.keep,
      List.countP_cons]

variable (A : (game B F M C word typed).Adversary) {qS qH qU : ℕ}

theorem result_eq (hA : Scheme.Game.Within A qS qH qU) (real ω) :
    Scheme.Game.result A real ω = (Scheme.Game.play A (·.Within qS qH qU) real ω.2).run (oracle F ω.1) := by
  have := hA real ω
  obtain ⟨O, pw, random, r₀, coins⟩ := ω
  simp only [Scheme.Game.result, Scheme.Game.play, Alg.run_bind', Alg.run_play] at this ⊢
  exact (Alg.drive_of_ok (fun s x => within_of_step _ _ s x) _ _ this).symm

theorem book_congr {Q Q' : Oracle (Value Y Server W V Key T L)} {σ σ' : Server → Key} (pub : ∀ x, Q' (.pub x) = Q (.pub x))
    (h₁ : q₁ Q' = q₁ Q) (h₂ : q₂ Q' = q₂ Q) (hσ : ∀ k ∈ M, σ' k = σ k) (tab pw ty s hide key) :
    book A qS qH qU (realVals M tab Q' pw ty s hide) σ' key = book A qS qH qU (realVals M tab Q pw ty s hide) σ key := by
  unfold book
  congr 1
  · funext b x
    exact step_congr ⟨by simp [realVals, h₂], by simp [realVals, h₁], pub, fun p _ => congrFun h₁ p,
      fun p _ => congrFun h₂ p, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, by simp [realVals, h₁]⟩
      (by simp [realVals, h₁, h₂])
  · congr 1
    funext k
    simp [stored, realVals, h₁, h₂, hσ]

variable (hM : #M < T) (new : ∀ m m' pw, typed m pw = typed m' pw → m = m')
include hM new

theorem run_keys (real) (ρ : World') (coins) :
    (keys A qS qH qU real ((ρ.H₁, ρ.H₂), ρ.pw, ρ.random, (ρ.s, ρ.σ), coins)).run (ρ.O.both ρ.f) =
      (ρ.run A qS qH qU real).1 := by
  simp only [keys, Alg.run_map, Alg.run_sub]
  refine Eq.trans ?_ (play_eq (Q := ρ.Q F) hM (fun _ _ => new _ _ _) A qS qH qU real ρ.random coins)
  congr
  funext x
  cases x with
  | prf k key x => simp only [World.Q]; split_ifs <;> simp
  | _ => rfl

/-- The keys of honest servers from `key`, and the others from `σ`. -/
noncomputable def merge (key : ↥Mᶜ → Key) (σ : Server → Key) (k : Server) : Key := if h : k ∈ Mᶜ then key ⟨k, h⟩ else σ k

theorem Pr_real (hA : Scheme.Game.Within A qS qH qU) (real) :
    Pr (fun ((O, key, r) : Oracle Y × (↥Mᶜ → Key) × Hashes Server W V T L × (𝒢).Draw) =>
      (keys A qS qH qU real r).run (O.both fun p : ↥Mᶜ × Input Server V T L => (F (key p.1) p.2).run O) = true) =
      Pr fun ω => (Scheme.Game.result A real ω).1 = true := by
  have twice (key : ↥Mᶜ → Key) (σ : Server → Key) : merge (fun k : ↥Mᶜ => σ k) (merge key σ) = σ := by
    funext k; unfold merge; split_ifs <;> rfl
  have back (key : ↥Mᶜ → Key) (σ : Server → Key) : (fun k : ↥Mᶜ => merge key σ k) = key := by
    funext k; exact dite_eq_left k.2
  let e : (Oracle Y × (↥Mᶜ → Key) × Hashes Server W V T L × (𝒢).Draw) ≃ ((𝒢).Ω × (𝒢).Draw) × (↥Mᶜ → Key) :=
    { toFun | (O, key, H, pw, random, (s, σ), coins) => (((O, H), pw, random, (s, merge key σ), coins), fun k => σ k)
      invFun | (((O, H), pw, random, (s, σ), coins), key) => (O, fun k => σ k, H, pw, random, (s, merge key σ), coins)
      left_inv | (O, key, H, pw, random, (s, σ), coins) => by simp only [twice, back]
      right_inv | (((O, H), pw, random, (s, σ), coins), key) => by simp only [twice, back] }
  rw [← Pr_marginal e]
  congr
  funext ⟨O, key, ⟨H₁, H₂⟩, pw, random, ⟨s, σ⟩, coins⟩
  let ρ : World' := ⟨O, fun p => (F (key p.1) p.2).run O, H₁, H₂, pw, random, s, σ, 0, 0, 0⟩
  have tab : ρ.tab F = qf (oracle F (O, H₁, H₂)) (merge key σ) := by
    funext k x
    simp only [World.tab, qf, World.Q, oracle, merge]
    split_ifs <;> rfl
  rw [result_eq A hA]
  refine congrArg (· = true) ((run_keys A hM new real ρ coins).trans ?_)
  refine Eq.trans ?_ (play_eq hM (fun _ _ => new _ _ _) A qS qH qU real random coins).symm
  rw [World.run, World.real, tab]
  exact congrArg Prod.fst (book_congr A (Q := oracle F (O, H₁, H₂)) (Q' := ρ.Q F) (σ := merge key σ) (σ' := σ)
    (fun _ => rfl) rfl rfl (fun k hk => by simp [merge, hk]) ..)

omit hM new in
variable (B F word typed C) in
/-- A world is a draw for the game with uniform functions, and the further values. -/
def World.split : World' ≃ (Oracle Y × (↥Mᶜ → Input Server V T L → V) × Hashes Server W V T L × (𝒢).Draw) ×
    (Ticket Server T L → V) × (V × V) × (Ticket Server T L × I → V) where
  toFun ω := ((ω.O, Function.curry ω.f, (ω.H₁, ω.H₂), ω.pw, ω.random, (ω.s, ω.σ), fun _ => ()), ω.c, ω.CK, ω.e)
  invFun | ((O, f, (H₁, H₂), pw, random, (s, σ), _), c, CK, e) => ⟨O, Function.uncurry f, H₁, H₂, pw, random, s, σ, c, CK, e⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem Pr_ideal [Fintype I] [Fintype World'] (real) :
    Pr (fun ((O, f, r) : Oracle Y × (↥Mᶜ → Input Server V T L → V) × Hashes Server W V T L × (𝒢).Draw) =>
      (keys A qS qH qU real r).run (O.both fun p : ↥Mᶜ × Input Server V T L => f p.1 p.2) = true) =
      Pr fun ρ : World' => (ρ.run A qS qH qU real).1 = true := by
  rw [← Pr_marginal (World.split B F C word typed)]
  congr
  funext ρ
  exact congrArg (· = true) (run_keys A hM new real ρ _)

theorem advantage_le [Nonempty D] (m₀ : I) (right : typed m₀ = word) (hA : Scheme.Game.Within A qS qH qU) {ε : ℝ}
    (prf : ∀ real J k, prfAdv F (hybrid F (keys A qS qH qU real) J k) ≤ ε) :
    Scheme.Game.advantage A ≤ (qS / (T - #M) : ℕ) / Fintype.card D + (2 * qH + qS + 3 * qU) / Fintype.card V +
      2 * (Fintype.card Server - #M : ℕ) * ε := by
  obtain ⟨pw⟩ := ‹Nonempty D›
  have : Finite I := .of_injective (typed · pw) fun _ _ => new _ _ _
  have := Fintype.ofFinite I
  have : Fintype World' := .ofEquiv _ (World.split B F C word typed).symm
  have hybrid (real) : |Pr (fun ω => (Scheme.Game.result A real ω).1 = true) -
      Pr fun ρ : World' => (ρ.run A qS qH qU real).1 = true| ≤ (Fintype.card Server - #M : ℕ) * ε := by
    have := abs_Pr_keys_le F (keys A qS qH qU real) (ε := ε) fun J k => by convert prf real J k
    rw [Fintype.card_coe, card_compl] at this
    rw [← Pr_real A hM new hA, ← Pr_ideal A hM new]
    convert this
  have ideal := (abs_Pr_sub_le_of_program (fun ω : World' => book A qS qH qU (ω.sim F m₀) ω.σ ω.CK.2)
    (World.run A qS qH qU true) (World.run A qS qH qU false) (fun τ ω => programmed F word typed ω τ.2 true)
    (fun τ ω => programmed F word typed ω τ.2 false) (fun τ => programmed_injective new τ.2 _)
    (fun τ => programmed_injective new τ.2 _) (fun ω => ¬ Ever A qS qH qU m₀ ω)
    (fun ω h => run_programmed hM right new A qS qH qU h _) (fun ω h => run_programmed hM right new A qS qH qU h _)
    (·.1 = true)).trans ((Pr_mono fun _ => not_not.1).trans (Pr_Ever hM A qS qH qU))
  have h₁ := abs_le.1 (hybrid true)
  have h₀ := abs_le.1 (hybrid false)
  have := abs_le.1 ideal
  rw [Scheme.Game.advantage, abs_le]
  constructor <;> linarith

end OneRound.Tickets
