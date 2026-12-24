import Ogive.Proof.Plan.PairsNamed
import Ogive.Proof.Terms.All
/-! # Two pairs: the steps from the game to the front, and their join -/
noncomputable section
namespace Ogive.Pairs.Sym
open Classical Finset Function Common Common.Hop
open scoped ENNReal
variable {slots : Bool} {Γ : Setting}
abbrev Foe (slots : Bool) (Γ : Setting) := Prog (Ora slots Γ ⊕ Move slots Γ) (Reply slots Γ) Forgery

/-! ## Both ends at a fixed matrix and piece -/
def reply₀ (a : Rho × Mat) (x : Option Pair) : (y : Ora slots Γ ⊕ Move slots Γ) → Pairs.State slots Γ → Pairs.Code slots Γ (Reply slots Γ y × Pairs.State slots Γ)
  | .inl z, σ => (·, σ) <$> z.answer | .inr m, σ => Pairs.answer a x m σ
def verdict₀ (a : Rho × Mat) (o : Forgery) (σ : Pairs.State slots Γ) : Pairs.Code slots Γ Bool :=
  σ.key.elim (pure false) fun s => wins Unopened (.of a (vector a.2 s)) σ.log o
def gameAt (a : Rho × Mat) (x : Option Pair) : Game Unit (Reply slots Γ) Forgery := .on Ogive.Ora.law (pure ((), .start)) (reply₀ a x) (verdict₀ a)
variable (slots Γ) in
def coreAt (a : Rho × Mat) (s : Pair) : Game Unit (Core.Call.Reply (M := model slots Γ)) Forgery :=
  .on (fun _ : Bytes => unif Out) (pure ((), (⟨none, [], []⟩ : Core.State (model slots Γ)))) (Core.answer (sampled slots Γ) a.2 s)
    fun o σ => σ.key.elim (pure false) fun r =>
      (· && decide ((model slots Γ).check r s)) <$> Core.forged Common.call (.of a (Core.vector a.2 s r)) σ.placed o
/-- The code on names around an adversary, as a caller of the box. -/
def boxed (a : Rho × Mat) (s : Pair) (B : Below slots Γ Bool) : Caller (Terms.Call.Reply (𝒯 := terms slots Γ a.2 s)) := fun _ => (logged B).via (route a.2 s)
/-- The charge that m calls may run up. -/
def owed (m : ℕ) : ℝ≥0∞ := 7 * m ^ 2 / 2 ^ 513 + m / 2 ^ 384 + 8 * m / 2 ^ 256

/-! ## The steps -/
/-- The mean over the matrix and the piece (modules Pairs/Split). -/
def Split : Prop := ∀ slots (Γ : Setting) (𝒜 : Adversary slots Γ) (ε : ℝ), 0 ≤ ε →
  (∀ a s, (gameAt a (some s)).chance (fun _ => 𝒜 a) ≤ ε + (coreAt slots Γ a s).chance fun _ => front 𝒜 a) →
  (game Unopened).chance 𝒜 ≤ ε + (Core.game (sampled slots Γ)).chance (front 𝒜)
/-- Lawful calls keep the trace clean and the charge small, until a hit (modules Pairs/Books*). -/
def Books : Prop := ∀ slots (Γ : Setting) A s (G : (terms slots Γ A s).Table), ∃ Book : Trace slots Γ → (terms slots Γ A s).State → Prop,
  Book [] .start ∧ (∀ ℓ τ, Book ℓ τ → τ.charge ≤ owed (τ.count + τ.tried.length) ∧ (τ.hit ∨ Clean ℓ G.pub (Terms.val₀ (𝒯 := terms slots Γ A s) G.pub))) ∧
  ∀ ℓ τ x, Book ℓ τ → (¬ τ.hit → Lawful ℓ G.pub x) → Book (x :: ℓ) (Terms.runs false G (route A s x) τ).2
/-- On one oracle the code on names makes lawful calls and answers as the game (modules Pairs/Moves*). -/
def Moves : Prop := ∀ slots (Γ : Setting) (a : Rho × Mat) s (g : Table slots Γ) (v : Vals slots Γ), Solves g v →
  ∃ Good : Pairs.State slots Γ → All slots Γ → Trace slots Γ → Prop, Good .start (.start, .start) [] ∧
  (∀ σ₀ σ ℓ, Good σ₀ σ ℓ → σ₀.key.isSome = σ.1.key.isSome ∧ ∀ x : Tossed slots Γ, σ.1.key.isSome → Seated _ x.S → x.S x.p ≠ Γ.u →
    Good { σ₀ with runs := σ₀.runs ++ [some x] } ({ σ.1 with runs := σ.1.runs ++ [some x] }, σ.2) ℓ) ∧
  (∀ x σ₀ σ ℓ, (∀ i S J, x ≠ .inr (.toss i S J)) → Good σ₀ σ ℓ → Clean ℓ g v → NoDraw (reply₀ a (some s) x σ₀) ∧
    Safe a.2 s g v (reply false a s x σ) ℓ fun r ℓ' => r.1 = (eval g (reply₀ a (some s) x σ₀)).1 ∧ Good (eval g (reply₀ a (some s) x σ₀)).2 r.2 ℓ') ∧
  ∀ o σ₀ σ ℓ, Good σ₀ σ ℓ → Clean ℓ g v → Safe a.2 s g v (verdict a s o σ.1 σ.2) ℓ fun r _ => r.1 = eval g (verdict₀ a o σ₀)
/-- The calls that the books count (modules Pairs/Counts*). -/
def Counts : Prop := ∀ slots (Γ : Setting) (𝒜 : Adversary slots Γ) q n, Counted 𝒜 q n → ∀ a s,
  Law.Calls (fun x => x.isCounted || x.isTest) (boxed a s (whole false a s (𝒜 a)) ()) (hashes q n)
/-- The game, in the box with books (modules Pairs/Real*). -/
def Real : Prop := Books → Moves → ∀ slots (Γ : Setting) (a : Rho × Mat) s (B : Foe slots Γ) m,
  Law.Calls (fun x => x.isCounted || x.isTest) (boxed a s (whole false a s B) ()) m → (gameAt a (some s)).chance (fun _ => B) ≤
    ((terms slots Γ a.2 s).game false fun b τ => (b ∨ τ.hit) ∧ τ.charge ≤ owed m).chance (boxed a s (whole false a s B))
/-- The books are dropped (modules Pairs/Bare). -/
def Bare : Prop := ∀ slots (Γ : Setting) (a : Rho × Mat) s (B : Below slots Γ Bool),
  ((terms slots Γ a.2 s).game true fun b τ => b ∧ ¬ τ.Stop).chance (boxed a s B) ≤ (bare a.2 s).chance fun _ => logged B
/-- A nonce is a bit and a value, and a commitment is read from its padded parts (modules Pairs/Cells*). -/
def Cells : Prop := ∀ slots (Γ : Setting) A s (B : Below slots Γ Bool), (bare A s).chance (fun _ => logged B) ≤ (cells A s false).chance fun _ => logged B
/-- A cell that is read once is a draw (modules Pairs/Once). -/
def Once : Prop := ∀ slots (Γ : Setting) A s (B : Below slots Γ Bool), (cells A s false).chance (fun _ => logged B) ≤ (cells A s true).chance fun _ => logged B
/-- Dead places are uniform (modules Pairs/Dead*). -/
def Dead : Prop := ∀ slots (Γ : Setting) (a : Rho × Mat) s (B : Foe slots Γ),
  (cells a.2 s true).chance (fun _ => logged (whole false a s B)) ≤ (cells a.2 s true).chance fun _ => logged (whole true a s B)
/-- The code on names against the front, at fixed cells (modules Pairs/Match*). -/
def Match : Prop := ∀ slots (Γ : Setting) (a : Rho × Mat) s (B : Foe slots Γ),
  (cells a.2 s true).chance (fun _ => logged (whole true a s B)) ≤ (Named.game a s).chance fun _ => B
/-- Named cells are draws (modules Pairs/Tie*). -/
def Tie : Prop := ∀ slots (Γ : Setting) (𝒜 : Adversary slots Γ) a s,
  (Named.game a s).chance (fun _ => 𝒜 a) ≤ (coreAt slots Γ a s).chance fun _ => front 𝒜 a

theorem owed_le (m n : ℕ) : owed m ≤ .ofReal (frontTerm m n) := by
  have e : owed m = .ofReal (7 * m ^ 2 / 2 ^ 513 + m / 2 ^ 384 + 8 * m / 2 ^ 256) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
    simp only [owed, ENNReal.ofReal_div_of_pos (show (0 : ℝ) < 2 ^ _ by positivity), ENNReal.ofReal_mul (show (0 : ℝ) ≤ 7 by norm_num),
      ENNReal.ofReal_mul (show (0 : ℝ) ≤ 8 by norm_num), ENNReal.ofReal_pow (Nat.cast_nonneg m), ENNReal.ofReal_pow (show (0 : ℝ) ≤ 2 by norm_num),
      ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
  rw [e, frontTerm]
  exact ENNReal.ofReal_le_ofReal (by have : (0 : ℝ) ≤ n ^ 2 / 2 ^ 385 := by positivity
                                     linarith)
theorem frontStep_of (split : Split) (books : Books) (moves : Moves) (counts : Counts) (real : Real) (bare : Bare) (cells : Cells) (once : Once)
    (dead : Dead) (fits : Match) (tie : Tie) : FrontStep := by
  intro slots Γ 𝒜 q n cnt
  have pos : 0 ≤ frontTerm (hashes q n) n := by unfold frontTerm; positivity
  refine split slots Γ 𝒜 _ pos fun a s => ?_
  refine (real books moves slots Γ a s (𝒜 a) _ (counts slots Γ 𝒜 q n cnt a s)).trans ?_
  refine (Terms.game_mono (fun b τ h => ⟨h.1, h.2.trans (owed_le _ n)⟩) _).trans ((entersTerms _ _ _ pos).trans ?_)
  rw [add_comm]
  exact add_le_add_right ((bare slots Γ a s _).trans <| (cells slots Γ a.2 s _).trans <| (once slots Γ a.2 s _).trans <| (dead slots Γ a s _).trans <|
    (fits slots Γ a s _).trans (tie slots Γ 𝒜 a s)) _
end Ogive.Pairs.Sym
