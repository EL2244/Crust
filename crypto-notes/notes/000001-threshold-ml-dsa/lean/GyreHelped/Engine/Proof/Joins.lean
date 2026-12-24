import GyreHelped.Engine.Proof.Extend
import Common.Tools.Law
/-! # The joined claims from the steps

`Realizes` follows from `LuckBound`, `PerRun` and `Counts`: a win under a run that counts is a win under the `g`-th run that
counts for some `g < R`, with no luck, or there was luck. -/
noncomputable section
namespace GyreHelped.Engine
open Classical Finset Function Common

section Union
variable {Q : Type} {R : Q → Type} {α : Type} (E : Env Q R)
/-- The union bound over `n` events and one more, on one run. -/
theorem pr_le_sum_of_imp (p : Prog Q R α) (n : ℕ) {A C : α → Prop} {B : ℕ → α → Prop}
    (i : ∀ a ∈ (E.law p).support, A a → (∃ g < n, B g a) ∨ C a) :
    E.Pr (A <$> p) ≤ ∑ g ∈ range n, E.Pr (B g <$> p) + E.Pr (C <$> p) := by
  induction n generalizing C with
  | zero => simpa using E.pr_mono_map p fun a ha h => by simpa using i a ha h
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h1 := ih (C := fun a => B n a ∨ C a) fun a ha h => by
      rcases i a ha h with ⟨g, hg, hb⟩ | hc
      · by_cases e : g = n
        · subst e; exact Or.inr (Or.inl hb)
        · exact Or.inl ⟨g, by omega, hb⟩
      · exact Or.inr (Or.inr hc)
    have h2 := E.pr_le_add_of_imp p (A := fun a => B n a ∨ C a) (B := B n) (C := C) fun a _ h => h
    linarith
/-- A program that runs `p` and then `q` on its result, but returns `p`'s result, has `p`'s law. -/
theorem law_fst_then {β : Type} (p : Prog Q R α) (q : α → Prog Q R β) :
    E.law (p >>= fun a => (fun _ => a) <$> q a) = E.law p := by
  refine ext_mean fun φ => ?_
  simp only [Env.mean_law]
  refine congrArg (mean E.start) (funext fun s => ?_)
  rw [mean_lawWith_seq]
  refine congrArg (mean (lawWith E.answer p s)) (funext fun r => ?_)
  rw [mean_lawWith_map]
  exact mean_const _ (φ r.1)
end Union

variable {p : Setup} {L : Layer.LockField}

section Base
variable (H : Bytes → Out) (expandA : Rho → Mat) (sl : Key.Slots L)
/-- The run of the game up to the verdict of the stock verifier: the play and the verifier's answer. -/
def base (𝒜 : Adversary p L) : (Layer.W H expandA).Prog (((Run p × Bytes × Sig) × State p L × Table p L) × Prop) := do
  let z ← play H expandA sl 𝒜
  let pk := keyOf expandA z.2.2 z.2.1 z.1.1
  let a ← accepts (Layer.W H expandA).hash 55 (PK.of pk.1 pk.2) z.1.2.1 z.1.2.2
  pure (z, a)
theorem game_eq (R n : ℕ) (𝒜 : Adversary p L) : game H expandA sl R n 𝒜 = (fun y => y.2 ∧ y.1.1.1 ∈ y.1.2.1.born ∧
    ¬ y.1.2.1.Signed y.1.1.1 y.1.1.2.1 ∧ y.1.2.1.born.length ≤ R ∧ ∀ r' ∈ y.1.2.1.born, (y.1.2.1.lanes r').length ≤ n) <$>
    base H expandA sl 𝒜 := by
  simp only [game, base, map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind]
theorem gameAt_eq (g n : ℕ) (𝒜 : Adversary p L) : gameAt H expandA sl g n 𝒜 = (fun y => y.2 ∧
    y.1.2.1.born[g]? = some y.1.1.1 ∧ ¬ y.1.2.1.Signed y.1.1.1 y.1.1.2.1 ∧
    (∀ r' ∈ y.1.2.1.born, (y.1.2.1.lanes r').length ≤ n) ∧ ¬ Lucky expandA sl y.1.2.2 y.1.2.1) <$> base H expandA sl 𝒜 := by
  simp only [gameAt, base, map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind]
theorem fst_base (𝒜 : Adversary p L) : Prod.fst <$> base H expandA sl 𝒜 = (play H expandA sl 𝒜 >>= fun z =>
    (fun _ => z) <$> accepts (Layer.W H expandA).hash 55 (PK.of (keyOf expandA z.2.2 z.2.1 z.1.1).1
      (keyOf expandA z.2.2 z.2.1 z.1.1).2) z.1.2.1 z.1.2.2) := by
  simp only [base, map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind]
  rfl
theorem pr_lucky_base (𝒜 : Adversary p L) :
    (Layer.W H expandA).Pr ((fun y => Lucky expandA sl y.1.2.2 y.1.2.1) <$> base H expandA sl 𝒜) =
      (Layer.W H expandA).Pr (do let (_, s, ω) ← play H expandA sl 𝒜; pure (Lucky expandA sl ω s)) := by
  have key : (Layer.W H expandA).Pr ((fun z => Lucky expandA sl z.2.2 z.2.1) <$> (Prod.fst <$> base H expandA sl 𝒜)) =
      (Layer.W H expandA).Pr ((fun z => Lucky expandA sl z.2.2 z.2.1) <$> play H expandA sl 𝒜) := by
    rw [fst_base, World.Pr, World.Pr, Env.Pr, Env.Pr, Env.law_map, Env.law_map, law_fst_then]
  convert key using 2
  · rw [← comp_map]; rfl
  · simp only [map_eq_bind_pure_comp]
    rfl
end Base

/-- **`Realizes` from the steps.** -/
theorem realizes_of (hL : LuckBound) (hP : PerRun) (hC : Counts) : Realizes := by
  intro p L sl H expandA 𝒜 R n Qc QG Qb Rk hp hℓ hB
  refine ⟨?_, fun g => hC p L sl H expandA 𝒜 g n Qc QG Qb Rk hp hB⟩
  have u := pr_le_sum_of_imp (Layer.W H expandA).env (base H expandA sl 𝒜) R
    (A := fun y => y.2 ∧ y.1.1.1 ∈ y.1.2.1.born ∧ ¬ y.1.2.1.Signed y.1.1.1 y.1.1.2.1 ∧ y.1.2.1.born.length ≤ R ∧
      ∀ r' ∈ y.1.2.1.born, (y.1.2.1.lanes r').length ≤ n)
    (B := fun g y => y.2 ∧ y.1.2.1.born[g]? = some y.1.1.1 ∧ ¬ y.1.2.1.Signed y.1.1.1 y.1.1.2.1 ∧
      (∀ r' ∈ y.1.2.1.born, (y.1.2.1.lanes r').length ≤ n) ∧ ¬ Lucky expandA sl y.1.2.2 y.1.2.1)
    (C := fun y => Lucky expandA sl y.1.2.2 y.1.2.1) fun y _ h => by
      by_cases hl : Lucky expandA sl y.1.2.2 y.1.2.1
      · exact Or.inr hl
      · obtain ⟨g, hg, e⟩ := List.getElem_of_mem h.2.1
        exact Or.inl ⟨g, by omega, h.1, by rw [List.getElem?_eq_getElem hg, e], h.2.2.1, h.2.2.2.2, hl⟩
  have hsum : ∑ g ∈ range R, (Layer.W H expandA).env.Pr ((fun y => y.2 ∧ y.1.2.1.born[g]? = some y.1.1.1 ∧
      ¬ y.1.2.1.Signed y.1.1.1 y.1.1.2.1 ∧ (∀ r' ∈ y.1.2.1.born, (y.1.2.1.lanes r').length ≤ n) ∧
      ¬ Lucky expandA sl y.1.2.2 y.1.2.1) <$> base H expandA sl 𝒜) ≤
      ∑ g ∈ range R, (Layer.W H expandA).Pr (Bare.game H expandA p.T p.Cs p.Cs' n (toBare H expandA sl g n 𝒜)) :=
    Finset.sum_le_sum fun g _ => by
      have := hP p L sl H expandA 𝒜 g n Qc QG Qb Rk hp hℓ hB
      rw [gameAt_eq] at this
      exact this
  have hl := hL p L sl H expandA 𝒜 Qc QG Qb Rk hp hℓ hB
  rw [← pr_lucky_base] at hl
  rw [game_eq]
  have u' : (Layer.W H expandA).Pr _ ≤ _ + (Layer.W H expandA).Pr _ := u
  have hsum' : ∑ g ∈ range R, (Layer.W H expandA).Pr _ ≤ _ := hsum
  linarith

/-- **The joined forger asks little**, from the simulator's bounds (`Realizes`), `Bare.Bounded` and the signing layer's `Asks`. -/
theorem asks_of (hR : Realizes) (hB : Bare.Bounded) (hA : ∀ H expandA, Layer.Asks H expandA) : Asks := by
  intro p lock sl H expandA 𝒜 n Qc QG Qb Rk L g hp hℓ hb pk
  have h1 := (hR p lock sl H expandA 𝒜 1 n Qc QG Qb Rk hp hℓ hb).2 g
  have h2 := hB H expandA (Name p) lock p.N n QG p.Cs (toBare H expandA sl g n 𝒜) h1
  exact hA H expandA lock p.N p.T n QG L _ h2 pk
end GyreHelped.Engine
