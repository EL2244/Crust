import OneRound.Moves

/-! Tools for computing the run of a given adversary. -/

open scoped BigOperators Classical
open Finset

namespace OneRound

variable {X : Type} {Y : X → Type} {α β σ : Type}

/-- The run of an algorithm against a state, never stopped. -/
def Alg.steer (step : σ → ∀ x, Y x × σ) : Alg Y α → σ → α × σ
  | .ret a, s => (a, s)
  | .ask x next, s => (next (step s x).1).steer step (step s x).2

variable (step : σ → ∀ x, Y x × σ)

theorem Alg.drive_eq_steer (A : Alg Y Bool) (s : σ) : A.drive step (fun _ => True) s = A.steer step s := by
  induction A generalizing s with
  | ret a => rfl
  | ask x next ih => simp [drive, steer, ih]

theorem Alg.steer_bind (A : Alg Y α) (f : α → Alg Y β) (s : σ) :
    (A.bind f).steer step s = (f (A.steer step s).1).steer step (A.steer step s).2 := by
  induction A generalizing s with
  | ret a => rfl
  | ask x next ih => exact ih ..

theorem Alg.steer_bind' (A : Alg Y α) (f : α → Alg Y β) (s : σ) :
    (A >>= f).steer step s = (f (A.steer step s).1).steer step (A.steer step s).2 := steer_bind ..

theorem Alg.steer_move (x : X) (f : Y x → Alg Y β) (s : σ) :
    (Alg.query x >>= f).steer step s = (f (step s x).1).steer step (step s x).2 := rfl

theorem Alg.steer_pure (a : α) (s : σ) : (pure a : Alg Y α).steer step s = (a, s) := rfl

theorem bind_assoc' {γ : Type} (A : Alg Y α) (f : α → Alg Y β) (g : β → Alg Y γ) :
    (A >>= f) >>= g = A >>= fun a => f a >>= g := by
  induction A with
  | ret a => rfl
  | ask x next ih => exact congrArg _ (funext ih)

theorem pure_bind' (a : α) (f : α → Alg Y β) : pure a >>= f = f a := rfl

namespace Scheme.Game

variable {Server W K : Type} {T : ℕ} {P : Scheme Y Server T W K} {G : P.Game}

theorem result_steer (A : G.Adversary) (real : Bool) (ω : G.Ω × G.Draw) : result A real ω =
    (A.at (G.oracle ω.1) real ω.2).steer (honest (G.oracle ω.1) real ω.2).step (Run.init G) := by
  rw [result, run_play, Alg.drive_eq_steer]

theorem steer_list {ι : Type} (H : G.Plain) (x : ι → X) (h : ∀ i, P.Public (x i)) (l : List ι) (s : G.Run) :
    (Alg.list (fun i => Alg.query (Y := Move.Seen (G := G)) (.query (x i) (h i))) l).steer H.step s =
      (fun i _ => H.ask (x i), { s with asked := (l.map x).reverse ++ s.asked }) := by
  induction l generalizing s with
  | nil => exact Prod.ext (funext fun i => funext fun h => nomatch h) rfl
  | cons a l ih =>
    refine (Alg.steer_move H.step _ _ s).trans ((Alg.steer_bind ..).trans ?_)
    rw [ih]
    refine Prod.ext (funext fun i => funext fun _ => ?_) (by simp [Alg.steer, Plain.step])
    by_cases e : i = a
    · subst e; simp [Alg.steer, Plain.step]
    · simp [Alg.steer, e]

/-- One query for each index. -/
theorem steer_each {ι : Type} [Fintype ι] (H : G.Plain) (x : ι → X) (h : ∀ i, P.Public (x i)) (s : G.Run)
    (f : (∀ i, Y (x i)) → Alg (Move.Seen (G := G)) β) :
    (Alg.each (fun i => Alg.query (Y := Move.Seen (G := G)) (.query (x i) (h i))) >>= f).steer H.step s =
      (f fun i => H.ask (x i)).steer H.step { s with asked := (univ.toList.map x).reverse ++ s.asked } := by
  rw [Alg.steer_bind', Alg.each, Alg.steer_bind, steer_list]
  rfl

variable [Fintype K]

/-- An adversary that accepts a random key only if it lies in a small set has the advantage of its success. -/
theorem le_advantage [Nonempty G.D] [Nonempty G.Ω] (A : G.Adversary) {a : ℝ} {n : ℕ}
    (real : a ≤ Pr fun ω => (result A true ω).1 = true) (S : G.Ω × G.D × P.Coins₀ × (G.C → P.Coins) → Finset K)
    (few : ∀ b, #(S b) ≤ n) (h : ∀ ω, (result A false ω).1 = true → ω.2.2.1 ∈ S (ω.1, ω.2.1, ω.2.2.2)) :
    a - n / Fintype.card K ≤ advantage A := by
  have e := Pr_equiv (A := G.Ω × G.Draw) (B := K × G.Ω × G.D × P.Coins₀ × (G.C → P.Coins))
    ⟨fun ω => (ω.2.2.1, ω.1, ω.2.1, ω.2.2.2), fun b => (b.2.1, b.2.2.1, b.1, b.2.2.2), fun _ => rfl, fun _ => rfl⟩
    fun x => x.1 ∈ S x.2
  have := (Pr_mono h).trans (e.le.trans (Pr_mem_set_le S few))
  exact le_trans (by linarith) (le_abs_self _)

theorem Pr_password [Nonempty K] [Nonempty G.Ω] (d : G.D) : 1 / (Fintype.card G.D : ℝ) ≤ Pr fun ω : G.Ω × G.Draw => ω.2.1 = d := by
  refine le_of_eq (.symm ((Pr_marginal (A := G.Ω × G.Draw) (C := G.Ω × K × P.Coins₀ × (G.C → P.Coins))
    ⟨fun ω => (ω.2.1, ω.1, ω.2.2), fun b => (b.2.1, b.1, b.2.2), fun _ => rfl, fun _ => rfl⟩ (· = d)).trans ?_))
  rw [Pr_eq_card, show univ.filter (· = d) = {d} by ext; simp, card_singleton, Nat.cast_one]

variable [Nonempty K] [Nonempty G.D] [Nonempty G.Ω] (A : G.Adversary) {n : ℕ}
  (S : G.Ω × G.D × P.Coins₀ × (G.C → P.Coins) → Finset K) (few : ∀ b, #(S b) ≤ n)
  (h : ∀ ω, (result A false ω).1 = true → ω.2.2.1 ∈ S (ω.1, ω.2.1, ω.2.2.2))
include few h

theorem le_advantage_of_all (real : ∀ ω, (result A true ω).1 = true) : 1 - n / Fintype.card K ≤ advantage A :=
  le_advantage A (by simp [Pr, real]) S few h

theorem le_advantage_of_word (d : G.D) (real : ∀ ω : G.Ω × G.Draw, ω.2.1 = d → (result A true ω).1 = true) :
    1 / Fintype.card G.D - n / Fintype.card K ≤ advantage A :=
  le_advantage A ((Pr_password d).trans (Pr_mono real)) S few h

end Scheme.Game

/-- A uniform table is a perfect PRF. -/
theorem prfAdv_table [Fintype X] [∀ x, Fintype (Y x)] {R In V : Type} [Fintype R] [Fintype In] [Fintype V]
    (B : R → Alg (Both Y fun _ : In => V) Bool) : prfAdv (fun (key : In → V) x => .ret (key x)) B = 0 := by
  simp [prfAdv]

end OneRound
