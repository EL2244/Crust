import Rime.Mldsa87.Proof.EndBase
noncomputable section
namespace Rime.Mldsa87.Ideal
open Classical Finset Function Shared.Games Common
open scoped ENNReal
variable {ρ : Row} {T : ℕ} {Cn : Type} [Fintype Cn] [Nonempty Cn] (O : Opener ρ Cn)
abbrev Whole := (B 55 → B 9) × (B 64 → Out)
abbrev Place (ρ : Row) (T : ℕ) := Whole × Data ρ × Fin T × Dig
inductive Deep (ρ : Row) (T : ℕ)
  | old (z : Cell ρ T) | seed (a : Place ρ T) | coins (a : Place ρ T) | own (a : Place ρ T) (k : Fin ρ.K)
  | dice (a : Place ρ T) | fail (a : Place ρ T) | zed (a : Place ρ T) (k : Fin ρ.K) (u : Digits ρ) (c : Challenge) | spare (y : Bytes)
abbrev Deep.Ans (Cn : Type) : Deep ρ T → Type
  | old z => z.Ans Cn | seed _ => Fin ρ.K → Digits ρ × Offsets | coins _ => Coins ρ | own .. => Out
  | dice _ => Fin ρ.K → Cn | fail _ => Fin ρ.K → Bool | zed .. => Pair | spare _ => Out
def Deep.law : (z : Deep ρ T) → PMF (z.Ans Cn)
  | .old z => z.law | .seed _ | .coins _ | .own .. | .dice _ => unif _ | .fail _ => each ρ.K fun _ => Constants.coin O.φ
  | .zed a k u c => a.2.1.law O k u c | .spare _ => unif _
instance (z : Deep ρ T) : Countable (z.Ans Cn) := by
  cases z with
  | old z => exact inferInstanceAs (Countable (z.Ans Cn))
  | seed _ => exact @Finite.to_countable _ (inferInstanceAs (Finite (Fin ρ.K → Digits ρ × Offsets)))
  | coins _ => exact @Finite.to_countable _ (Pi.finite (α := Fin ρ.K) (β := fun _ => Fin ρ.n → Fin (2 ^ 128)))
  | own _ _ => exact @Finite.to_countable _ (Pi.finite (α := Fin 256) (β := fun _ => Fin 256))
  | dice _ => exact @Finite.to_countable _ (inferInstanceAs (Finite (Fin ρ.K → Cn)))
  | fail _ => exact @Finite.to_countable _ (Pi.finite (α := Fin ρ.K) (β := fun _ => Bool))
  | zed _ _ _ _ => exact inferInstanceAs (Countable Pair)
  | spare _ => exact @Finite.to_countable _ (Pi.finite (α := Fin 256) (β := fun _ => Fin 256))
abbrev Y (ρ : Row) (T : ℕ) (Cn : Type) := Prog (Deep ρ T) (Deep.Ans Cn)
def deep (z : Deep ρ T) : Y ρ T Cn (z.Ans Cn) := call z

def toB64 (y : Bytes) : B 64 := fun i => y.getD i 0
def put (ω : Whole) : (z : Cell ρ T) → X ρ T Cn (z.Ans Cn)
  | .gm h => pure (ω.1 h)
  | .f y => if y.length = 64 then pure (ω.2 (toB64 y)) else cell (.f y)
  | z => cell z
def toDeep (ω : Whole) : (z : Cell ρ T) → Y ρ T Cn (z.Ans Cn)
  | .seed (some d, tk, mu) => deep (.seed (ω, d, tk, mu))
  | .coins (some d, tk, mu) => deep (.coins (ω, d, tk, mu))
  | .own (some d, tk, mu) => each ρ.K fun k => deep (.own (ω, d, tk, mu) k)
  | .dice (some d, tk, mu) => deep (.dice (ω, d, tk, mu))
  | z => deep (.old z)
def pull (ω : Whole) (g : (z : Deep ρ T) → z.Ans Cn) : (z : Cell ρ T) → z.Ans Cn
  | .gm h => ω.1 h
  | .f y => if y.length = 64 then ω.2 (toB64 y) else g (.old (.f y))
  | .seed (some d, tk, mu) => g (.seed (ω, d, tk, mu))
  | .coins (some d, tk, mu) => g (.coins (ω, d, tk, mu))
  | .own (some d, tk, mu) => fun k => g (.own (ω, d, tk, mu) k)
  | .dice (some d, tk, mu) => g (.dice (ω, d, tk, mu))
  | z => g (.old z)
theorem fixed_put_deep (ω : Whole) (g : (z : Deep ρ T) → z.Ans Cn) (z : Cell ρ T) :
    fixed g ((put ω z).via (toDeep ω)) = .pure (pull ω g z) := by
  rcases z with y | h | ⟨_ | d, tk, mu⟩ | ⟨_ | d, tk, mu⟩ | ⟨_ | d, tk, mu⟩ | ⟨_ | d, tk, mu⟩
  · by_cases e : y.length = 64
    · simp only [put, pull, e, if_true]; rfl
    · simp only [put, pull, e, if_false, via_call]; rfl
  all_goals try (simp only [put, pull, via_call]; rfl)
  simp only [put, pull, cell, via_call, toDeep]
  exact fixed_each (f := fun k => deep (.own (ω, d, tk, mu) k)) (v := fun k => g (.own (ω, d, tk, mu) k)) fun k => rfl
end Rime.Mldsa87.Ideal
