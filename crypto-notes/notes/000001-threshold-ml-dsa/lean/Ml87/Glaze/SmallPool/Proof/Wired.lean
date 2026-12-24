import Ml87.Glaze.SmallPool.Proof.Counts
-- At the constants of ML-DSA-87.
/-! # The gates, read as sets of bits: a finite check -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine.Squares
open Finset hiding image

/-- The set of sources whose bits a wire multiplies after `s` rounds, where this is known. -/
def knownOn (b : List (Wire × List ℕ)) (G : ℕ → List Gate) : ℕ → Wire → Option ℕ
  | 0, u => match b.lookup u with | some [] => some 0 | some [i] => some (2 ^ i) | some [i, j] => some (2 ^ i ||| 2 ^ j) | _ => none
  | s + 1, u => match (G (s + 1)).zipIdx.find? (·.1.out = u) with
    | some (.and a c _, _) => do pure ((← knownOn b G s a) ||| (← knownOn b G s c))
    | some _ => none
    | none => knownOn b G s u
abbrev known (n : ℕ) (w : Bool) (x : Shape) := knownOn (born n w x) (gates n w x)
/-- The place of a wire among the gates of a round. -/
def placeIn (n : ℕ) (w : Bool) (x : Shape) (s : ℕ) (u : Wire) : Option ℕ := ((gates n w x s).zipIdx.find? (·.1.out = u)).map (·.2)
/-- What the finite check shows of the gates. -/
def Wired (n : ℕ) (w : Bool) (x : Shape) : Prop := let h := half n; let R := depth n x; let a := joinRound n x - 1; let b := 2 - (x.l && x.h).toNat
  (∀ y ∈ born n w x, ∀ i ∈ y.2, i < sources n w) ∧ a < R ∧ b < R ∧
  (∀ i < h, known n w x R (entry i) = some (2 ^ (i + 1) - 1)) ∧ known n w x a (entry (h - 1)) = some (2 ^ h - 1) ∧
  (∀ i < n - h, known n w x a (entry (h + i)) = some ((2 ^ (i + 1) - 1) <<< h)) ∧
  (∀ S < 2 ^ (3 + w.toNat), known n w x R (high S) = some (S <<< (n + 3)) ∧ known n w x b (high S) = some (S <<< (n + 3))) ∧ (∀ I < 8, known n w x b (low I) = some (I <<< n)) ∧
  (∀ s < R, ∀ g ∈ gates n w x (s + 1), (g.out = .join → s = a ∧ g matches .join) ∧ ∀ I < 8, g.out = .term I → s = b ∧ g matches .term _) ∧
  (placeIn n w x (a + 1) .join).isSome ∧ ∀ I ∈ Icc 1 7, (placeIn n w x (b + 1) (.term I)).isSome
set_option synthInstance.maxSize 2048 in
instance (n w x) : Decidable (Wired n w x) := by unfold Wired; dsimp only; infer_instance
theorem wired4 : ∀ w c l h t : Bool, ¬ (c ∧ t) → Wired 4 w (flags c l h t) := by decide +kernel
theorem wired5 : ∀ w c l h t : Bool, ¬ (c ∧ t) → Wired 5 w (flags c l h t) := by decide +kernel
theorem wired6 : ∀ w c l h t : Bool, ¬ (c ∧ t) → Wired 6 w (flags c l h t) := by decide +kernel
theorem wired7 : ∀ w c l h t : Bool, ¬ (c ∧ t) → Wired 7 w (flags c l h t) := by decide +kernel
theorem wired8 : ∀ w c l h t : Bool, ¬ (c ∧ t) → Wired 8 w (flags c l h t) := by decide +kernel
theorem wired9 : ∀ w c l h t : Bool, ¬ (c ∧ t) → Wired 9 w (flags c l h t) := by decide +kernel
theorem wired10 : ∀ w c l h t : Bool, ¬ (c ∧ t) → Wired 10 w (flags c l h t) := by decide +kernel
theorem wired11 : ∀ w c l h t : Bool, ¬ (c ∧ t) → Wired 11 w (flags c l h t) := by decide +kernel
theorem wired12 : ∀ w c l h t : Bool, ¬ (c ∧ t) → Wired 12 w (flags c l h t) := by decide +kernel
theorem wired13 : ∀ w c l h t : Bool, ¬ (c ∧ t) → Wired 13 w (flags c l h t) := by decide +kernel
theorem wired14 : ∀ w c l h t : Bool, ¬ (c ∧ t) → Wired 14 w (flags c l h t) := by decide +kernel
theorem wired15 : ∀ w c l h t : Bool, ¬ (c ∧ t) → Wired 15 w (flags c l h t) := by decide +kernel
theorem wired16 : ∀ w c l h t : Bool, ¬ (c ∧ t) → Wired 16 w (flags c l h t) := by decide +kernel
theorem wired17 : ∀ w c l h t : Bool, ¬ (c ∧ t) → Wired 17 w (flags c l h t) := by decide +kernel
theorem wired18 : ∀ w c l h t : Bool, ¬ (c ∧ t) → Wired 18 w (flags c l h t) := by decide +kernel
theorem wired19 : ∀ w c l h t : Bool, ¬ (c ∧ t) → Wired 19 w (flags c l h t) := by decide +kernel
theorem wired20 : ∀ w c l h t : Bool, ¬ (c ∧ t) → Wired 20 w (flags c l h t) := by decide +kernel
theorem wired21 : ∀ w c l h t : Bool, ¬ (c ∧ t) → Wired 21 w (flags c l h t) := by decide +kernel
theorem wired22 : ∀ w c l h t : Bool, ¬ (c ∧ t) → Wired 22 w (flags c l h t) := by decide +kernel
theorem wired23 : ∀ w c l h t : Bool, ¬ (c ∧ t) → Wired 23 w (flags c l h t) := by decide +kernel
theorem wired {n} (w) {x : Shape} (h₁ : 4 ≤ n) (h₂ : n ≤ 23) (h : ¬ (x.c ∧ x.t)) : Wired n w x := by
  show Wired n w (flags x.c x.l x.h x.t)
  interval_cases n
  exacts [wired4 _ _ _ _ _ h, wired5 _ _ _ _ _ h, wired6 _ _ _ _ _ h, wired7 _ _ _ _ _ h, wired8 _ _ _ _ _ h, wired9 _ _ _ _ _ h, wired10 _ _ _ _ _ h, wired11 _ _ _ _ _ h, wired12 _ _ _ _ _ h, wired13 _ _ _ _ _ h, wired14 _ _ _ _ _ h, wired15 _ _ _ _ _ h, wired16 _ _ _ _ _ h, wired17 _ _ _ _ _ h, wired18 _ _ _ _ _ h, wired19 _ _ _ _ _ h, wired20 _ _ _ _ _ h, wired21 _ _ _ _ _ h, wired22 _ _ _ _ _ h, wired23 _ _ _ _ _ h]

end Glaze.Game.Joined.OnEngine.Squares
