import Graupel.Adaptive.Keygen.Statement.Houses
import Graupel.Adaptive.Keygen.Witness.WholeSpec
/-! # Many committees on real messages: the game holds that of each committee, and T falls void a key

An adversary of Whole wins at least as often in each committee of this game, so the relay of WholeSpec reaches a store there, along
one path. Falls are served with no cap, and T falls in a committee end all wins under its keys. No claim plays two committees to a
store or a win after falls in another committee, and Won states no count. -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Houses.Control
open Classical Finset Function Common Common.Threshold Common.Channels
open Net (Seat)
variable {K : ℕ} (T N : Fin K → ℕ) (J : (k : Fin K) → Rounds.Joint (N k)) {E : Evaluator} (F : Primitives E) (n : ℕ) {K₀ : Type}
  (κ : Capsule K₀) (k : Fin K)

/-- The calls of Whole as moves in committee k. The layer keeps the cap on falls. -/
def capped : (x : Entire.Call (T k) (J k) F n κ) → List Party → Prog (Move T N J F n κ) (Move.Ans T N J F n κ) (x.Ans × List Party)
  | .fall j, L => if Many.Falls (T k) (N k) L j.party then (·, j.party :: L) <$> call (R := Move.Ans T N J F n κ) ⟨k, .fall j⟩ else pure (none, L)
  | x, L => (·, L) <$> call (R := Move.Ans T N J F n κ) ⟨k, x⟩
def embedded (A : Entire.Adversary (T k) (J k) F n κ) : Adversary T N J F n κ := fun y =>
  (fun r => ⟨k, r.1⟩) <$> (A (Committees.reading (N k) y.1, y.2 k)).serve (capped T N J F n κ k) []
def Each (p : ∀ K (_ N : Fin K → ℕ) (_ : (k : Fin K) → Rounds.Joint (N k)) (_ : Table → Prop) (E : Evaluator) (_ : Primitives E) (_ : Count)
    (_ _ : ℕ) (K₀ : Type) (_ : Capsule K₀), Fin K → Prop) : Prop :=
  ∀ K T N J loads E F c n Q K₀ [Fintype K₀] [Inhabited K₀] κ k, 2 ≤ T k → T k ≤ N k → N k ≤ 128 → p K T N J loads E F c n Q K₀ κ k
/-- **The game holds that of Whole** in each committee. -/
def Contains : Prop := Each fun _ T N J loads _ F c n Q _ κ k => ∀ A,
  Entire.forge (T k) (J k) loads F c n Q κ A ≤ forge T N J loads F c n Q κ (embedded T N J F n κ k A)
/-- **A store is reached and the game is won** in each committee, with fewer than T falls from round 24 on and no test on loading. -/
def Won : Prop := Each fun _ T N J _ _ F c n Q _ κ k => ∀ (z : Fin n) when msg, z.val = 0 → 1 ≤ Q → (∀ j, when j ≠ 23 ∧ when j ≠ 30) →
  #(Wire.Control.falling (N k) when) < T k →
  0 < forge T N J (fun _ => True) F c n Q κ (embedded T N J F n κ k (Entire.Control.forging (T k) (J k) F n κ z when msg))
/-- A fall is served whatever the number of earlier falls. -/
def Served : Prop := Each fun _ T N J loads _ F _ n Q _ κ k => ∀ d z (u : Halls T N J F n κ) (j : Seat (N k)), j.party ∉ (u k).1.2.1.2.2.1 →
  ∃ y u', answer T N J loads F n Q κ d z ⟨k, .fall j⟩ u = pure (some y, u') ∧ (u' k).1.2.1.2.2.1 = j.party :: (u k).1.2.1.2.2.1
/-- After the falls of T places of committee k, no forgery under one of its keys counts. -/
def Voids : Prop := Each fun _ T N J loads _ F c n Q _ κ k => ∀ (L : List (Seat (N k)))
  (B : _ → Prog (Move T N J F n κ) (Move.Ans T N J F n κ) (Rounds.Nonces (N k) × Forgery types)), L.Nodup → T k ≤ L.length →
  forge T N J loads F c n Q κ (fun y => do
    let _ ← L.mapM fun j => (fun _ => ()) <$> call (R := Move.Ans T N J F n κ) ⟨k, .fall j⟩
    (⟨k, ·⟩) <$> B y) = 0
def Claims : Prop := Contains ∧ Won ∧ Served ∧ Voids
end Graupel.Adaptive.Keygen.Houses.Control
