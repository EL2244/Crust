import Graupel.Adaptive.Keygen.Statement.Committees
import Graupel.Adaptive.Keygen.Witness.ManySpec
/-! # Many committees: the game holds that of each committee, and T falls void a key

An adversary of Many wins at least as often in each committee of this game, so the relay of Witness/NetSpec reaches a store there.
Falls are served with no cap, T falls in a committee end all wins under its keys, and earlier falls in another committee do not lower a chance.
No claim plays two committees to a store or a machine that sits in two committees, and Won states no count. -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Committees.Control
open Classical Finset Function Common Common.Threshold
variable {K : ℕ} (T N : Fin K → ℕ) (D : Tape) {E : Evaluator} (F : Primitives E) (k : Fin K)

/-- The moves of Many as moves in committee k. The layer keeps the cap on falls. -/
def capped : (x : Many.Move (T k) (N k) F) → List Party → Prog (Move T N F) (Move.Ans T N D F) (x.Ans (T k) (N k) D F × List Party)
  | .fall i, L => if Many.Falls (T k) (N k) L i then (·, L ++ [i]) <$> call (R := Move.Ans T N D F) ⟨k, .fall i⟩ else pure (none, L)
  | x, L => (·, L) <$> call (R := Move.Ans T N D F) ⟨k, x⟩
def embedded (A : Many.Adversary (T k) (N k) D F) : Adversary T N D F := fun z =>
  (fun r => (k, r.1)) <$> (A (reading (N k) z)).serve (capped T N D F k) []
def Each (p : ∀ K (T N : Fin K → ℕ) (_ : Table → Prop) (D : Tape) (E : Evaluator) (_ : Primitives E) (_ : Count) (_ : ℕ), Fin K → Prop) : Prop :=
  ∀ K T N loads D E F c n k, 2 ≤ T k → T k ≤ N k → N k ≤ 128 → 1 ≤ n → p K T N loads D E F c n k
/-- **The game holds that of Many** in each committee. -/
def Contains : Prop := Each fun _ T N loads D _ F c n k => ∀ A,
  Many.forge (T k) (N k) loads D F c n A ≤ forge T N loads D F c n (embedded T N D F k A)
/-- **A store is reached and the game is won** in each committee, with no test on loading. -/
def Won : Prop := Each fun _ T N _ D _ F c n k => ∀ msg, 0 < forge T N (fun _ => True) D F c n
  (embedded T N D F k (Many.Control.embedded (T k) (N k) D F (Net.Control.forging (T k) (N k) D F ∅ 0 msg)))
/-- A fall is served whatever the number of earlier falls. -/
def Served : Prop := Each fun _ T N loads D _ F c n k => ∀ z (u : Halls T N loads D F c) (i : Party), i.val < N k → i ∉ (u k).1.2.1 →
  ∃ y u', answer T N loads D F c n z ⟨k, .fall i⟩ u = pure (some y, u') ∧ (u' k).1.2.1 = (u k).1.2.1 ++ [i]
/-- After the falls of T places of committee k, no forgery under one of its keys counts. -/
def Voids : Prop := Each fun _ T N loads D _ F c n k => ∀ (L : List Party) (B : Adversary T N D F), L.Nodup → (∀ i ∈ L, i.val < N k) →
  T k ≤ L.length → forge T N loads D F c n (fun z => do
    let _ ← L.mapM fun i => call (R := Move.Ans T N D F) ⟨k, .fall i⟩
    (fun r => (k, r.2)) <$> B z) = 0
/-- After any falls in another committee, an adversary of Many wins as often in committee k. -/
def Beside : Prop := Each fun _ T N loads D _ F c n k => ∀ j ≠ k, ∀ (L : List Party) A, Many.forge (T k) (N k) loads D F c n A ≤
  forge T N loads D F c n fun z => (L.mapM fun i => call (R := Move.Ans T N D F) ⟨j, .fall i⟩) >>= fun _ => embedded T N D F k A z
def Claims : Prop := Contains ∧ Won ∧ Served ∧ Voids ∧ Beside
end Graupel.Adaptive.Keygen.Committees.Control
