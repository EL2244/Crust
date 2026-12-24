import Aggregate.Built.Proof.OnCalls
import Aggregate.High.Statement
import Aggregate.RingForm.Statement
/-! The rule on salts in two more forms, as in `Built.Printed`. -/
noncomputable section
namespace Aggregate
open Aggregate.Iop

/-- A player of the inner game that names `q` lists by classical requests passes under a salt of a fixed set `X` with chance at most `q`
times the share of `X`, with the ring digest and near category 3. This fails if the player may pick the salt. -/
def Salted : Prop := ∀ (X : Finset KeyLists.Salt) (q : ℕ),
  (∀ F b (Z : (RingForm.form F b Built.onRequest).Player _), (∀ z K T s, (Z.plays z K T s).Calls (fun _ => true) q) →
    Z.wins (fun h (y : (RingForm.form F b Built.onRequest).Candidate) => y.Passes h ∧ y.sub.salt ∈ X) ≤ q * (X.card / 2 ^ 448)) ∧
  ∀ F E b (Z : (High.form F E b).Player _), (∀ z K T s, (Z.plays z K T s).Calls (fun _ => true) q) →
    Z.wins (fun h (y : (High.form F E b).Candidate) => y.Passes h ∧ y.sub.salt ∈ X) ≤ q * (X.card / 2 ^ 448)

theorem salted : Salted := fun X q => by
  have c : (Nat.card KeyLists.Salt : ℝ) = 2 ^ 448 := by
    rw [show Nat.card KeyLists.Salt = 256 ^ 56 from
      (Nat.card_fun (α := Fin 56) (β := Fin 256)).trans (by rw [Nat.card_fin, Nat.card_fin]), Nat.cast_pow,
      show ((256 : ℕ) : ℝ) = 2 ^ 8 by norm_num, ← pow_mul]
  refine ⟨fun F b Z hq => ?_, fun F E b Z hq => ?_⟩
  · have := Built.listed_le Z (fun h (y : (RingForm.form F b Built.onRequest).Candidate) => y.Passes h ∧ y.sub.salt ∈ X) X q
      (fun h y w => w.1.1.1.elim (⟨_, ·, w.2⟩) (⟨_, ·, w.2⟩)) hq
    rw [Fintype.card_eq_nat_card] at this
    exact c ▸ this
  · have := Built.listed_le Z (fun h (y : (High.form F E b).Candidate) => y.Passes h ∧ y.sub.salt ∈ X) X q
      (fun h y w => ⟨_, w.1.1.1, w.2⟩) hq
    rw [Fintype.card_eq_nat_card] at this
    exact c ▸ this
end Aggregate
