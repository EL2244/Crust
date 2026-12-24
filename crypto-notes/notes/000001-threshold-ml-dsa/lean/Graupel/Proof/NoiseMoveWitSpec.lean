import Graupel.Statement.Circuit.LastStage
noncomputable section
namespace Graupel.Proof.Noise.Moves
open Finset Graupel.Proof.Rows
open Graupel.RingOk (X)

def Digits : Prop := (∀ (n : Name) l s f, l ≤ n.shape.2.1 → s ≤ n.shape.2.2.1 → ∃ D : Fin n.rows.length → RingSk,
    Cuts n l s f D ∧ ∀ g : Fin n.rows.length, Rounded (D g) ((n.moduli l).getD g 1)) ∧
  ∀ (q : ℕ) (x : RingSk), 0 < q → ∃ r c, Rounded r q ∧ x - r = q * c
def Runnable : Prop := ∀ (G : Ground) (ws : ℕ → Wire),
  (∀ x (n : Name) s, (ws x).Settled → (ws x).sub = false → n.shape.1 ≠ .square → (ws x).level ≤ n.shape.2.1 →
    s ≤ n.shape.2.2.1 → ∃ o, o.special = s ∧ (Step.image x n).Runs G ws o) ∧
  (∀ t (n : Name) l s e, n.shape.1 = .square → l ≤ n.shape.2.1 → s ≤ n.shape.2.2.1 → (∀ j ∈ (Step.product t n).inputs,
    (ws j).Settled ∧ (ws j).sub = false ∧ l ≤ (ws j).level ∧ (ws j).e = e ∧ (ws j).claim.Flat) →
    ∃ o, (o.level, o.special, o.e) = (l, s, e) ∧ (Step.product t n).Runs G ws o) ∧
  (∀ (t : List (ℕ × RingSk)) k0 l s e b, l ≤ 29 → s ≤ 5 →
    (∀ j ∈ t, l ≤ (ws j.1).level ∧ (ws j.1).special = s ∧ (ws j.1).e = e ∧ (ws j.1).sub = b) →
    ∃ o, (o.level, o.special, o.e, o.sub) = (l, s, e, b) ∧ (Step.sum t k0).Runs G ws o) ∧
  (∀ x k, (ws x).Settled → ∃ o, (Step.widen x k).Runs G ws o) ∧
  (∀ x s, (ws x).Settled → s ≤ 5 → ∃ o, o.special = s ∧ (Step.extend x).Runs G ws o) ∧
  ∀ x d, d ≤ (ws x).level → ∃ o, (Step.down x (ws x).e (ws x).level d).Runs G ws o

def keyBound (F : ℚ) (i : Fin 17) (L : ℕ) : ℚ := let x := derived i; let n := Name.dealt x.2.1
  ((specials x.1.2.2.1).prod : ℕ) / ((dropped L (L - x.1.2.1)).prod : ℕ) * (x.2.2.1 * 14006991 +
    (F + (x.2.2.1 - 1 : ℕ) * 21723) * (((n.moduli L).sum : ℕ) * 7396816 / ((specials n.shape.2.2.1).prod : ℕ))) + 14006991
def Levels : Prop := (∀ i, keyBound 1358 i (derived i).2.2.2 ≤ 14793632) ∧
  ∀ i ≠ 10, 14793632 < keyBound (1 / 2) i ((derived i).2.2.2 - 1)
end Graupel.Proof.Noise.Moves
