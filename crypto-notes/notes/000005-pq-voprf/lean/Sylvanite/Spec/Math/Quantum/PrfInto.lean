import Sylvanite.Spec.Math.Quantum.PrfFirst
/-! An experiment on part of an oracle, as an experiment on the whole. -/
open ENNReal
namespace Sylvanite.Quantum
open Sylvanite.Comp hiding pure
variable {Q Q' Y : Type} {R : Q → Type} {R' : Q' → Type} {RY : Y → Type} {M : Reg Q}
/-- Each input of `Q` stands for its own input of `Q'`. -/
structure Into (R : Q → Type) (R' : Q' → Type) where
  img : ∀ q, Σ x, R' x ≃ R q
  inj : ∀ q q', (img q).1 = (img q').1 → q = q'

namespace Into
variable (J : Into R R')

def up (q : Q) : Comp Q' R' (R q) := (J.img q).2 <$> ask (J.img q).1
def pull (H : ∀ q, R' q) (q : Q) : R q := (J.img q).2 (H (J.img q).1)
variable [DecidableEq Q']

@[reducible] def reg (M : Reg Q) : Reg Q' := ⟨M.W, M.D.image fun q => (J.img q).1, M.init⟩

def query (q : Query R M) : Query R' (J.reg M) where
  at' w := (q.at' w).map fun c => (J.img c).1
  σ H := q.σ (J.pull H)
  dom w x h := by
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 h
    exact Finset.mem_image_of_mem _ (q.dom w c hc)
  reads H H' w h := q.reads _ _ w fun c e => by rw [pull, pull, h _ (by rw [e]; rfl)]
  keeps H w := by rw [q.keeps]

def step : ∀ x : Op R M ⊕ (Q ⊕ Y),
    Prog R' (J.reg M) (Q' ⊕ Y) (SumR R' RY) (SumR OpR (SumR R RY) x)
  | .inl (.act I) => ask (Q := Op R' (J.reg M) ⊕ (Q' ⊕ Y)) (R := SumR OpR (SumR R' RY)) (.inl (.act I))
  | .inl (.query q) =>
      ask (Q := Op R' (J.reg M) ⊕ (Q' ⊕ Y)) (R := SumR OpR (SumR R' RY)) (.inl (.query (J.query q)))
  | .inr (.inl q) => liftR (liftL (J.up q))
  | .inr (.inr y) => ask (Q := Op R' (J.reg M) ⊕ (Q' ⊕ Y)) (R := SumR OpR (SumR R' RY)) (.inr (.inr y))

/-- The experiment on the larger oracle. -/
def exp (c : Exp R M Y RY) : Exp R' (J.reg M) Y RY := c.subst J.step

end Into
end Sylvanite.Quantum
