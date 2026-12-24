import Common.Seeded
/-! # Controls for the assumptions of `Common/Seeded`: statements

A reduction only gains from an easier problem, and a claim on a problem that nobody can win says nothing. So each problem is
tested both ways: a sound primitive is told by no program, and a broken one is seen. -/
noncomputable section
namespace Common.Ladder.Problems

/-- Nobody tells a program from itself, and the sign says which side the test accepts. -/
def Tells : Prop := (∀ (Q β : Type) (R : Q → Type) (E : Env Q R) (p : Prog Q R β) D, tell E p p D = 0) ∧
  tell .closed (pure true) (pure false) (fun b => pure (b = true)) = 1 ∧
  tell .closed (pure false) (pure true) (fun b => pure (b = true)) = -1
/-- A generator that gives its seed back is perfect, so the seed is uniform. A constant one and one that repeats its seed are seen. -/
def Generators : Prop :=
  (∀ (Q K : Type) (R : Q → Type) [Fintype K] [Nonempty K] (E : Env Q R) D, prg (K := K) E pure (unif K) D = 0) ∧
  prg (K := Bool) .closed (fun _ => pure false) (unif Bool) (fun y => pure (y = false)) = 1 / 2 ∧
  prg (K := Bool) .closed (fun k => pure (k, k)) (unif (Bool × Bool)) (fun y => pure (y.1 = y.2)) = 1 / 2
/-- The one-time pad on one bit. -/
def pad (k m : Bool) : PMF Bool := pure (xor k m)
/-- Circular security: uniform ciphertexts and one pad on a fixed message are perfect. A pad on its own key is seen, and so
are two pads under the one key. -/
def Circles : Prop :=
  (∀ (Q K M C : Type) (R : Q → Type) [Fintype C] [Nonempty C] (E : Env Q R) (N : ℕ) (key : PMF K) (f : Fin N → K → M) D,
    circular E key (fun _ _ => unif C) f D = 0) ∧
  (∀ (Q : Type) (R : Q → Type) (E : Env Q R) m D, circular (N := 1) E (unif Bool) pad (fun _ _ => m) D = 0) ∧
  circular (N := 1) .closed (unif Bool) pad (fun _ k => k) (fun c => pure (c 0 = false)) = 1 / 2 ∧
  circular (N := 2) .closed (unif Bool) pad (fun _ _ => false) (fun c => pure (c 0 = c 1)) = 1 / 2
/-- The seed of a world is uniform. With fixed functions the world is `World.plain`, and the verifier on a named key reads the
matrix that its seed expands to. -/
def Expands : Prop := (∀ S : Seeded, (S.world.env.law S.world.matrix).map Prod.fst = unif Rho) ∧
  ∀ H expandA, (Seeded.plain H expandA).world = .plain H expandA ∧ ∀ ω rho t1 msg s,
    (Seeded.plain H expandA).accepts ω rho t1 msg s = accepts (fun x => pure (H x)) ω ⟨rho, expandA rho, t1⟩ msg s
/-- MSIS at the published bound counts no value past the bound, in either part. -/
def PublishedMsis : Prop := ∀ (W : World) (y : Rho × Mat → Vec 5 Fq × Vec 6 Fq),
  (∀ a, 1048184 < size (centred (y a).1) ∨ 1048184 < size (centred (y a).2)) → W.msisPublished (fun a => pure (y a)) = 0
end Common.Ladder.Problems
