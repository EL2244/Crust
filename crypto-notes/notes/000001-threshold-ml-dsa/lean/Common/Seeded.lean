import Common.Hardness
/-! # Worlds in which programs expand seeds, and further assumptions

A verifier that is handed a public key expands its seed `ρ` to the matrix. Games in which the adversary names keys
(lists of members, certified keys, aggregates) or influences `ρ` need this step, since a key with a matrix of the
adversary's choice is easy to forge under. -/
noncomputable section
namespace Common
open Classical Function
variable {Q A S T K M C β : Type} {R : Q → Type} {N : ℕ}

/-- The oracles with their environment, the way to call `H`, and the way to compute ExpandA. -/
structure Seeded where
  (Q : Type) (R : Q → Type) (env : Env Q R)
  (hash : Bytes → Prog Q R Out) (expand : Rho → Prog Q R Mat)
namespace Seeded
/-- The world whose matrix is ExpandA of a uniform seed. -/
def world (S : Seeded) : World :=
  ⟨S.Q, S.R, S.env, S.hash, do let rho ← sample (unif Rho); pure (rho, ← S.expand rho)⟩
/-- The verifier on a key `(ρ, t₁)` that anyone may name. -/
def accepts (S : Seeded) (ω : ℕ) (rho : Rho) (t1 : Vec 6 (Fin 1024)) (msg : Bytes) (s : Sig) : Prog S.Q S.R Prop := do
  Common.accepts S.hash ω ⟨rho, ← S.expand rho, t1⟩ msg s
variable {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))
/-- The distributions of ExpandA's values and of further oracles. -/
def withExpand : (x : Rho ⊕ Z) → PMF (Two (fun _ => Mat) V x) | .inl _ => unif Mat | .inr z => ν z
/-- `H` and ExpandA are random oracles, beside further ones. `Ladder.EmbedMatrix` ties this world to `World.romWith`. -/
def oracles : Seeded :=
  let W := World.romWith (withExpand ν)
  ⟨W.Q, W.R, W.env, W.hash, fun rho => call (R := Two (fun _ => Out) (Two (fun _ => Mat) V)) (.inr (.inl rho))⟩
/-- Both are fixed functions. -/
def plain (H : Bytes → Out) (expandA : Rho → Mat) : Seeded :=
  ⟨Empty, fun _ => Unit, .closed, fun x => pure (H x), fun rho => pure (expandA rho)⟩
end Seeded

/-! ## Further assumptions -/
/-- The common form of decision problems: tell a value that `real` gives from one that `ideal` gives. -/
def tell (E : Env Q R) (real ideal : Prog Q R β) (D : β → Prog Q R Prop) : ℝ := E.Pr (real >>= D) - E.Pr (ideal >>= D)
/-- A pseudorandom generator: tell the expansion of a uniform seed from a draw of the distribution that it stands for. -/
def prg [Fintype K] [Nonempty K] (E : Env Q R) (G : K → Prog Q R β) (ideal : PMF β) (D : β → Prog Q R Prop) : ℝ :=
  tell E (sample (unif K) >>= G) (sample ideal) D
/-- Circular security: tell `N` encryptions, under a key, of the functions `f i` of that key from uniform values. -/
def circular [Fintype C] [Nonempty C] (E : Env Q R) (key : PMF K) (enc : K → M → PMF C) (f : Fin N → K → M)
    (D : (Fin N → C) → Prog Q R Prop) : ℝ :=
  tell E (sample (do let k ← key; each N fun i => enc k (f i k))) (sample (unif _)) D
/-- MSIS at the published bound for strong unforgeability of ML-DSA-65 (ePrint 2017/916, equation 23). -/
abbrev World.msisPublished (W : World) := W.msis 1048184 1048184
end Common
