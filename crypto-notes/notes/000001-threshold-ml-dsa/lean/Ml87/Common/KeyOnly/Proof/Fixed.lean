import Ml87.Common.KeyOnly.Statement
import Common.Laws
import Ml87.Common.Tools.Encoding
import Ml87.Common.Tools.Mean
-- A copy of `Common.KeyOnly.Proof.Fixed` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The games under one fixed function in place of the hash -/
noncomputable section
namespace Common.KeyOnly
open Classical Function
open scoped ENNReal
variable {α β σ τ : Type}

section Fixed
variable {Z : Type} {V : Z → Type} (g : (z : Z) → V z)
theorem fixed_bind (p : Prog Z V α) (f : α → Prog Z V β) : fixed g (p >>= f) = (fixed g p).bind fun a => fixed g (f a) := by
  induction p with
  | ret a => exact (PMF.pure_bind a fun a => fixed g (f a)).symm
  | draw p k ih => simp only [bind_eq, Prog.bind, fixed, PMF.bind_bind] at *; simp only [ih]
  | ask x k ih => exact ih _
theorem fixed_pure (a : α) : fixed g (pure a : Prog Z V α) = .pure a := rfl
theorem fixed_map (f : α → β) (p : Prog Z V α) : fixed g (f <$> p) = (fixed g p).map f := by
  rw [map_eq_pure_bind, fixed_bind]; rfl
theorem fixed_call (x : Z) : fixed g (call x) = .pure (g x) := rfl
theorem fixed_sample (p : PMF α) : fixed g (sample p : Prog Z V α) = p := PMF.bind_pure p
theorem fixed_via {Z' : Type} {V' : Z' → Type} (h : (z : Z') → Prog Z V (V' z)) (g' : (z : Z') → V' z)
    (e : ∀ z, fixed g (h z) = .pure (g' z)) (p : Prog Z' V' α) : fixed g (p.via h) = fixed g' p := by
  induction p with
  | ret a => rfl
  | draw p k ih => simp only [Prog.via, fixed, ih]
  | ask x k ih => rw [Prog.via, ← bind_eq, fixed_bind, e, PMF.pure_bind, ih]; rfl
/-- A property of states that the host keeps holds at the end of each run. -/
theorem fixed_keeps {Q : Type} {R : Q → Type} (h : (x : Q) → σ → Prog Z V (R x × σ)) (J : σ → Prop)
    (hJ : ∀ x s, J s → ∀ r ∈ (fixed g (h x s)).support, J r.2) (p : Prog Q R α) (s : σ) (hs : J s) :
    ∀ r ∈ (fixed g (p.serve h s)).support, J r.2 := by
  induction p generalizing s with
  | ret a => intro r hr; rw [Prog.serve, fixed, PMF.mem_support_pure_iff] at hr; exact hr ▸ hs
  | draw p k ih =>
    intro r hr; rw [Prog.serve, fixed, PMF.mem_support_bind_iff] at hr
    obtain ⟨b, -, hr⟩ := hr; exact ih b s hs r hr
  | ask x k ih =>
    intro r hr; rw [Prog.serve, ← bind_eq, fixed_bind, PMF.mem_support_bind_iff] at hr
    obtain ⟨b, hb, hr⟩ := hr; exact ih b.1 b.2 (hJ x s hs b hb) r hr
end Fixed

variable (g : Bytes → Out)
/-- The function `g` with the table written over it. -/
def laid (T : Table) (x : Bytes) : Out := (T x).getD (g x)
theorem fixed_read (T : Table) (x : Bytes) : fixed (V := fun _ => Out) g (read T x) = .pure (laid g T x) := by
  unfold read laid; cases T x <;> rfl
def muOf (f : Bytes → Out) (pk : PK) (msg : Bytes) : Bytes := take 64 (f (take 64 (f pk.encode) ++ msg))
/-- The verdict of the stock verifier under the function `f`. -/
def acc (f : Bytes → Out) (pk : PK) (msg : Bytes) (s : Sig) : Prop :=
  (size (centred s.z) < 524288 - 120 ∧ s.ct = take 64 (f (muOf f pk msg ++ w1Encode fun i => useHint (s.h i)
    ((pk.A.app s.z - scale (sampleInBall (f s.ct)) fun i => ((pk.t1 i).val * 2 ^ 13 : Fq)) i)))) ∧ weight s.h ≤ 75
section Reads
variable {g} {h : Bytes → P Out} {f : Bytes → Out} (e : ∀ x, fixed (V := fun _ => Out) g (h x) = .pure (f x))
include e
theorem fixed_digest (pk : PK) (msg : Bytes) : fixed (V := fun _ => Out) g (digest h pk msg) = .pure (muOf f pk msg) := by
  simp only [digest, fixed_bind, e, PMF.pure_bind, fixed_pure, muOf]
theorem fixed_accepts (pk : PK) (msg : Bytes) (s : Sig) :
    fixed (V := fun _ => Out) g (accepts h 75 pk msg s) = .pure (acc f pk msg s) := by
  simp only [accepts, verify, recompute, fixed_bind, fixed_digest e, e, PMF.pure_bind, fixed_pure, acc]
end Reads
end Common.KeyOnly
