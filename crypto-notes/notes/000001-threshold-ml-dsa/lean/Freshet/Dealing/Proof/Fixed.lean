import Common.OracleGames.Proof.Mean
import Common.Hops.Proof.LawVia
import Common.Tools.Prog
/-! # Games that agree at every fixed oracle

Two programs whose laws agree at every fixed oracle have one law when the oracles are drawn as they are called
(`Common.averaged`, both ways). Hosts that differ by calls whose answers they drop agree at every fixed oracle, and so do
the games that serve an adversary with them. -/
noncomputable section
namespace Freshet.Dealing
open Common Classical
open scoped ENNReal
variable {Z Q α β σ : Type} {V : Z → Type} {R : Q → Type}

/-- **Programs that agree at every fixed oracle agree under drawn oracles.** -/
theorem lazy_eq_of_fixed [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {p p' : Prog Z V α}
    (h : ∀ g, fixed g p = fixed g p') : lazy ν p (fun _ => none) = lazy ν p' (fun _ => none) := by
  ext a
  have le : ∀ (q q' : Prog Z V α), (∀ g, fixed g q = fixed g q') →
      lazy ν q (fun _ => none) a ≤ lazy ν q' (fun _ => none) a := fun q q' hq => by
    have := averaged Z α α V ν q q' (fun b => if b = a then 1 else 0) (fun b => if b = a then 1 else 0)
      (fun g => by rw [hq g])
    simpa [mul_ite, mul_one, mul_zero, tsum_ite_eq] using this
  exact le_antisymm (le p p' h) (le p' p fun g => (h g).symm)

/-- **Serving with hosts that agree at a fixed oracle.** -/
theorem fixed_serve_eq (g : (z : Z) → V z) {h h' : (x : Q) → σ → Prog Z V (R x × σ)}
    (hh : ∀ x s {γ : Type} (k : R x × σ → Prog Z V γ), fixed g (h x s >>= k) = fixed g (h' x s >>= k))
    (A : Prog Q R α) (s : σ) (f : α × σ → Prog Z V β) :
    fixed g (A.serve h s >>= f) = fixed g (A.serve h' s >>= f) := by
  induction A generalizing s with
  | ret a => rfl
  | draw l k ih =>
    show fixed g ((Prog.draw l fun b => (k b).serve h s) >>= f) = fixed g ((Prog.draw l fun b => (k b).serve h' s) >>= f)
    simp only [Hop.fixed_bind]
    show (l.bind fun b => fixed g ((k b).serve h s)).bind _ = (l.bind fun b => fixed g ((k b).serve h' s)).bind _
    simp only [PMF.bind_bind, ← Hop.fixed_bind]
    exact congrArg _ (funext fun b => ih b s)
  | ask x k ih =>
    show fixed g (((h x s).bind fun r => (k r.1).serve h r.2).bind f) =
      fixed g (((h' x s).bind fun r => (k r.1).serve h' r.2).bind f)
    rw [Prog.bind_assoc, Prog.bind_assoc]
    calc fixed g ((h x s).bind fun r => ((k r.1).serve h r.2).bind f)
        = (fixed g (h x s)).bind (fun r => fixed g (((k r.1).serve h r.2).bind f)) := Hop.fixed_bind _ _ _
      _ = (fixed g (h x s)).bind (fun r => fixed g (((k r.1).serve h' r.2).bind f)) := by
          congr 1; funext r; exact ih r.1 r.2
      _ = fixed g ((h x s).bind fun r => ((k r.1).serve h' r.2).bind f) := (Hop.fixed_bind _ _ _).symm
      _ = fixed g ((h' x s).bind fun r => ((k r.1).serve h' r.2).bind f) := hh x s _
end Freshet.Dealing
