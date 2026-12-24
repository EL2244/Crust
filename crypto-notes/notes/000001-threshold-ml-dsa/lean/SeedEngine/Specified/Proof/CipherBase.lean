import SeedEngine.Specified.Statement.Cipher
import Common.Tools.Calls
import Common.Tools.StatDistBind
/-! Rules that ask for entries of a table: first facts. -/
noncomputable section
namespace SeedEngine.Specified
open Finset Function Classical Common

namespace Probe
variable {I V Q Q' : Type} {R : Q → Type} {R' : Q' → Type}

/-- The table with a fixed value at all entries that the rule does not ask for. -/
def trim [Nonempty V] (p : Probe I V) (t : I → V) : I → V := fun i => if i ∈ p.asked t then t i else Classical.arbitrary V

theorem asked_congr {p : Probe I V} {t t' : I → V} (h : ∀ j ∈ p.asked t, t' j = t j) : p.asked t' = p.asked t := by
  induction p with
  | stop => rfl
  | ask i k ih =>
    have e : t' i = t i := h i (mem_insert_self _ _)
    rw [asked, asked, e, ih (t i) fun j hj => h j (mem_insert_of_mem hj)]

theorem trim_agrees [Nonempty V] (p : Probe I V) (t : I → V) : ∀ j ∈ p.asked t, p.trim t j = t j := fun _ h => if_pos h

/-- A run whose calls a fixed table answers. -/
theorem run_via {get : I → Prog Q R V} {h : (x : Q) → Prog Q' R' (R x)} {t : I → V} (e : ∀ i, (get i).via h = pure (t i)) (p : Probe I V)
    (T : I → Option V) (hT : ∀ i v, T i = some v → v = t i) :
    (p.run get T).via h = pure fun i => if i ∈ p.asked t then some (t i) else T i := by
  induction p generalizing T with
  | stop => simp [run, asked]
  | ask i k ih =>
    rcases c : T i with _ | v
    · simp only [run, c, via_bind, e, pure_bind]
      rw [ih _ _ fun j v hv => ?_]
      · congr 1; funext j
        by_cases a : j = i
        · subst a; simp [asked]
        · simp [asked, a]
      · by_cases a : j = i
        · subst a; simpa using hv.symm
        · exact hT j v (by simpa [a] using hv)
    · obtain rfl := hT i v c
      simp only [run, c]
      rw [ih _ _ hT]
      congr 1; funext j
      by_cases a : j = i
      · subst a; simp [asked, c]
      · simp [asked, a]
end Probe

namespace Proof
/-- The switch from a permutation to a function, for the entries that a rule asks for. -/
def Switch : Prop := ∀ (Blk : Type) [Fintype Blk] [Nonempty Blk] (n : ℕ) (c : Fin n ↪ Blk) (p : Probe (Fin n) Blk) (cap : ℕ) (beyond : ℝ),
  p.Capped cap beyond → statDist ((unif (Equiv.Perm Blk)).map fun π => p.trim fun i => π (c i)) ((unif (Fin n → Blk)).map p.trim) ≤
    cap * (cap - 1) / 2 / Fintype.card Blk + beyond
end Proof

end SeedEngine.Specified
