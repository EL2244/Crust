import Graupel.Keygen.Joins.Statement.Solvers
import Graupel.Keygen.Joins.Proof.Wire.Costs
import Graupel.Keygen.Joins.Proof.Wire.Opens
/-! # The calls of the solvers in rounds 23 to 32 -/
noncomputable section
namespace Graupel.Keygen.Links.Joins
open Classical Finset Function Common Whole _root_.Graupel.Keygen.Joins
open Graupel.Proof.Whole (costs_add costs_map costs_then costs_ite costs_serve costs_of_calls)
open Counts (Weighs Rates weighs_oracles reads paid weighs_below weighs_toPair weighs_toOwn weighs_toErrors weighs_toHash makes)
variable {Λ : Tools} {T N : ℕ} {C : Finset Party} {loads : Table → Prop} {α : Type} {F : After Λ.Hist α} {k l : ℕ}

theorem _root_.Graupel.Keygen.Joins.Later.counts : Later.Counts := fun _ _ _ _ _ _ h x s => (h x s).law
theorem weighs_all {A : Adversary Λ T N C loads F} {qH q M : ℕ} (h : Counted A qH q M) (hk : F.Moves k) (hl : F.Ends l) (W : Rates) {j : ℕ}
    (f : W.Fits j k) (one : W.ora = 1) : Weighs W.weight (atop A) (qH + W.G * q + k * M + l) := by
  have up {β : Type} {p : Prog Oracle Oracle.Ans β} {m} (u : p.Calls (fun _ => true) m) : Weighs (W.weight (Λ := Λ)) (onOracles Λ p) m :=
    weighs_oracles (fun _ => one.le) ((costs_of_calls (d := 1) u.law fun _ => le_rfl).mono (one_mul m).le)
  refine (costs_add (costs_serve (fun x ⟨b, s, g, e⟩ => ?_) (weighs_counted h 1 W.G k) _) fun _ => costs_map (up (hl ..))).mono (by simp)
  rcases x with (x | z | x | ⟨i, o⟩) | σ
  · exact costs_map (costs_map (up (hk x e)))
  · exact ⟨one.le, fun _ => trivial⟩
  · exact ⟨le_rfl, fun _ => trivial⟩
  · exact costs_map (costs_ite (fun _ => trivial) (costs_map ((W.rated ..).step f o)))
  · exact costs_ite (fun _ => trivial) fun _ _ => trivial
theorem solvers : Solvers := fun Λ T N C loads α F A qH q M h k l big hk hl => by
  have o : Weighs (reads 1 0 0 0) (opened A) (qH + q + k * M + l) := below_atop A ▸ costs_map (costs_serve weighs_below
    ((weighs_all h hk hl (paid 1 0 0 0) (j := 1) (by simp [Rates.Fits, paid]; omega) rfl).mono (by simp [paid])) _)
  have p {b d e j n} (f : (paid 0 b d e).Fits j n) : Weighs (reads 0 b d e) (opened A) (n * M) :=
    below_atop A ▸ costs_map (costs_serve weighs_below ((weighs_atop h.2.1 h.2.2 _ f rfl).mono (by simp [paid])) _)
  exact ⟨makes (weighs_toPair o) (weighs_toPair (p (j := 256) (by simp [Rates.Fits, paid]))),
    makes (weighs_toOwn o) (weighs_toOwn (one_mul M ▸ p (j := 1) (by simp [Rates.Fits, paid]))),
    makes (weighs_toErrors o) (weighs_toErrors (one_mul M ▸ p (j := 1) (by simp [Rates.Fits, paid]))),
    (weighs_toHash o).calls fun _ => le_rfl⟩
end Graupel.Keygen.Links.Joins
