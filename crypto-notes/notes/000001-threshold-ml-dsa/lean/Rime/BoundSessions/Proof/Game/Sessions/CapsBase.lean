import Common.Hops.Proof.Eval
import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Common.Tools.Prog
import Rime.Model.Protocol
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
import Rime.Proof.Oracle.Lifted.Base
import Shared.Circuit.Base1
import Shared.Shell.Base
import Shared.Shell.Base.Via
noncomputable section
namespace Rime.BoundSessions.Model.Caps
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {ρ : Row} {G : Setting}

abbrev Notes (G : Setting) := List (Dig × Party G × Note G)
theorem under_append (l l' : Notes G) (gid : Dig) : under (l ++ l') gid = under l gid ++ under l' gid := by
  simp [under]
theorem contents_append (l l' : List (Party G × Note G)) : sessionIds (l ++ l') = sessionIds l ∪ sessionIds l' := by
  simp [sessionIds, List.filterMap_append]
theorem mem_under {l : Notes G} {gid : Dig} {y : Party G × Note G} : y ∈ under l gid ↔ (gid, y) ∈ l := by
  simp only [under, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨h, rfl⟩, rfl⟩; exact h
  · exact fun h => ⟨_, ⟨h, rfl⟩, rfl⟩
theorem mem_contents {l : List (Party G × Note G)} {c : Dig} : c ∈ sessionIds l ↔ ∃ j S msg, (j, Note.bind S c msg) ∈ l := by
  simp only [sessionIds, List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨⟨j, n⟩, h, e⟩
    cases n <;> simp only [Option.some.injEq, reduceCtorEq] at e
    subst e; exact ⟨_, _, _, h⟩
  · rintro ⟨j, S, msg, h⟩; exact ⟨_, h, rfl⟩

theorem count_party {β : Type} (l : List (Fin ρ.n × β)) (j : Fin ρ.n) :
    l.countP (·.1 = j) = (l.map (·.1)).countP (· = j) := by
  rw [List.countP_map]; rfl
theorem parties_set {β : Type} (l : List (Fin ρ.n × β)) {m : ℕ} {j : Fin ρ.n} {a : β} (b : β) (h : l[m]? = some (j, a)) :
    (l.set m (j, b)).map (·.1) = l.map (·.1) := by
  rw [List.map_set]
  refine List.ext_getElem? fun i => ?_
  rw [List.getElem?_set]
  split
  · next e =>
    subst e
    obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 h
    simp [lt, e]
  · rfl
theorem fixed_leaves {Z α : Type} {V : Z → Type} (g : (z : Z) → V z) {P : α → Prop} {p : Prog Z V α} (l : Leaves P p) :
    ∀ a ∈ (fixed g p).support, P a := by
  induction p with
  | ret a => intro b hb; rw [show fixed g (Prog.ret a) = PMF.pure a from rfl] at hb; simp at hb; exact hb ▸ l
  | draw p k ih =>
    intro b hb
    obtain ⟨c, -, hc⟩ := (PMF.mem_support_bind_iff _ _ _).1 hb
    exact ih c (l c) b hc
  | ask x k ih => exact ih _ (l _)
end Rime.BoundSessions.Model.Caps
