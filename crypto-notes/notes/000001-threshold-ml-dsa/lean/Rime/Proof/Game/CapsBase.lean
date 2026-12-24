import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Rime.Model.Game
import Rime.Proof.Oracle.Lifted.Base
import Shared.Circuit.Base1
import Shared.Shell.Base
import Shared.Shell.Base.Via
open Common.Hop
noncomputable section
namespace Rime.Model.Caps
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {ρ : Row} {W : World ρ.n} {G : Setting}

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

def Grows (s s' : State ρ W) : Prop := s.runs.map (·.1) <+: s'.runs.map (·.1) ∧ s.log <:+ s'.log
theorem Grows.refl (s : State ρ W) : Grows s s := ⟨List.prefix_refl _, List.suffix_refl _⟩
theorem count_party {β : Type} (l : List (Fin ρ.n × β)) (j : Fin ρ.n) :
    l.countP (·.1 = j) = (l.map (·.1)).countP (· = j) := by
  rw [List.countP_map]; rfl
theorem Grows.within {s s' : State ρ W} {k : Counts} {least : Prop} (h : Grows s s') (w : Within k least s') :
    Within k least s := by
  obtain ⟨⟨r, hr⟩, l, hl⟩ := h
  obtain ⟨a, ⟨j, hj, b, c⟩, d, e⟩ := w
  refine ⟨?_, ⟨j, hj, b, ?_⟩, ?_, fun gid => ?_⟩
  · have := congrArg List.length hr; simp at this; omega
  · rw [count_party] at c ⊢; rw [← hr, List.countP_append] at c; omega
  · rw [← hl, List.countP_append] at d; omega
  · obtain ⟨e₁, e₂⟩ := e gid
    rw [← hl, under_append] at e₁ e₂
    rw [List.countP_append] at e₁; rw [contents_append] at e₂
    exact ⟨by omega, (card_le_card subset_union_right).trans e₂⟩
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
theorem leaves_via {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop} (h : (x : Q) → Prog Q' R' (R x))
    {p : Prog Q R α} (l : Leaves P p) : Leaves P (p.via h) := by
  induction p with
  | ret a => exact l
  | draw p k ih => exact fun b => ih b (l b)
  | ask x k ih => exact leaves_bind (leaves_true (h x)) fun r _ => ih r (l r)
theorem fixed_leaves {Z α : Type} {V : Z → Type} (g : (z : Z) → V z) {P : α → Prop} {p : Prog Z V α} (l : Leaves P p) :
    ∀ a ∈ (fixed g p).support, P a := by
  induction p with
  | ret a => intro b hb; rw [show fixed g (Prog.ret a) = PMF.pure a from rfl] at hb; simp at hb; exact hb ▸ l
  | draw p k ih =>
    intro b hb
    obtain ⟨c, -, hc⟩ := (PMF.mem_support_bind_iff _ _ _).1 hb
    exact ih c (l c) b hc
  | ask x k ih => exact ih _ (l _)
theorem answer_grows (x : Tests) (y : Move ρ W) (s : State ρ W) : Leaves (fun r => Grows s r.2) (answer x y s) := by
  have same : Grows s s := Grows.refl s
  cases y with
  | name p => show Grows s _; split <;> exact same
  | start j =>
    simp only [answer]
    split
    · split
      · exact leaves_bind (leaves_true _) fun o _ => ⟨by simp, List.suffix_refl _⟩
      · exact same
    · exact same
  | deliver m r =>
    simp only [answer]
    split
    · next h => exact leaves_bind (leaves_true _) fun o _ => ⟨by rw [parties_set _ _ h], List.suffix_refl _⟩
    · exact same
  | recover j r =>
    simp only [answer]
    split
    · split
      · exact leaves_bind (leaves_true _) fun o _ => same
      · exact same
    · exact same
  | ack j gid =>
    simp only [answer]
    split
    · exact leaves_bind (leaves_true _) fun o _ => leaves_map _ fun _ => same
    · exact same
  | request m y =>
    simp only [answer]
    split
    · exact leaves_map _ fun _ => ⟨List.prefix_refl _, List.suffix_append _ _⟩
    · exact same
theorem answer_over (x : Tests) (k : Counts) (least : Prop) (y : Move ρ W) {s : State ρ W} (h : ¬ Within k least s) :
    Leaves (fun r => ¬ Within k least r.2) (answer x y s) :=
  by simpa using leaves_bind (P' := fun r => ¬ Within k least r.2) (f := pure) (answer_grows x y s) fun r g w => h (g.within w)
theorem final_over (k : Counts) (least : Prop) (weak : Bool) (f : Output ρ W × ℕ) {s : State ρ W} (h : ¬ Within k least s) :
    Leaves (· = false) (final k least weak f s) := by
  unfold final
  cases s.description with
  | none => exact rfl
  | some p =>
    refine leaves_bind (leaves_true _) fun o _ => ?_
    cases o with
    | none => exact rfl
    | some g => exact leaves_bind (leaves_true _) fun a _ => decide_eq_false fun w => h w.2.2.1
end Rime.Model.Caps
