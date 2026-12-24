import GyreHelped.Engine.Proof.Lazy.Tools
import GyreHelped.Engine.Proof.Leaves
import GyreHelped.Links.Proof.Keeps
import GyreHelped.Links.Statement.Lazy
/-! # A search of the names in use -/
noncomputable section
namespace GyreHelped.Links.Lazy
open Classical Finset Function Common Common.Channels GyreHelped.Engine
open GyreHelped.Engine.Lazy (bind_congr_leaves)
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key} (cap : Cap p)

theorem find_least {n : ℕ} (P : Fin n → Bool) (l : List (Fin n)) (h : ∀ r, P r → r ∈ l) :
    (l.filter P).argmin id = (List.finRange n).find? P := by
  cases e : (List.finRange n).find? P with
  | none =>
    rw [List.argmin_eq_none, List.filter_eq_nil_iff]
    exact fun r _ => List.find?_eq_none.1 e r (List.mem_finRange r)
  | some r =>
    obtain ⟨hr, i, hi, ei, lt⟩ := List.find?_eq_some_iff_getElem.1 e
    have mem : r ∈ l.filter P := List.mem_filter.2 ⟨h r hr, hr⟩
    cases e' : (l.filter P).argmin id with
    | none => rw [List.argmin_eq_none] at e'; simp [e'] at mem
    | some m =>
      have hm := (List.mem_filter.1 (List.argmin_mem e')).2
      have le : m ≤ r := List.le_of_mem_argmin mem e'
      refine congrArg some (le.antisymm (not_lt.1 fun lt' => ?_))
      have ri : r.val = i := by rw [← ei]; simp
      have := lt m.val (by rw [← ri]; exact lt')
      simp [hm] at this
/-- The list holds each run whose key has a name. -/
def Holds (l : List (Run p)) (c : Core p) : Prop := ∀ r, c.kids r ≠ none → r ∈ l
variable {cap} {l : List (Run p)} {c : Core p}
theorem Holds.runIn (h : Holds l c) : runIn l c = c.runOf := funext fun kid =>
  find_least _ l fun r e => h r fun e' => by simp [e'] at e
theorem Holds.note (h : Holds l c) : note cap l c = c.note cap := by
  funext x d
  have : meaning cap l c x = c.meaning cap x := by
    cases x <;> simp only [meaning, Core.meaning, h.runIn]
    rfl
  simp only [Lazy.note, Core.note, this]
theorem note_kids (x d) : (c.note cap x d).kids = c.kids := by unfold Core.note; split <;> rfl
theorem Holds.after (h : Holds l c) (x : Signal p L) : Holds (named l x) (c.after x) := by
  cases x with
  | kid j r kid V =>
    intro r' e
    by_cases er : r' = r
    · simp [named, er]
    · refine List.mem_insert_of_mem (h r' ?_)
      simp only [Core.after] at e
      split at e
      · simpa [update_of_ne er] using e
      · exact e
  | _ => exact h
variable (cap) {S : ℕ} (z : Kem.Seeds κ ((net p L).Pair S) ((net p L).Link S))
theorem respond_eq (x : Call p L κ) (u : ((net p L).Book κ × Core p) × List (Run p)) (h : Holds u.2 u.1.2) :
    (fun r => (r.1, r.2.1)) <$> respond cap z x u = Links.respond cap z x u.1 := by
  obtain ⟨u, l⟩ := u
  rcases x with x | (x | _ | _) | x
  all_goals simp only [respond, Functor.map_map]
  all_goals first | exact id_map _ | skip
  simp only [Links.respond, look, Functor.map_map, h.note]
theorem look_kids (c : Core p) (x : In p L) : Leaves (fun r => r.2.kids = c.kids) (look (κ := κ) cap c x) := by
  cases x <;> exact leaves_map _ (leaves_all _ fun _ => by first | exact note_kids .. | rfl)
theorem respond_holds (x : Call p L κ) (u : ((net p L).Book κ × Core p) × List (Run p)) (h : Holds u.2 u.1.2) :
    Leaves (fun r => Holds r.2.2 r.2.1.2) (respond cap z x u) := by
  obtain ⟨u, l⟩ := u
  rcases x with x | (x | ⟨d, t⟩ | ⟨d, j, g⟩) | x
  · exact leaves_map _ (leaves_map _ (leaves_all _ fun _ => h))
  · refine leaves_map _ (leaves_all _ fun d r e => h r ?_)
    rwa [show Lazy.note cap l u.2 = _ from h.note, note_kids] at e
  · exact leaves_map _ (leaves_map _ (leaves_map _ (leaves_all _ fun _ => h)))
  · exact leaves_map _ (leaves_map _ (leaves_map _ (leaves_all _ fun _ => h)))
  · exact leaves_map _ (leaves_map _ (leaves_all _ fun _ => h.after x))
theorem serve_eq {α : Type} (A : Code p L κ α) (u : ((net p L).Book κ × Core p) × List (Run p)) (h : Holds u.2 u.1.2) :
    (fun r => (r.1, r.2.1)) <$> A.serve (respond cap z) u = A.serve (Links.respond cap z) u.1 := by
  induction A generalizing u with
  | ret a => rfl
  | draw d f ih => exact congrArg (Prog.draw d) (funext fun b => ih b u h)
  | ask x f ih =>
    show _ <$> (respond cap z x u >>= _) = Links.respond cap z x u.1 >>= _
    rw [← respond_eq cap z x u h, _root_.map_bind, bind_map_left]
    exact bind_congr_leaves (respond_holds cap z x u h) fun r hr => ih r.1 r.2 hr
variable (H : Bytes → Out) (E : Rho → Mat) (sl : Key.Slots L)
/-- The two simulators are one program. -/
theorem simulator_eq (𝒜 : Adversary p L κ) : simulator cap H E sl 𝒜 = Links.simulator cap H E sl 𝒜 := by
  unfold simulator Links.simulator run
  refine bind_congr fun z => congrArg _ ?_
  rw [← serve_eq cap z _ ((.empty, .empty), []) fun _ e => (e rfl).elim, Functor.map_map]
theorem sameNames : SameNames := fun _ _ sl _ cap H E 𝒜 => .of_eq (simulator_eq cap H E sl 𝒜)
end GyreHelped.Links.Lazy
