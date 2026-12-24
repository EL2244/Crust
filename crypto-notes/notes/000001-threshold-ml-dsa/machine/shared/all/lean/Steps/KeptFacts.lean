import Steps.Kept
import Processor.Run
import MoulinBinary.Replace
/-! The statements on the relation, from those on results. -/
namespace Threshold.Processor.Free
open Lang

variable {O : Oracle} {s : State}
theorem fault_settle (x : Store) (t : Events) (h : Ev.fault ∈ t) : Ev.fault ∈ settle x t := by
  induction t generalizing x with
  | nil => cases h
  | cons e t ih =>
    have other (z : settle x (e :: t) = e :: settle x t) : Ev.fault ∈ settle x (e :: t) :=
      z ▸ List.mem_cons.2 ((List.mem_cons.1 h).imp_right (ih x))
    cases e
    case commit y =>
      change _ ∈ ite _ _ _
      split
      · exact List.mem_cons_of_mem _ (ih y (by simpa using h))
      · exact List.mem_cons_self
    case leak l => cases t; simp at h; exact other rfl
    all_goals exact other rfl
theorem fault_marks {t : Events} : Ev.fault ∈ noLeak t ↔ Ev.fault ∈ t := ⟨fun m => (List.mem_filter.1 m).1, fun m => List.mem_filter.2 ⟨m, rfl⟩⟩

variable {ε : Type} {B : Binary ε} {code : ε → Proc} {bare : ε → Prop} {F : ε → Place → List Nat → Tr}
theorem ends_kept {e P ins junk ideal} (h : Ev.fault ∉ B.kept code e P ins junk ideal O s) :
    B.Ends code e P ins junk ideal O s (B.kept code e P ins junk ideal O s) :=
  ⟨_, Call.ends_result fun m => h (fault_settle _ _ m), rfl⟩
theorem ends_real (h : InPlace B code bare F) {e P ins junk} (r : (B.call code e P ins junk false).Ready s ins)
    (z : bare e → ins.take 2 = [[], []]) (n : Ev.fault ∉ trace keccakOracle (code e) ins) :
    B.Ends code e P ins junk false O s (B.kept code e P ins junk false O s) := by
  obtain ⟨G, h⟩ := h
  refine ends_kept fun m => n (fault_marks.1 ?_)
  rw [← fault_marks, ((h e P ins junk s O { r with } z).2 n).1, marks_replace, ((h e P ins junk s _ { r with } z).1 n).1] at m
  exact m
theorem endsInPlace (h : InPlace B code bare F) : EndsInPlace B code bare F := by
  obtain ⟨G, k⟩ := id h
  have one : ∀ e P ins junk s O, (B.call code e P ins junk true).Ready s ins → (bare e → ins.take 2 = [[], []]) →
      Ev.fault ∉ trace O (code e) ins → B.Ends code e P ins junk true O s (B.kept code e P ins junk true O s) := fun e P ins junk s O r z n =>
    ends_kept fun m => n (fault_marks.1 (by rw [← fault_marks, ((k e P ins junk s O r z).1 n).1] at m; exact m))
  exact ⟨G, fun e P ins junk s O r z => ⟨fun n => ⟨_, one e P ins junk s O r z n, (k e P ins junk s O r z).1 n⟩,
    fun n => ⟨_, _, ends_real h { r with } z n, one e P ins junk s _ r z n, (k e P ins junk s O r z).2 n⟩⟩⟩
theorem endsSteady (h : InPlace B code bare F) (k : Steady B code bare) : EndsSteady B code bare := by
  intro e P pub inp msg sec sec' priv priv' coins coins' junk junk' s s' O hb hl ins ins' r r' hn same
  have z : bare e → ins.take 2 = [[], []] := fun y => by simp only [ins, (hb y).1, (hb y).2]; rfl
  have z' : bare e → ins'.take 2 = [[], []] := fun y => by
    have : sec' = [] := List.eq_nil_of_length_eq_zero (by rw [← hl.1, (hb y).2]; rfl)
    simp only [ins', (hb y).1, this]; rfl
  exact ⟨_, _, ends_real h r z hn.1, ends_real h r' z' hn.2, k e P pub inp msg sec sec' priv priv' coins coins' junk junk' s s' O hb hl r r' hn same⟩
theorem endsShown (h : InPlace B code bare F) (k : ShownIn B code bare F) : EndsShown B code bare F := by
  obtain ⟨G, k⟩ := k
  exact ⟨G, fun e P pub sec inp msg priv coins junk s O r hb hn =>
    ⟨_, ends_real h r (fun y => by simp only [(hb y).1, (hb y).2]; rfl) hn, k e P pub sec inp msg priv coins junk s O r hb hn⟩⟩

end Threshold.Processor.Free
