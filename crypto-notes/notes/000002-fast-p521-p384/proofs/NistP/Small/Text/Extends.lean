import NistP.Small.Check.Core
import NistP.Small.Text.Kernel
/-! # What holds of some functions and the first data of a program holds of the program -/
namespace NistP.Small.Text
open NistP.Edge NistP.Edge.Sym

def Extends (Q P : Program) : Prop := (∀ f F, Q.funcs.lookup f = some F → P.funcs.lookup f = some F) ∧ Q.data <+: P.data

theorem Extends.of {Q P : Program} (f : Q.funcs.map (fun x => P.funcs.lookup x.1) = Q.funcs.map (some ·.2)) (d : P.data.take Q.data.length = Q.data) : Extends Q P :=
  ⟨fun g G e => by
    obtain ⟨a, b, k, -⟩ := List.lookup_eq_some_iff.1 e
    exact List.map_inj_left.1 f (g, G) (by simp [k]), d ▸ List.take_prefix ..⟩

variable {Q P : Program} (h : Extends Q P)
include h

theorem Extends.loaded {m} (l : P.Loaded m) : Q.Loaded m := fun g d e => by
  obtain ⟨r, k⟩ := h.2
  exact l g d (by rw [← k, List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1, e])

theorem Extends.sim {Y t} : ∀ n f a, Sim t (run Q (fun _ _ _ => none) n f a) (run P Y n f a)
  | 0, _, _ => Sim.stuck_left _
  | n + 1, f, a => by
    unfold run
    cases e : Q.funcs.lookup f with
    | none => intro v m s r v' m' s' k; simp [bind_run, see, act_run] at k
    | some F =>
      simp only [h.1 _ _ e]
      refine Sim.bind' (Sim.see' _) fun _ => Sim.bind' (Sim.need' _) fun _ => Sim.bind' (Sim.act' fun _ _ _ => rfl) fun _ => ?_
      exact Sim.closing' (Sim.tryCatch' (Sim.bind' (Sim.eval' (Extends.sim n) (Nat.le_refl _) _) fun _ => Sim.pure' _) fun j => by cases j <;> first | exact Sim.stuck' | exact Sim.pure' _)

theorem Extends.holds {Y F} {u : Sum} (k : u.Holds Q (fun _ _ _ => none) F) : u.Holds P Y F := fun m args x l I pw z => by
  obtain ⟨r, m', ⟨seen, ran⟩, q⟩ := k m args x (h.loaded l) I pw z
  obtain ⟨n, e⟩ := runs_iff.1 ran
  exact ⟨r, m', ⟨seen, runs_iff.2 ⟨n, by simpa using h.sim (t := []) n _ _ _ _ _ _ _ _ _ e⟩⟩, q⟩

theorem Units.extend {T jobs} (u : Units Q T jobs) : Units P T jobs := ⟨u.1, fun F M _ j hj => h.holds (u.2 F M _ j hj)⟩

/-- The units of a program from those of its core. -/
macro "units_from " h:term : term => `(Units.extend (Extends.of (by kernel_eval) (by kernel_eval)) (Units.of $h))

end NistP.Small.Text
