import MoulinUnaided.Statement.KeyChain
import MoulinUnaided.Witness.WireKeys
import Common.Threshold.Proof.Simulate
/-! # A made key can be read and shared, and a missing key or a repeated input loses the run

Two sessions have one origin, the hosts 0 and 1, and there are two slots between these hosts. The handle 0 names the key of the
first session, the handles 1 and 2 both name its stored key, and the handle 3 names the key of the second session. -/
noncomputable section
namespace MoulinUnaided.KeyChain.Witness
open Classical Common Common.Channels
open MoulinUnaided.Witness (twoSlots)

@[reducible] def plan : Plan := ⟨Fin 4, Bool, Unit, Fin 2, Bool, fun h => some (h = 3, h = 1 ∨ h = 2), fun _ => (), fun _ => (0, 1), id⟩
variable {K₀ K Y : Type} (κ : Capsule K₀)
abbrev Game (K Y : Type) := Reader plan κ twoSlots Empty (fun _ => Unit) Unit K Bool Y
/-- It reads one stream for each handle and input of the list and claims a win. -/
def reads : List (Fin 4 × Bool) → Game κ K Y
  | [] => .ret True
  | y :: l => .ask (.inr y) fun _ => reads l
/-- It first starts both sessions on the same slots. -/
def started (l : List (Fin 4 × Bool)) : Game κ K Y := .ask (.inl (.inr (.inr (false, (0 : Fin 2), (1 : Fin 2))))) fun _ =>
  .ask (.inl (.inr (.inr (true, (0 : Fin 2), (1 : Fin 2))))) fun _ => reads κ l
abbrev Always (p : (chance : List (Fin 4 × Bool) → ℝ) → (unstarted : List (Fin 4 × Bool) → ℝ) → Prop) : Prop :=
  ∀ (K₀ K Y : Type) (κ : Capsule K₀) [Inhabited Y] [AddCommGroup K] [Fintype K] [Fintype Y] [Fintype K₀] [Inhabited K₀] F₀
    (F : K → Bool ⊕ Bool → Y × K), p (fun l => chance id F₀ F (started κ l) .closed) fun l => chance id F₀ F (reads κ l) .closed
/-- **The key of a session and its stored key can both be read**, each more than once. -/
def Opens : Prop := Always fun chance _ => chance [(0, false), (1, false), (0, false), (1, false)] = 1
/-- **A handle with no exchange loses the run.** -/
def Missing : Prop := Always fun _ unstarted => unstarted [(0, false)] = 0 ∧ unstarted [(1, false)] = 0
/-- **Two handles may share a key on different inputs**, also those of two sessions on the same slots. -/
def Shared : Prop := Always fun chance _ => chance [(1, false), (2, true)] = 1 ∧ chance [(0, false), (3, true)] = 1
/-- **Two handles on one input under one key lose the run.** -/
def Second : Prop := Always fun chance _ => chance [(1, false), (2, false)] = 0 ∧ chance [(0, false), (3, false)] = 0

variable {κ}
theorem leaves_via {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {P : Prop → Prop} {p : Prog Q R Prop} (l : Leaves P p) (h : (x : Q) → Prog Q' R' (R x)) :
    Leaves P (p.via h) := by
  induction p with
  | ret => exact l
  | draw d k ih => exact fun b => ih b (l b)
  | ask x k ih => exact (Leaves.of_forall (P := fun _ => True) (fun _ => trivial) _).bind fun r _ => ih r (l r)
theorem sure [Inhabited Y] [AddCommGroup K] {F₀ : K₀ → Half κ twoSlots (Context plan κ twoSlots Unit) → K} {F : K → Bool ⊕ Bool → Y × K} {D : Game κ K Y} (v : Prop)
    (l : Leaves (· = v) (gated id D)) : chance id F₀ F D .closed = (PMF.pure v True).toReal := by
  have (p : Prog Empty (fun _ => Unit) Prop) (l : Leaves (· = v) p) : lawWith Env.closed.answer p () = .pure (v, ()) := by
    induction p with
    | ret => exact congrArg (fun a => PMF.pure (a, ())) l
    | draw d k ih => exact (congrArg _ (funext fun b => ih b (l b))).trans (PMF.bind_const ..)
    | ask x => exact x.elim
  refine congrArg (fun p : PMF Prop => (p True).toReal) ((PMF.pure_bind ..).trans ?_)
  erw [this (realKeys F₀ (network id F D)) fun w => leaves_via (leaves_via l _) _, PMF.pure_map]
theorem free : Free (π := plan) (σ := twoSlots) id (fun _ => none) false (0 : Fin 2) (1 : Fin 2) := ⟨rfl, by decide, rfl, fun _ _ h => nomatch h⟩
theorem again : Free (π := plan) (σ := twoSlots) id (Function.update (fun _ => none) false (some ((0 : Fin 2), (1 : Fin 2)))) true (0 : Fin 2) (1 : Fin 2) :=
  ⟨by simp, by decide, rfl, fun s _ h => by cases s <;> simp_all⟩
theorem after [Inhabited Y] (l) : gated id (started κ l : Game κ K Y) = (fun r => r.1 ∧ ¬ r.2.lost) <$> (reads κ l).serve (gate id)
    ⟨fun _ => some ((0 : Fin 2), (1 : Fin 2)), fun _ => none, False⟩ := by
  rw [gated, started, Prog.serve, gate, if_pos free]
  show _ <$> Prog.bind (gate _ _ _) _ = _
  rw [gate, if_pos (by convert again)]
  refine congrArg (fun T => (fun r => r.1 ∧ ¬ r.2.lost) <$> (reads κ l : Game κ K Y).serve (gate id) ⟨T, fun _ => none, False⟩) (funext fun s => ?_)
  cases s <;> simp
theorem opens : Opens := fun _ _ _ _ _ _ _ _ _ _ _ _ => (sure True (by
  rw [after]; simp [reads, Prog.serve, gate, Prog.pure_eq, Prog.bind, Prog.map_eq, Leaves, Function.update])).trans (by simp)
theorem missing : Missing := fun _ _ _ _ _ _ _ _ _ _ _ _ => by
  constructor <;> exact (sure False (by simp [gated, reads, Prog.serve, gate, Prog.pure_eq, Prog.bind, Prog.map_eq, Leaves])).trans (by simp)
theorem shared : Shared := fun _ _ _ _ _ _ _ _ _ _ _ _ => by
  constructor <;> exact (sure True (by
    rw [after]; simp [reads, Prog.serve, gate, Prog.pure_eq, Prog.bind, Prog.map_eq, Leaves, Function.update])).trans (by simp)
theorem second : Second := fun _ _ _ _ _ _ _ _ _ _ _ _ => by
  constructor <;> exact (sure False (by
    rw [after]; simp [reads, Prog.serve, gate, Prog.pure_eq, Prog.bind, Prog.map_eq, Leaves, Function.update])).trans (by simp)
end MoulinUnaided.KeyChain.Witness
