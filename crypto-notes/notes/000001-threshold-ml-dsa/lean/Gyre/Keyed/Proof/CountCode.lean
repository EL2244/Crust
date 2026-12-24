import Gyre.Keyed.Statement.Simulator
import Gyre.Keyed.Proof.ServiceBase
import Common.Tools.Calls
/-! # How often the parties' code asks for a challenge -/
noncomputable section
namespace Gyre.Keyed
open Common Gyre.Circuit Gyre.Engine Classical Finset
variable {p : Setup} {π : Primitives} {Q α β : Type} {R : Q → Type} {o : Q → Bool}

theorem closed_calls (c : Prog Empty Nil α) (n : ℕ) : (closed c : Prog Q R α).Calls o n := by
  induction c with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x => exact x.elim
theorem calls_bind0 {c : Prog Q R α} {f : α → Prog Q R β} {n : ℕ} (h : c.Calls o 0) (hf : ∀ a, (f a).Calls o n) :
    (c >>= f).Calls o n := h.bind_le hf (by omega)
theorem calls_bindL {c : Prog Q R α} {f : α → Prog Q R β} {n : ℕ} (h : c.Calls o n) (hf : ∀ a, (f a).Calls o 0) :
    (c >>= f).Calls o n := h.bind_le hf (by omega)
theorem calls_each0 {m n : ℕ} {f : Fin m → Prog Q R α} (h : ∀ i, (f i).Calls o 0) : (each m f).Calls o n :=
  (Prog.Calls.each h).mono (by omega)
theorem calls_elim {c : Prog Q R β} {f : α → Prog Q R β} {n : ℕ} (x : Option α) (h : c.Calls o n) (hf : ∀ a, (f a).Calls o n) :
    (x.elim c f).Calls o n := by cases x; exact h; exact hf _
theorem calls_foldlM {f : β → α → Prog Q R β} (h : ∀ b a, (f b a).Calls o 0) (l : List α) (b : β) : (l.foldlM f b).Calls o 0 := by
  induction l generalizing b with
  | nil => trivial
  | cons a l ih => exact calls_bind0 (h b a) ih
theorem calls_mapM {f : α → Prog Q R β} (h : ∀ a, (f a).Calls o 0) (l : List α) : (l.mapM f).Calls o 0 := by
  induction l with
  | nil => simp only [List.mapM_nil]; trivial
  | cons a l ih => rw [List.mapM_cons]; exact calls_bind0 (h a) fun _ => calls_bind0 ih fun _ => trivial

/-- The calls for a challenge. -/
def isG : Service p.N π ⊕ In p π → Bool | .inr (.deal ..) | .inr (.coin ..) => true | _ => false
theorem use0 (x : Service p.N π) (n) : (use x).Calls isG n := Prog.Calls.call_zero rfl _
theorem ask1 (x : In p π) : (ask x).Calls isG 1 := Prog.Calls.call_one _
variable (enc : Text p π → Bytes) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
theorem signedBy0 (i m s n) : (signedBy enc i m s).Calls isG n := calls_elim _ trivial fun _ => use0 _ _
theorem tagsOn0 (x : Proc p π) (sid y n) : (tagsOn x sid y).Calls isG n :=
  calls_each0 fun _ => calls_elim _ trivial fun _ => calls_bind0 (.call_zero rfl _) fun _ => .map (.call_zero rfl _)
theorem valid0 (x : Proc p π) (sid y τ n) : (valid enc x sid y τ).Calls isG n := .map <| calls_each0 fun _ => by
  split
  · exact calls_bind0 (.call_zero rfl _) fun _ => .map (.call_zero rfl _)
  · exact signedBy0 ..
  · trivial
theorem part0 (x : Proc p π) (sid V G v a) : (part x sid V G v a).Calls isG 0 := calls_foldlM (fun _ _ =>
  calls_bind0 (.call_zero rfl _) fun _ => calls_bind0 (.call_zero rfl _) fun _ =>
    calls_bind0 (.call_zero rfl _) fun _ => .pure _ _) _ _
theorem masked0 (b) (c : π.kem.CT × Key) (sid : Batch p π) (i l κ k n) : (masked b c sid i l κ k).Calls isG n := .map (.call_zero rfl _)
theorem admit0 (n) (x : Proc p π) (M e a b c) : (checkList enc n x M e a b c).Calls isG 0 :=
  calls_bind0 (calls_each0 fun _ => calls_elim _ trivial fun _ => signedBy0 ..) fun _ =>
  calls_bind0 (calls_each0 fun _ => signedBy0 ..) fun _ =>
  calls_bind0 (calls_each0 fun _ => .ite (.pure _ _) (use0 ..)) fun _ => trivial
theorem publish_calls (x : Proc p π) (M e links k coins mine κ item gamma sigma n) (h : ∀ w, (gamma w).Calls isG n) :
    (publish enc x M e links k coins mine κ item gamma sigma).Calls isG n :=
  calls_bind0 (calls_each0 fun _ => calls_elim _ trivial fun _ => .map (masked0 ..)) fun _ =>
  calls_bindL (h _) fun _ => calls_bind0 (use0 ..) fun _ => trivial
theorem deal1 (n) (x : Proc p π) (M e a b) : (deal enc n x M e a b).Calls isG 1 :=
  calls_bind0 (.sample _ _) fun _ => calls_bind0 (admit0 ..) fun _ => by
    split
    · exact calls_bind0 (calls_each0 fun _ => .call_zero rfl _) fun _ =>
        calls_bind0 (calls_each0 fun _ => .map (.call_zero rfl _)) fun _ => publish_calls enc _ _ _ _ _ _ _ _ _ _ _ _ fun _ => ask1 _
    · trivial
theorem unmask0 (x : Proc p π) (sid i w a) : (unmask x sid i w a).Calls isG 0 := by
  have := @use0 p π
  unfold unmask; dsimp only
  repeat' first | exact Prog.Calls.pure _ _ | exact Prog.Calls.sample _ _ | exact closed_calls _ _ | exact Prog.Calls.call_zero rfl _ | assumption | apply this | apply calls_bind0 | apply Prog.Calls.map | apply calls_each0 | intro _ | split
theorem testN (x : Proc p π) (sid D h s a) : (test enc x sid D h s a).Calls isG p.N := by
  unfold test
  refine calls_bind0 (calls_each0 fun _ => calls_elim _ (.pure _ _) fun _ => signedBy0 ..) fun _ => ?_
  split; · exact .pure _ _
  refine calls_bindL ((Prog.Calls.each (a := 1) fun _ => calls_elim _ (.pure _ _) fun _ =>
    .map (ask1 _)).mono (by omega)) fun _ => ?_
  split; · exact .pure _ _
  refine .ite (.pure _ _) ?_
  refine calls_bind0 (calls_each0 fun _ => calls_elim _ (.pure _ _) fun _ => unmask0 ..) fun _ => ?_
  refine .ite ?_ ?_
  · exact calls_bind0 (calls_each0 fun _ => .ite (use0 ..) (.pure _ _)) fun _ => .pure _ _
  · refine calls_bind0 (calls_each0 fun _ => ?_) fun _ => .pure _ _
    split
    · exact .map (.call_zero rfl _)
    · exact .pure _ _
theorem stepN (hN : 1 ≤ p.N) (n) (x : Proc p π) (sid e mv s) : (step enc Γ H E n x sid e mv s).Calls isG p.N := by
  have one (y : In p π) : (ask y).Calls isG p.N := (ask1 y).mono hN
  have parts (f : ℕ → Code p π (List Fq)) (l : List ℕ) (h : ∀ a, (f a).Calls isG 0) : (l.mapM f).Calls isG p.N :=
    (calls_mapM h l).mono (by omega)
  unfold step; dsimp only
  repeat' first
    | with_reducible first
      | exact Prog.Calls.pure _ _ | exact closed_calls _ _ | exact part0 .. | exact tagsOn0 .. | exact valid0 .. | exact testN ..
      | exact masked0 .. | exact signedBy0 .. | exact use0 .. | exact one _ | apply parts | apply Prog.Calls.map
      | apply calls_bind0 | apply calls_elim | intro _
    | split
theorem driveN (hN : 1 ≤ p.N) (mv) (s : State p π) : (drive enc Γ H E mv s).Calls isG p.N := by
  unfold drive
  repeat' first
    | with_reducible first
      | exact Prog.Calls.pure _ _ | exact closed_calls _ _ | exact use0 .. | exact stepN enc Γ H E hN .. | exact (deal1 ..).mono hN
      | apply Prog.Calls.map | apply calls_bind0 | apply calls_elim | intro _
    | split | (dsimp only; split)
end Gyre.Keyed
