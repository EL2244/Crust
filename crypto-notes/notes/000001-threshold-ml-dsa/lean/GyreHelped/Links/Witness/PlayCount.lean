import GyreHelped.Links.Witness.PlayPath
import Common.Tools.Calls
/-! # The counts can be met

Each move of the parties' code makes a number of calls that the move bounds, whatever the state and the answers. So an adversary
that makes a finite list of moves meets `Counted` (`script_counted`). -/
noncomputable section
namespace GyreHelped.Links.Witness
open Classical Function Common Common.Channels GyreHelped.Engine
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key} {α β : Type} {o : Call p L κ → Bool} {u k : ℕ}

theorem one {x : Call p L κ} (h : 1 ≤ u) : (call x : Code p L κ _).Calls o u :=
  (Prog.Calls.call x).mono ((Bool.toNat_le _).trans h)
theorem next {c : Code p L κ α} {f : α → Code p L κ β} (h : c.Calls o u) (hf : ∀ a, (f a).Calls o (k * u)) :
    (c >>= f).Calls o ((k + 1) * u) := h.bind_le hf (by rw [Nat.succ_mul]; omega)
theorem last {c : Code p L κ α} (h : c.Calls o u) : c.Calls o ((k + 1) * u) := h.mono (by rw [Nat.succ_mul]; omega)
theorem loop {n v : ℕ} {f : Fin n → Code p L κ α} (h : ∀ i, (f i).Calls o v) (e : n * v ≤ u) : (each n f).Calls o u :=
  (Prog.Calls.each h).mono e
theorem loopOf {f : Role p → Code p L κ α} (h : ∀ i, (f i).Calls o 1) (e : p.M + p.N ≤ u) : (eachOf f).Calls o u :=
  .map (loop (fun _ => h _) (by simpa using e))
theorem loopM {v : ℕ} {f : β → Code p L κ α} (h : ∀ b, (f b).Calls o v) (l : List β) : (l.mapM f).Calls o (l.length * v) := by
  induction l with
  | nil => trivial
  | cons b l ih =>
    rw [List.mapM_cons]
    exact (h b).bind_le (fun _ => ih.bind_le (fun _ => .pure _ 0) le_rfl) (by simp [Nat.succ_mul]; omega)
variable (sees : Role p → Prop)
theorem calls_tested (h : p.M ≤ u) (r a z τ) : (tested r a z τ : Code p L κ _).Calls o u :=
  .map (loop (v := 1) (fun _ => .ite trivial (one le_rfl)) (by simpa using h))
theorem calls_streams (h : p.M + p.N ≤ u) (r rid i a out) : (streams sees r rid i a out : Code p L κ _).Calls o u := by
  unfold streams
  split
  · refine loopOf (fun b => .ite ?_ trivial) h
    split <;> exact .map (one le_rfl)
  · trivial
theorem calls_prepare (h : 3 * (p.M + p.N + 1) ≤ u) {i : ℕ} (x : Proc p L i) (d) : (prepare sees x d : Code p L κ _).Calls o u := by
  refine .mono ?_ h
  unfold prepare
  dsimp only
  repeat' first
    | exact trivial | refine next (calls_streams sees (by omega) ..) fun _ => ?_ | refine next (one (by omega)) fun _ => ?_
    | refine .ite ?_ ?_ | rw [pure_bind]
theorem calls_stepProc (h : 6 * (3 * (p.M + p.N + 1)) ≤ u) {i : ℕ} (n j node echo sent lst) (c : Plan i Fq α) (st) (x : Proc p L i) :
    (stepProc (κ := κ) sees n j node echo sent lst c st x).Calls o u := by
  refine .mono ?_ h
  unfold stepProc
  dsimp only
  refine .ite trivial ?_
  split
  all_goals repeat' first
    | exact trivial | exact last (.map (one (by omega))) | refine next (calls_prepare sees le_rfl ..) fun _ => ?_
    | refine next (calls_tested (by omega) ..) fun _ => ?_ | refine next (one (by omega)) fun _ => ?_
    | refine next (loopOf (fun _ => .ite (one le_rfl) (.pure _ _)) (by omega)) fun _ => ?_
    | refine .ite ?_ ?_ | rw [pure_bind] | rw [bind_assoc] | split
/-- The bound for a move. -/
def cost : Move p L κ → ℕ
  | .handoff _ rq | .accept _ _ _ rq _ _ => 8 * (18 * (p.M + p.N + 1) + rq.groups.length * (p.M + p.N))
  | _ => 8 * (18 * (p.M + p.N + 1))
variable (cap : ℕ) (H : Bytes → Out) (E : Rho → Mat) (sl : Key.Slots L)
theorem calls_pad {Γ : Type} [AddCommGroup Γ] (h : p.N ≤ u) (j S) {read : Fin p.N → Bool → Code p L κ Γ}
    (hr : ∀ i b, (read i b).Calls o 1) : (pad sees j S read).Calls o u :=
  .map (loop (v := 1) (fun _ => .ite (.ite (hr ..) (hr ..).map) (.pure _ _)) (by simpa using h))
theorem calls_procStep (h : 8 * (18 * (p.M + p.N + 1)) ≤ u) (n st s) : (procStep (κ := κ) sees E sl n st s).Calls o u := by
  refine .mono ?_ h
  unfold procStep
  split
  · split
    · split
      · exact last (.map (calls_stepProc sees (by omega) ..))
      · trivial
    · trivial
  · split
    · split
      · dsimp only
        split
        · refine .ite trivial (next (one (by omega)) fun _ => next (one (by omega)) fun _ =>
            next (calls_stepProc sees (by omega) ..) fun _ => next (loopOf (fun b => ?_) (by omega)) fun _ => trivial)
          cases b with
          | inl _ => trivial
          | inr _ => exact .ite trivial (one le_rfl)
        · exact last (.map (calls_stepProc sees (by omega) ..))
      · split
        · exact .ite (next (calls_prepare sees (by omega) ..) fun _ => next (one (by omega)) fun _ => trivial) trivial
        · trivial
    · trivial
theorem calls_digest (pk msg) : (digest (fun x => (pure (H x) : Code p L κ Out)) pk msg).Calls o u := trivial
theorem calls_answer (mv : Move p L κ) (s) : (answerWith sees cap H E sl mv s).Calls o (cost mv) := by
  have pd {Γ : Type} [AddCommGroup Γ] (j S) {read : Fin p.N → Bool → Code p L κ Γ} (hr : ∀ i b, (read i b).Calls o 1) :
    (pad sees j S read).Calls o (18 * (p.M + p.N + 1)) := calls_pad sees (by omega) j S hr
  have o1 {x : Call p L κ} {e : ℕ} : (call x : Code p L κ _).Calls o (18 * (p.M + p.N + 1) + e) := one (by omega)
  have o2 {x : Call p L κ} : (call x : Code p L κ _).Calls o (18 * (p.M + p.N + 1)) := one (by omega)
  have mm {γ : Type} {n : ℕ} {f : ℕ → Fin n → Code p L κ γ} (l : List ℕ) (hn : n ≤ p.M + p.N) (h : ∀ g i, (f g i).Calls o 1) :
      (l.mapM fun g => each n (f g)).Calls o (18 * (p.M + p.N + 1) + l.length * (p.M + p.N)) :=
    (loopM (v := p.M + p.N) (fun g => loop (h g) (by omega)) l).mono (Nat.le_add_left ..)
  cases mv <;> simp only [answerWith, cost]
  case step => exact calls_procStep sees E sl le_rfl ..
  case oracle => exact last (.map o2)
  case raw => exact last (.map o2)
  case first => exact last (.map o2)
  case second => exact last (.map o2)
  case third => exact .ite (next o2 fun _ => .ite (next o2 fun _ => next o2 fun _ => trivial) trivial) trivial
  case start => split; exacts [.ite (next o2 fun _ => next o2 fun _ => trivial) trivial, trivial]
  case join => split; exacts [.ite (next o2 fun _ => next o2 fun _ => trivial) trivial, trivial]
  case nonce => exact .ite (next o2 fun _ => next o2 fun _ => trivial) trivial
  case handoff =>
    repeat' split
    all_goals first
      | exact trivial
      | refine next o1 fun _ => next (mm _ (Nat.le_add_left ..) fun _ _ => .ite (one le_rfl) (.pure _ _)) fun _ => next o1 fun _ =>
          next (loop (v := 1) (fun _ => .ite (one le_rfl) (.pure _ _)) (by omega)) fun _ => trivial
  case accept =>
    split
    · exact .ite (next o1 fun _ => next o1 fun _ => .ite (next (mm _ (Nat.le_add_right ..) fun _ _ => .ite (one le_rfl) (.pure _ _))
        fun _ => next o1 fun _ => trivial) (last (.map o1))) trivial
    · trivial
  case receive =>
    exact .ite (next (calls_tested (by omega) ..) fun _ => .ite (next (calls_streams sees (by omega) ..) fun _ =>
      next o2 fun _ => trivial) trivial) trivial
  case round1 =>
    split; exacts [.ite (next o2 fun _ => next o2 fun _ => next (pd _ _ fun _ _ => one le_rfl) fun _ => trivial) trivial, trivial]
  case round2 =>
    split
    exacts [.ite (next (calls_digest ..) fun _ => next o2 fun _ => next o2 fun _ => next (pd _ _ fun _ _ => one le_rfl) fun _ => trivial)
      trivial, trivial]
  case round3 =>
    split
    swap; · trivial
    refine .ite (next (calls_digest ..) fun _ => .ite (next o2 fun _ => .ite ?_ ?_) (last (.map o2))) trivial
    · exact next o2 fun _ => next o2 fun _ => next (.pure _ _) fun _ => next o2 fun _ =>
        next (pd _ _ fun _ _ => one le_rfl) fun _ => trivial
    · exact next (.pure _ _) fun _ => next o2 fun _ => next (pd _ _ fun _ _ => one le_rfl) fun _ => trivial
theorem calls_served (y : Result p) (l : List (Move p L κ)) (s) :
    ((script y l).serve (answerWith sees cap H E sl) s).Calls o (l.map cost).sum := by
  induction l generalizing s with
  | nil => trivial
  | cons mv l ih => exact (calls_answer sees cap H E sl mv s).bind_le (fun r => ih r.2) (by simp)
theorem calls_script (m : Move p L κ → Bool) (y : Result p) (l : List (Move p L κ)) : (script y l).Calls m l.length := by
  induction l with
  | nil => trivial
  | cons mv l ih => exact ⟨(Bool.toNat_le _).trans (by simp), fun _ => ih.mono (by have := Bool.toNat_le (m mv); simp; omega)⟩
/-- **Witness: the counts can be met.** An adversary that makes any finite list of moves is counted. -/
theorem script_counted (cap : Cap p) (y : Result p) (l : List (Move p L κ)) :
    Counted cap H E sl (fun _ => script y l) (l.map cost).sum (l.map cost).sum l.length l.length l.length l.length :=
  fun _ => ⟨calls_served .., fun _ => calls_served .., calls_script .., calls_script .., calls_script .., calls_script ..⟩
end GyreHelped.Links.Witness
