import GyreHelped.Links.Proof.Lazy.Names
/-! # The parties' code gives at most two signals for each move -/
noncomputable section
namespace GyreHelped.Links.Lazy
open Classical Finset Function Common Common.Channels GyreHelped.Engine
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key}

/-- The signals among the calls of the parties' code. -/
def isSignal : Call p L κ → Bool | .inr (.inr _) => true | _ => false
section Quiet
variable (sees : Role p → Prop)
theorem qLinks (x) : (links x : Code p L κ _).Calls isSignal 0 := .call_zero rfl 0
theorem qAsk (x) : (Links.ask x : Code p L κ _).Calls isSignal 0 := .call_zero rfl 0
theorem qHash (x) : (Links.hash x : Code p L κ _).Calls isSignal 0 := .call_zero rfl 0
theorem qUse (r a b out y) : (use r a b out y : Code p L κ _).Calls isSignal 0 := qLinks _
theorem qTag (r a b z) : (tag r a b z : Code p L κ _).Calls isSignal 0 := qLinks _
theorem qTested (r a z τ) : (tested r a z τ : Code p L κ _).Calls isSignal 0 := by
  unfold tested
  exact .map (calls_each fun _ => .ite trivial (qLinks _))
theorem qStreams (r rid k a out) : (streams sees r rid k a out : Code p L κ _).Calls isSignal 0 := by
  unfold streams
  split
  · refine calls_eachOf fun b => .ite ?_ trivial
    split <;> exact (qUse ..).map
  · trivial
theorem qPrepare {k : ℕ} (x : Proc p L k) (d) : (prepare sees x d : Code p L κ _).Calls isSignal 0 := by
  unfold prepare
  dsimp only
  split
  · refine calls_before (qStreams ..) fun _ => .ite ?_ trivial
    refine .ite (calls_before (qUse ..) fun _ => ?_) (calls_before trivial fun _ => ?_) <;>
      exact .ite (calls_before (qUse ..) fun _ => trivial) trivial
  · exact calls_before (qStreams ..) fun _ => trivial
theorem qPad {Γ : Type} [AddCommGroup Γ] (j S) {read : Fin p.N → Bool → Code p L κ Γ} (hr : ∀ i b, (read i b).Calls isSignal 0) :
    (pad sees j S read).Calls isSignal 0 := (calls_each fun _ => .ite (.ite (hr _ _) (hr _ _).map) (.pure _ _)).map
theorem sig {m : ℕ} (x : Signal p L) : (signal x : Code p L κ _).Calls isSignal (m + 1) := (Prog.Calls.call_one _).mono (by omega)
theorem sigThen {α : Type} {m : ℕ} (x : Signal p L) {f : x.Reply → Code p L κ α} (h : ∀ a, (f a).Calls isSignal m) :
    (signal x >>= f).Calls isSignal (m + 1) := (Prog.Calls.call_one _).bind_le h (by omega)
theorem low {α : Type} {m : ℕ} {c : Code p L κ α} (h : c.Calls isSignal 0) : c.Calls isSignal m := h.mono (Nat.zero_le _)
/-- The signals that a step may give. -/
def room : Step p → ℕ | .echo => 1 | _ => 2
/-- A step gives at most two signals, and an echo at most one. -/
theorem qStep {k : ℕ} {α : Type} (n j node echo sent last) (c : Plan k Fq α) (st : Step p) (x : Proc p L k) :
    (stepProc (κ := κ) sees n j node echo sent last c st x).Calls isSignal (room st) := by
  unfold stepProc
  dsimp only
  refine .ite trivial ?_
  split
  all_goals
    try simp only [room]
    repeat' first
      | exact trivial | exact sig _ | exact low (qHash _) | exact low (qTag _ _ _ _) | exact low (qAsk _)
      | exact low (qPrepare _ _ _) | exact low (qTested _ _ _ _)
      | refine .ite ?_ ?_ | refine low (calls_eachOf fun _ => ?_) | refine .map ?_ | refine sigThen _ fun _ => ?_
      | refine calls_before ?_ fun _ => ?_
variable (cap : ℕ) (H : Bytes → Out) (E : Rho → Mat) (sl : Key.Slots L)
theorem qProc (n : PId) (st : Step p) (s : State p L) : (procStep (κ := κ) sees E sl n st s).Calls isSignal 2 := by
  have two {k : ℕ} {α : Type} (n j node echo sent last) (c : Plan k Fq α) (st : Step p) (x : Proc p L k) :
      (stepProc (κ := κ) sees n j node echo sent last c st x).Calls isSignal 2 :=
    (qStep sees n j node echo sent last c st x).mono (by cases st <;> simp [room])
  unfold procStep
  split
  · split
    · split
      · exact (two ..).map
      · trivial
    · trivial
  · split
    · split
      · dsimp only
        split
        · refine .ite trivial (calls_before (qHash _) fun _ => sigThen _ fun _ =>
            calls_after (qStep sees _ _ _ _ _ _ _ .echo _) fun _ => calls_before (calls_eachOf fun b => ?_) fun _ => trivial)
          cases b with
          | inl _ => trivial
          | inr _ => exact .ite trivial (qTag ..)
        · exact (two ..).map
      · split
        · exact .ite (calls_before (qPrepare _ _ _) fun _ => sigThen _ fun _ => trivial) trivial
        · trivial
    · trivial
theorem qAnswer (mv : Move p L κ) (s : State p L) : (answerWith sees cap H E sl mv s).Calls isSignal (2 * (acts mv).toNat) := by
  have dig (pk msg) : (digest (fun x => (pure (H x) : Code p L κ Out)) pk msg).Calls isSignal 0 := by
    simpa using Prog.Calls.digest (o := isSignal) (k := 0) (fun x => .pure (H x) 0) pk msg
  cases mv with
  | oracle x => exact (qAsk _).map
  | raw x => exact (qLinks _).map
  | step n st => exact qProc sees E sl n st s
  | _ =>
    show Prog.Calls isSignal _ 2
    simp only [answerWith]
    repeat' split
    all_goals
      with_reducible_and_instances repeat' first
        | exact Prog.Calls.pure _ _ | refine Prog.Calls.ite ?_ ?_ | refine Prog.Calls.map ?_ | refine sigThen _ fun _ => ?_
        | refine calls_before ?_ fun _ => ?_ | exact sig _ | exact low (dig _ _)
        | exact low (qHash _) | exact low (qTag _ _ _ _) | exact low (qAsk _) | exact low (qUse _ _ _ _ _) | exact low (qLinks _)
        | exact low (qTested _ _ _ _) | exact low (qStreams _ _ _ _ _ _) | refine low (calls_each fun _ => ?_)
        | refine low (calls_mapM (fun _ => ?_) _) | refine low (qPad _ _ _ fun _ _ => ?_)
end Quiet

variable (cap : Cap p) {S : ℕ} (z : Kem.Seeds κ ((net p L).Pair S) ((net p L).Link S))
/-- The simulator makes a move other than a call of a hash only for a signal, and one at most. -/
theorem respond_moves (x : Call p L κ) (u) :
    (Links.respond cap z x u).Calls (outer Engine.Lazy.acts) (1 * (isSignal x).toNat) := by
  have one (mv : Engine.Move p L) : (move mv : Outer p L κ _).Calls (outer Engine.Lazy.acts) 1 := calls_move mv (Bool.toNat_le _)
  rw [one_mul]
  rcases x with x | x | x
  · refine .map (Prog.Calls.mono ?_ (Nat.zero_le _))
    simpa using Prog.Calls.via (k := 0) (fun w => calls_table (.inr w) _) (Prog.Calls.none (Net.ideal z x u.1) 0)
  · refine .map ?_
    cases x with
    | hash x => exact (calls_table _ _).map
    | coin d t =>
      refine .map ?_
      cases u.2.coin d t with
      | none => exact calls_table _ _
      | some y => exact calls_move _ le_rfl
    | lock d j g =>
      refine .map ?_
      cases u.2.lock d j g with
      | none => exact calls_table _ _
      | some y => exact calls_move _ le_rfl
  · refine .map ?_
    show Prog.Calls _ _ 1
    cases x <;> simp only [hear, done]
    all_goals repeat' first | exact trivial | exact one _ | refine .map ?_ | split | (unfold Option.elim; split)
theorem respond_length (x : Call p L κ) (u : ((net p L).Book κ × Core p) × List (Run p)) (hu : u.2.Nodup) :
    Leaves (fun r => r.2.2.length ≤ u.2.length + (isSignal x).toNat ∧ r.2.2.Nodup) (respond cap z x u) := by
  obtain ⟨u, l⟩ := u
  rcases x with x | (x | ⟨d, t⟩ | ⟨d, j, g⟩) | x
  all_goals refine leaves_map _ (leaves_all _ fun _ => ?_)
  all_goals first | exact ⟨Nat.le_add_right _ _, hu⟩ | skip
  cases x
  case kid =>
    rename_i r _ _ _
    refine ⟨?_, hu.insert⟩
    show (l.insert r).length ≤ l.length + 1
    by_cases e : r ∈ l
    · rw [List.insert_of_mem e]; omega
    · rw [List.insert_of_not_mem e]; rfl
  all_goals exact ⟨Nat.le_add_right _ _, hu⟩
theorem serve_length {α : Type} (A : Code p L κ α) {m : ℕ} (h : A.Calls isSignal m) (u : ((net p L).Book κ × Core p) × List (Run p))
    (hu : u.2.Nodup) : Leaves (fun r => r.2.2.length ≤ u.2.length + m ∧ r.2.2.Nodup) (A.serve (respond cap z) u) := by
  induction A generalizing u m with
  | ret a => exact ⟨Nat.le_add_right _ _, hu⟩
  | draw d f ih => exact fun b => ih b (h b) u hu
  | ask x f ih =>
    refine leaves_bind (leaves_mono (respond_length cap z x u hu) fun r hr => leaves_mono (ih r.1 (h.2 r.1) r.2 hr.2) fun y hy => ⟨?_, hy.2⟩)
    have := h.1
    have := hr.1
    have := hy.1
    omega
theorem names : Names := fun p L sl κ cap H E 𝒜 a hA z => by
  simpa [run] using serve_length cap z _ (Prog.Calls.serve (qAnswer Role.Bad cap.n H E sl) (hA _) .empty) ((.empty, .empty), []) List.nodup_nil
theorem moves : Moves := fun p L sl κ cap H E 𝒜 a hA => by
  rw [simulator_eq]
  exact Prog.Calls.sample_bind fun z => calls_aside _ (by
    simpa using (Prog.Calls.serve (respond_moves cap z) (Prog.Calls.serve (qAnswer Role.Bad cap.n H E sl) (hA _) .empty)
      (.empty, .empty)).map)
theorem cells_of (h : Engine.Lazy.Reads) : Cells := fun p L sl κ cap H E 𝒜 g n a hA pk =>
  (h p L sl H E _ g n (2 * a) (moves p L sl κ cap H E 𝒜 a hA) pk).mono (by omega)
def anyStart : Call p L κ → Bool | .inr (.inr (.start ..)) => true | _ => false
def anyKeygen : Call p L κ → Bool | .inr (.inr (.keygen ..)) => true | _ => false
theorem started_of (h : Engine.Lazy.Started) : Started := fun p L sl κ cap H E 𝒜 g n b r hb hr pk => by
  refine h p L sl H E _ g n b r ?_ ?_ pk <;> rw [simulator_eq]
  · refine calls_simulator (oc := anyStart) cap H E sl hb
      (fun mv s => ?_) fun z x u => calls_respond (oc := anyStart) cap z x u (fun mv e => ?_) (fun _ _ _ => le_rfl)
        (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl) fun _ _ => le_rfl
    · refine Spares.ofAnswer ⟨fun _ => rfl, fun _ => rfl, fun x e => ?_⟩ _ _ _ _ _ mv s ?_ ?_ ?_ ?_ ?_
      · cases x <;> first | rfl | cases e
      all_goals intros; subst_vars; simp [anyStart]
    · cases mv <;> first | rfl | cases e
  · refine calls_simulator (oc := anyKeygen) cap H E sl hr
      (fun mv s => ?_) fun z x u => calls_respond (oc := anyKeygen) cap z x u (fun mv e => ?_) (fun _ _ _ => le_rfl)
        (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl) fun _ _ => le_rfl
    · refine Spares.ofAnswer ⟨fun _ => rfl, fun _ => rfl, fun x e => ?_⟩ _ _ _ _ _ mv s ?_ ?_ ?_ ?_ ?_
      · cases x <;> first | rfl | cases e
      all_goals intros; subst_vars; simp [anyKeygen]
    · cases mv <;> first | rfl | cases e
end GyreHelped.Links.Lazy
