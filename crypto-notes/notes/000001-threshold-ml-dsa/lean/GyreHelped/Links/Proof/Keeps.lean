import GyreHelped.Links.Proof.Steps
import Common.Tools.Calls
/-! # The simulator keeps the ideal game's counts -/
noncomputable section
namespace GyreHelped.Links
open Classical Finset Function Common Common.Channels GyreHelped.Engine
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key}

section Counts
variable {Q α β : Type} {R : Q → Type} {o : Q → Bool} {m : ℕ}
theorem calls_before {c : Prog Q R α} {f : α → Prog Q R β} (h : c.Calls o 0) (hf : ∀ a, (f a).Calls o m) : (c >>= f).Calls o m :=
  h.bind_le hf (by omega)
theorem calls_after {c : Prog Q R α} {f : α → Prog Q R β} (h : c.Calls o m) (hf : ∀ a, (f a).Calls o 0) : (c >>= f).Calls o m :=
  h.bind_le hf (by omega)
theorem calls_each {n : ℕ} {f : Fin n → Prog Q R α} (h : ∀ i, (f i).Calls o 0) : (each n f).Calls o 0 := by
  simpa using Prog.Calls.each h
theorem calls_eachOf {ι : Type} [Fintype ι] {f : ι → Prog Q R α} (h : ∀ i, (f i).Calls o 0) : (eachOf f).Calls o 0 :=
  (calls_each fun _ => h _).map
theorem calls_mapM {f : β → Prog Q R α} (h : ∀ b, (f b).Calls o 0) (l : List β) : (l.mapM f).Calls o 0 := by
  induction l with
  | nil => trivial
  | cons b l ih => rw [List.mapM_cons]; exact calls_before (h b) fun _ => calls_before ih fun _ => trivial
end Counts

/-- A mark on the calls of the parties' code that spares the links, the hash, and all signals but the beginnings of processes. -/
structure Spares (o : Call p L κ → Bool) : Prop where
  links : ∀ x, o (.inl x) = false
  hash : ∀ x, o (.inr (.inl (.hash x))) = false
  signal : ∀ x : Signal p L, (x matches .keygen .. | .start ..) = false → o (.inr (.inr x)) = false
namespace Spares
variable {o : Call p L κ → Bool} (h : Spares o) (sees : Role p → Prop)
include h
theorem ofLinks (x) : (Links.links x : Code p L κ _).Calls o 0 := .call_zero (h.links x) 0
theorem ofHash (x) : (Links.hash x : Code p L κ _).Calls o 0 := .call_zero (h.hash x) 0
theorem ofSignal (x : Signal p L) (e : (x matches .keygen .. | .start ..) = false) : (Links.signal x : Code p L κ _).Calls o 0 :=
  .call_zero (h.signal x e) 0
theorem ofUse (r a b out y) : (use r a b out y : Code p L κ _).Calls o 0 := h.ofLinks _
theorem ofTag (r a b z) : (tag r a b z : Code p L κ _).Calls o 0 := h.ofLinks _
theorem ofTested (r a z τ) : (tested r a z τ : Code p L κ _).Calls o 0 := by
  unfold tested
  exact .map (calls_each fun _ => .ite trivial (h.ofLinks _))
theorem ofStreams (r rid k a out) : (streams sees r rid k a out : Code p L κ _).Calls o 0 := by
  unfold streams
  split
  · refine calls_eachOf fun b => .ite ?_ trivial
    split <;> exact (h.ofUse ..).map
  · trivial
theorem ofPrepare {k : ℕ} (x : Proc p L k) (d) : (prepare sees x d : Code p L κ _).Calls o 0 := by
  unfold prepare
  dsimp only
  split
  · refine calls_before (h.ofStreams ..) fun _ => .ite ?_ trivial
    refine .ite (calls_before (h.ofUse ..) fun _ => ?_) (calls_before trivial fun _ => ?_) <;>
      exact .ite (calls_before (h.ofUse ..) fun _ => trivial) trivial
  · exact calls_before (h.ofStreams ..) fun _ => trivial
theorem ofPad {Γ : Type} [AddCommGroup Γ] (j S) {read : Fin p.N → Bool → Code p L κ Γ} (hr : ∀ i b, (read i b).Calls o 0) :
    (pad sees j S read).Calls o 0 := (calls_each fun _ => .ite (.ite (hr _ _) (hr _ _).map) (.pure _ _)).map
theorem ofStep {k : ℕ} {α : Type} (n j node echo sent last) (c : Plan k Fq α) (st : Step p) (x : Proc p L k) {m : ℕ}
    (hc : st = .toss → ∀ d t, (o (.inr (.inl (.coin d t)))).toNat ≤ m) :
    (stepProc (κ := κ) sees n j node echo sent last c st x).Calls o m := by
  unfold stepProc
  dsimp only
  refine .ite trivial ?_
  split
  all_goals
    first
      | refine calls_after ((Prog.Calls.call _).mono (hc rfl _ _)) fun _ => ?_
      | refine Prog.Calls.mono ?_ (Nat.zero_le _)
    repeat' first
      | exact trivial | exact h.ofHash _ | exact h.ofTag _ _ _ _ | exact h.ofUse _ _ _ _ _ | exact h.ofLinks _
      | exact h.ofPrepare _ _ _ | exact h.ofSignal _ rfl | exact h.ofTested _ _ _ _ | exact h.ofStreams _ _ _ _ _ _
      | refine .ite ?_ ?_ | refine calls_eachOf fun _ => ?_ | refine calls_each fun _ => ?_
      | refine calls_mapM (fun _ => ?_) _ | refine h.ofPad _ _ _ fun _ _ => ?_ | refine .map ?_ | refine calls_before ?_ fun _ => ?_
variable (cap : ℕ) (H : Bytes → Out) (E : Rho → Mat) (sl : Key.Slots L)
theorem ofProc (n : PId) (st : Step p) (s : State p L) {m : ℕ}
    (hc : st = .toss → ∀ d t, (o (.inr (.inl (.coin d t)))).toNat ≤ m) : (procStep (κ := κ) sees E sl n st s).Calls o m := by
  unfold procStep
  split
  · split
    · split
      · exact (h.ofStep _ _ _ _ _ _ _ _ _ _ hc).map
      · trivial
    · trivial
  · split
    · split
      · dsimp only
        split
        · refine .ite trivial (calls_before (h.ofHash _) fun _ => calls_before (h.ofSignal _ rfl) fun _ =>
            calls_after (h.ofStep _ _ _ _ _ _ _ _ _ _ hc) fun _ => calls_before (calls_eachOf fun b => ?_) fun _ => trivial)
          cases b with
          | inl _ => trivial
          | inr _ => exact .ite trivial (h.ofTag ..)
        · exact (h.ofStep _ _ _ _ _ _ _ _ _ _ hc).map
      · split
        · refine .ite (Prog.Calls.mono ?_ (Nat.zero_le _)) trivial
          exact calls_before (h.ofPrepare _ _ _) fun _ => calls_before (h.ofSignal _ rfl) fun _ => trivial
        · trivial
    · trivial
/-- A move makes at most `m` marked calls, if each call that it can make under the mark counts at most `m`. -/
theorem ofAnswer (mv : Move p L κ) (s : State p L) {m : ℕ}
    (h₁ : ∀ x, mv = .oracle x → (o (.inr (.inl x))).toNat ≤ m)
    (h₂ : ∀ x r c t, mv = .third x r c t → (o (.inr (.inr (.keygen x r)))).toNat ≤ m)
    (h₃ : ∀ j r t v, mv = .start j r t → (o (.inr (.inr (.start j r t v)))).toNat ≤ m)
    (h₄ : ∀ n, mv = .step n .toss → ∀ d t, (o (.inr (.inl (.coin d t)))).toNat ≤ m)
    (h₅ : ∀ a x y, mv = .round3 a x y → ∀ d j g, (o (.inr (.inl (.lock d j g)))).toNat ≤ m) :
    (answerWith sees cap H E sl mv s).Calls o m := by
  have dig (pk msg) : (digest (fun x => (pure (H x) : Code p L κ Out)) pk msg).Calls o 0 := by
    simpa using Prog.Calls.digest (o := o) (k := 0) (fun x => .pure (H x) 0) pk msg
  cases mv with
  | oracle x => exact ((Prog.Calls.call _).mono (h₁ x rfl)).map
  | step n st => exact h.ofProc sees E sl n st s fun e => h₄ n (by rw [e])
  | third x r c t =>
    exact .ite (calls_before (h.ofLinks _) fun _ => .ite (calls_before (h.ofHash _) fun _ =>
      calls_after ((Prog.Calls.call _).mono (h₂ _ _ _ _ rfl)) fun _ => trivial) trivial) trivial
  | start j r t =>
    simp only [answerWith]
    split
    · exact .ite (calls_before (h.ofLinks _) fun _ => calls_after ((Prog.Calls.call _).mono (h₃ _ _ _ _ rfl)) fun _ => trivial)
        trivial
    · trivial
  | round3 a x y =>
    simp only [answerWith]
    split
    swap; · trivial
    refine .ite (calls_before (dig _ _) fun _ => .ite (calls_before (h.ofHash _) fun _ => .ite ?_ ?_) ?_) trivial
    · refine calls_before (h.ofUse _ _ _ _ _) fun _ => calls_after ((Prog.Calls.call _).mono (h₅ _ _ _ rfl _ _ _)) fun _ => ?_
      repeat' first
        | exact trivial | exact dig _ _ | exact h.ofHash _ | exact h.ofTag _ _ _ _ | exact h.ofUse _ _ _ _ _ | exact h.ofLinks _
        | exact h.ofPrepare _ _ _ | exact h.ofSignal _ rfl | exact h.ofTested _ _ _ _ | exact h.ofStreams _ _ _ _ _ _
        | refine .ite ?_ ?_ | refine calls_eachOf fun _ => ?_ | refine calls_each fun _ => ?_
        | refine calls_mapM (fun _ => ?_) _ | refine h.ofPad _ _ _ fun _ _ => ?_ | refine .map ?_ | refine calls_before ?_ fun _ => ?_
    all_goals
      refine Prog.Calls.mono ?_ (Nat.zero_le _)
      repeat' first
        | exact trivial | exact dig _ _ | exact h.ofHash _ | exact h.ofTag _ _ _ _ | exact h.ofUse _ _ _ _ _ | exact h.ofLinks _
        | exact h.ofPrepare _ _ _ | exact h.ofSignal _ rfl | exact h.ofTested _ _ _ _ | exact h.ofStreams _ _ _ _ _ _
        | refine .ite ?_ ?_ | refine calls_eachOf fun _ => ?_ | refine calls_each fun _ => ?_
        | refine calls_mapM (fun _ => ?_) _ | refine h.ofPad _ _ _ fun _ _ => ?_ | refine .map ?_ | refine calls_before ?_ fun _ => ?_
  | _ =>
    refine Prog.Calls.mono ?_ (Nat.zero_le _)
    simp only [answerWith]
    repeat' split
    all_goals
      repeat' first
        | exact trivial | exact dig _ _ | exact h.ofHash _ | exact h.ofTag _ _ _ _ | exact h.ofUse _ _ _ _ _ | exact h.ofLinks _
        | exact h.ofPrepare _ _ _ | exact h.ofSignal _ rfl | exact h.ofTested _ _ _ _ | exact h.ofStreams _ _ _ _ _ _
        | refine .ite ?_ ?_ | refine calls_eachOf fun _ => ?_ | refine calls_each fun _ => ?_
        | refine calls_mapM (fun _ => ?_) _ | refine h.ofPad _ _ _ fun _ _ => ?_ | refine .map ?_ | refine calls_before ?_ fun _ => ?_
end Spares

/-- A mark on the ideal game's moves, on the simulator's calls. -/
abbrev outer (o : Engine.Move p L → Bool) : Engine.Move p L ⊕ Own p L κ → Bool := Sum.elim o fun _ => false
section Respond
variable (cap : Cap p) {o : Engine.Move p L → Bool} {oc : Call p L κ → Bool}
theorem calls_move (mv : Engine.Move p L) {m : ℕ} (h : (o mv).toNat ≤ m) : (move mv : Outer p L κ _).Calls (outer o) m :=
  (Prog.Calls.call _).mono h
theorem calls_table (x : Own p L κ) (m : ℕ) : (table x).Calls (outer o) m := .call_zero rfl m
/-- The simulator's answer makes a marked move only for a marked call. -/
theorem calls_respond {S : ℕ} (z : Seeds p L κ S) (x : Call p L κ) (u)
    (h₀ : ∀ mv, (mv matches .coin _ | .oracle _ | .start .. | .keygen ..) = false → o mv = false)
    (h₁ : ∀ y d t, (o (.coin y)).toNat ≤ (oc (.inr (.inl (.coin d t)))).toNat)
    (h₂ : ∀ y d j g, (o (.oracle y)).toNat ≤ (oc (.inr (.inl (.lock d j g)))).toNat)
    (h₃ : ∀ j r t v, (o (.start j r t)).toNat ≤ (oc (.inr (.inr (.start j r t v)))).toNat)
    (h₄ : ∀ x r, (o (.keygen x r)).toNat ≤ (oc (.inr (.inr (.keygen x r)))).toNat) :
    (respond cap z x u).Calls (outer o) (1 * (oc x).toNat) := by
  have quiet (mv : Engine.Move p L) (m : ℕ) (e : (mv matches .coin _ | .oracle _ | .start .. | .keygen ..) = false) :
      (move mv : Outer p L κ _).Calls (outer o) m := calls_move mv (by simp [h₀ mv e])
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
      | some y => exact calls_move _ (h₁ ..)
    | lock d j g =>
      refine .map ?_
      cases u.2.lock d j g with
      | none => exact calls_table _ _
      | some y => exact calls_move _ (h₂ ..)
  · refine .map ?_
    cases x with
    | keygen x r => exact (calls_move _ (h₄ ..)).map
    | start j r t v => exact (calls_move _ (h₃ ..)).map
    | receive i r y m named =>
      simp only [hear]
      cases u.2.kids r with
      | none => trivial
      | some k => exact (quiet _ _ rfl).map
    | handoff n lab masks own =>
      simp only [hear]
      cases u.2.label lab with
      | none => trivial
      | some k => exact quiet _ _ rfl
    | round1 a msg own =>
      simp only [hear]
      cases u.2.label a.2.2.1 with
      | none => trivial
      | some k => exact (quiet _ _ rfl).map
    | round2 a msg own =>
      simp only [hear]
      cases u.2.label a.2.2.1 with
      | none => trivial
      | some k => exact (quiet _ _ rfl).map
    | round3 a x y own =>
      simp only [hear]
      cases u.2.label a.2.2.1 with
      | none => trivial
      | some k => exact quiet _ _ rfl
    | _ =>
      simp only [hear, done]
      repeat' first | exact trivial | exact quiet _ _ rfl | refine .map ?_ | split
theorem calls_keeps {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} (ν : (z : Z') → PMF (V' z)) (o : Z → Bool) (x : Z ⊕ Z') (T) :
    (keeps (V := V) ν x T).Calls o (1 * (Sum.elim o (fun _ => false) x).toNat) := by
  rw [one_mul]
  rcases x with x | x
  · exact (Prog.Calls.call x).map
  · simp only [keeps]; split
    · trivial
    · exact fun _ => trivial
theorem calls_aside {Z Z' α : Type} {V : Z → Type} {V' : Z' → Type} (ν : (z : Z') → PMF (V' z)) {o : Z → Bool}
    {c : Prog (Z ⊕ Z') (Two V V') α} {m : ℕ} (h : c.Calls (Sum.elim o fun _ => false) m) : (aside ν c).Calls o m := by
  have := Prog.Calls.serve (calls_keeps ν o) h fun _ => none
  rw [one_mul] at this
  exact this.map
variable (H : Bytes → Out) (E : Rho → Mat) (sl : Key.Slots L) {𝒜 : Adversary p L κ}
theorem calls_simulator {o' : Move p L κ → Bool} {m : ℕ} (hA : ∀ keys, (𝒜 keys).Calls o' m)
    (hh : ∀ mv s, (answerWith Role.Bad cap.n H E sl mv s).Calls oc (1 * (o' mv).toNat))
    (hr : ∀ (z : Seeds p L κ cap.runs) x u, (respond cap z x u).Calls (outer o) (1 * (oc x).toNat)) : (simulator cap H E sl 𝒜).Calls o m :=
  Prog.Calls.sample_bind fun z => calls_aside _ (by
    simpa using (Prog.Calls.serve (hr z) (Prog.Calls.serve hh (hA _) .empty) (.empty, .empty)).map)
end Respond

/-- The calls of the parties' code that the simulator may pass on as counted moves. -/
def marksCoin : Call p L κ → Bool | .inr (.inl (.coin ..)) => true | _ => false
def marksLock : Call p L κ → Bool | .inr (.inl (.lock ..)) => true | _ => false
def marksStart : Call p L κ → Bool | .inr (.inr (.start j ..)) => decide (j ∈ p.first) | _ => false
def marksKeygen : Call p L κ → Bool | .inr (.inr (.keygen (.inl j) _)) => decide (j ∈ p.first) | _ => false
theorem keeps' : Keeps := fun p L sl κ cap H E 𝒜 _ _ Qc QG Qb Rk _ hc => by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine calls_simulator (oc := marksCoin) cap H E sl (fun k => (hc k).2.2.1)
      (fun mv s => ?_) fun z x u => calls_respond (oc := marksCoin) cap z x u (fun mv e => ?_) (fun _ _ _ => le_rfl)
        (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl) fun _ _ => le_rfl
    · refine Spares.ofAnswer ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩ _ _ _ _ _ mv s ?_ ?_ ?_ ?_ ?_
      · rintro x rfl; cases x <;> simp [marksCoin]
      all_goals intros; subst_vars; simp [marksCoin]
    · cases mv <;> first | rfl | cases e
  · refine calls_simulator (oc := marksLock) cap H E sl (fun k => (hc k).2.2.2.1)
      (fun mv s => ?_) fun z x u => calls_respond (oc := marksLock) cap z x u (fun mv e => ?_) (fun _ _ _ => le_rfl)
        (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl) fun _ _ => le_rfl
    · refine Spares.ofAnswer ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩ _ _ _ _ _ mv s ?_ ?_ ?_ ?_ ?_
      · rintro x rfl; cases x <;> simp [marksLock]
      all_goals intros; subst_vars; simp [marksLock]
    · cases mv <;> first | rfl | cases e
  · refine calls_simulator (oc := marksStart) cap H E sl (fun k => (hc k).2.2.2.2.1)
      (fun mv s => ?_) fun z x u => calls_respond (oc := marksStart) cap z x u (fun mv e => ?_) (fun _ _ _ => le_rfl)
        (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl) fun _ _ => le_rfl
    · refine Spares.ofAnswer ⟨fun _ => rfl, fun _ => rfl, fun x e => ?_⟩ _ _ _ _ _ mv s ?_ ?_ ?_ ?_ ?_
      · cases x <;> first | rfl | cases e
      all_goals intros; subst_vars; simp [marksStart]
    · cases mv <;> first | rfl | cases e
  · refine calls_simulator (oc := marksKeygen) cap H E sl (fun k => (hc k).2.2.2.2.2)
      (fun mv s => ?_) fun z x u => calls_respond (oc := marksKeygen) cap z x u (fun mv e => ?_) (fun _ _ _ => le_rfl)
        (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl) fun x _ => ?_
    · refine Spares.ofAnswer ⟨fun _ => rfl, fun _ => rfl, fun x e => ?_⟩ _ _ _ _ _ mv s ?_ ?_ ?_ ?_ ?_
      · cases x <;> first | rfl | cases e
      · intros; simp [marksKeygen]
      · rintro x r c t rfl; cases x <;> simp [marksKeygen]
      all_goals intros; subst_vars; simp [marksKeygen]
    · cases mv <;> first | rfl | cases e
    · cases x <;> exact le_rfl
end GyreHelped.Links
