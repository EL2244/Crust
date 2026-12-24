import GyreHelped.Links.Statement.Places
import GyreHelped.Links.Proof.Keeps
import GyreHelped.Links.Proof.Opens
/-! # Calls at streams, in the parties' code and in the links -/
noncomputable section
namespace GyreHelped.Links.Places
open Classical Finset Function Common Common.Channels GyreHelped.Engine
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key}

/-- A call of the links at a stream. -/
def longAsk : (net p L).Ask κ → Bool
  | .use _ _ _ _ y => (ofValue (L := L) y).isSome | .raw x => (ofRaw x).isSome | _ => false
/-- A call of the parties' code at a stream. -/
def longCall : Call p L κ → Bool := Sum.elim longAsk fun _ => false
section Code
variable (sees : Role p → Prop)
theorem lAsk (x) : (Links.ask x : Code p L κ _).Calls longCall 0 := .call_zero rfl 0
theorem lHash (x) : (Links.hash x : Code p L κ _).Calls longCall 0 := .call_zero rfl 0
theorem lSignal (x) : (signal x : Code p L κ _).Calls longCall 0 := .call_zero rfl 0
theorem lTag (r a b z) : (tag r a b z : Code p L κ _).Calls longCall 0 := .call_zero rfl 0
theorem lUse (r a b out y) (h : (ofValue (L := L) y).isSome = false) : (use r a b out y : Code p L κ _).Calls longCall 0 :=
  .call_zero (by exact h) 0
theorem lLinks (x) (h : longAsk x = false) : (links x : Code p L κ _).Calls longCall 0 := .call_zero (by exact h) 0
theorem lTested (r a z τ) : (tested r a z τ : Code p L κ _).Calls longCall 0 := by
  unfold tested
  exact .map (calls_each fun _ => .ite trivial (lLinks _ rfl))
theorem lStreams (r rid k a out) : (streams sees r rid k a out : Code p L κ _).Calls longCall (p.M + p.N) := by
  unfold streams
  split
  · have := Prog.Calls.each (o := longCall (p := p) (L := L) (κ := κ)) (n := Fintype.card (Role p)) (a := 1)
      (f := fun i => (fun b : Role p => if sees b ∧ (b.isLeft ∨ rid = none ∧ k = 0 ∧ p.settingA = false) then
        (match rid with
        | some rid => stream <$> use r a b out (.deal rid ⟨k, ‹_›⟩)
        | none => stream <$> use r a b out (.keyDeal r ⟨k, ‹_›⟩)) else (pure 0 : Code p L κ _)) ((Fintype.equivFin (Role p)).symm i))
      fun i => .ite (by split <;> exact (Prog.Calls.call_one _).map) trivial
    exact (this.mono (by simp)).map
  · trivial
theorem lPad {Γ : Type} [AddCommGroup Γ] (j S) {read : Fin p.N → Bool → Code p L κ Γ} (hr : ∀ i b, (read i b).Calls longCall 0) :
    (pad sees j S read).Calls longCall 0 := (calls_each fun _ => .ite (.ite (hr _ _) (hr _ _).map) (.pure _ _)).map
end Code

variable {S : ℕ}
/-- The real links call the oracle at a stream only for a call at a stream, and once. -/
theorem real_long (pub : (net p L).Pair S → κ.EK) (own) (x : (net p L).Ask κ) (b) :
    (Net.real pub own x b).Calls (Sum.elim (fun _ => false) fun z => (ofRaw z).isSome) (1 * (longAsk x).toNat) := by
  have o (y : (net p L).Raw κ) (h : (ofRaw y).isSome = false) :
      (Net.oracle (S := S) y).Calls (Sum.elim (fun _ => false) fun z => (ofRaw z).isSome) 0 := .call_zero (by exact h) 0
  have e (y) (k : κ.EK) : (Net.encapsulate (N := net p L) (S := S) y k).Calls
      (Sum.elim (fun _ => false) fun z => (ofRaw z).isSome) 0 := by
    cases y; exacts [.sample _ _, .call_zero rfl 0]
  have k (y) : (Net.kem (N := net p L) (κ := κ) (S := S) y).Calls (Sum.elim (fun _ => false) fun z => (ofRaw z).isSome) 0 :=
    .call_zero rfl 0
  have pe {β : Type} (a : (net p L).P) {f : (net p L).P → Net.Code (net p L) κ S β} (h : ∀ b, (f b).Calls (Sum.elim (fun _ => false) fun z => (ofRaw z).isSome) 0) :
      (Net.peers a f).Calls (Sum.elim (fun _ => false) fun z => (ofRaw z).isSome) 0 := by simpa using calls_peers (m := 0) a h
  obtain ⟨b, l⟩ := b
  rw [one_mul]
  cases x with
  | raw x => exact (Prog.Calls.call _).map
  | use r me q out y =>
    simp only [Net.real]
    refine .map ?_
    unfold Option.elim
    split
    · exact .ite (Prog.Calls.call _) (Prog.Calls.call _)
    · trivial
  | _ =>
    show Prog.Calls _ _ 0
    simp only [Net.real]
    repeat' first
      | exact trivial | exact o _ rfl | exact e _ _ | exact k _ | refine pe _ fun _ => ?_ | refine calls_eachOf fun _ => ?_
      | refine .map ?_ | refine .sample_bind fun _ => ?_ | refine calls_before ?_ fun _ => ?_ | split | (unfold Option.elim; split)
/-- A mark that spares all cells but values. -/
def Values {N : Net} (o : N.Cell κ → Bool) : Prop :=
  ∀ w, (w matches .inl (.use ..) | .inr (.use ..)) = false → o w = false
theorem ideal_marks {N : Net} {o : N.Cell κ → Bool} (ho : Values o) (z : Kem.Seeds κ (N.Pair S) (N.Link S)) (x : N.Ask κ) (b) {m : ℕ}
    (hr : ∀ y, x = .raw y → (o (.inl y)).toNat ≤ m)
    (hu : ∀ r me q out y, x = .use r me q out y → (∀ k a c, (o (.inl (.use k a c y))).toNat ≤ m) ∧ ∀ a c, (o (.inr (.use r a c y))).toNat ≤ m) :
    (Net.ideal z x b).Calls o m := by
  have pu (y : N.Raw κ) (h : (y matches .use ..) = false) : (Net.pub y).Calls o 0 := .call_zero (ho _ (by cases y <;> simp_all)) 0
  have pr (y : N.Hidden κ) (h : (y matches .use ..) = false) : (Net.priv y).Calls o 0 := .call_zero (ho _ (by cases y <;> simp_all)) 0
  have e (y) (k : κ.EK) : (Net.enclose z y k).Calls o 0 := by cases y; exacts [.sample _ _, trivial]
  have kw (f r σ a q m c) : (Net.keyWith z f r σ a q m c).Calls o 0 := .ite trivial (.ite (pr _ rfl) (pu _ rfl))
  have pe {β : Type} (a : N.P) {f : N.P → N.Tables κ β} (h : ∀ b, (f b).Calls o 0) : (Net.peers a f).Calls o 0 := by
    simpa using calls_peers (m := 0) a h
  cases x with
  | raw x => exact ((Prog.Calls.call _).mono (hr x rfl)).map
  | use r me q out y =>
    obtain ⟨h₁, h₂⟩ := hu _ _ _ _ _ rfl
    simp only [Net.ideal]
    unfold Option.elim
    split
    · exact .ite (.ite ((Prog.Calls.call _).mono (h₂ ..)).map ((Prog.Calls.call _).mono (h₂ ..)).map)
        (.map (.ite ((Prog.Calls.call _).mono (h₁ ..)) ((Prog.Calls.call _).mono (h₁ ..))))
    · trivial
  | _ =>
    refine Prog.Calls.mono ?_ (Nat.zero_le _)
    simp only [Net.ideal]
    repeat' first
      | exact trivial | exact pu _ rfl | exact pr _ rfl | exact e _ _ | exact kw _ _ _ _ _ _ _ | refine pe _ fun _ => ?_
      | refine calls_eachOf fun _ => ?_ | refine .ite ?_ ?_ | refine .map ?_ | refine calls_before ?_ fun _ => ?_ | split
      | (unfold Option.elim; split)
/-- The same for the ideal links. -/
theorem ideal_long (z : Kem.Seeds κ ((net p L).Pair S) ((net p L).Link S)) (x : (net p L).Ask κ) (b) :
    (Net.ideal z x b).Calls (fun w => (ofOwn (.inr w)).isSome) (1 * (longAsk x).toNat) := by
  rw [one_mul]
  refine ideal_marks (fun w h => ?_) z x b ?_ ?_
  · rcases w with w | w <;> cases w <;> first | rfl | cases h
  · rintro y rfl; exact le_rfl
  · rintro r me q out y rfl; exact ⟨fun _ _ _ => le_rfl, fun _ _ => le_rfl⟩
end GyreHelped.Links.Places
