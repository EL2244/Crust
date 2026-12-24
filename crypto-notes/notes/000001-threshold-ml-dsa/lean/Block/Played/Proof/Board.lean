import Block.Played.Proof.Desk
/-! # What the paths use of a board -/
noncomputable section
namespace Block.Played
open Common Common.Threshold Common.Channels Finset Classical Function
variable {Id : Type} {ρ : Rounds Id} {U : ρ.Cx → Prop} {B : Board ρ} {i : Id} {a : ρ.At} {bad : Id → Prop}

/-- Outside the contexts `U` nothing is committed, and the checks `ps` pass. -/
def Clear (bad : Id → Prop) (U : ρ.Cx → Prop) (ps : List (Id × ρ.At)) (B : Board ρ) : Prop :=
  (∀ (a : ρ.At) j, ¬ U (ρ.ctx a.1) → ¬ B.used j (ρ.ctx a.1) ∧ B.counted a j = none) ∧ ∀ x ∈ ps, B.leave x.1 = some x.2 ∧ B.Passes bad x.2
def Sworn (U : ρ.Cx → Prop) (i : Id) (a : ρ.At) (δ : ρ.D) (B : Board ρ) : Prop := B.vowed a i = some δ ∧ B.counted a i = none ∧
  ∀ (y : ρ.At) j, ¬ U (ρ.ctx y.1) → ρ.ctx y.1 ≠ ρ.ctx a.1 → ¬ B.used j (ρ.ctx y.1) ∧ B.counted y j = none
theorem clear_commit {δ} (m : ρ.Member i a) (n : ¬ U (ρ.ctx a.1)) (h : Clear bad U [] B) : Sworn U i a δ (B.act bad i (.commit a δ)).2 := by
  refine ⟨?_, (h.1 a i n).2, fun y j u e => ⟨fun q => q.elim (h.1 y j u).1 fun q => e q.2.2, (h.1 y j u).2⟩⟩
  show (if _ then _ else _ : _ → _ → _) a i = _
  rw [if_pos ⟨m, (h.1 a i n).1⟩]; simp [put]
theorem sworn_release {δ σ U'} (one : honest bad a.2 = {i}) (h : Sworn U i a δ B) (e : σ + δ = 0) (hU : ∀ x, ¬ U' x → ¬ U x ∧ x ≠ ρ.ctx a.1) :
    ∃ B', (B.look bad (.offer i (some (a, σ)) (some a))).2.act bad i (.release a) = (True, B') ∧ Clear bad U' [(i, a)] B' := by
  refine ⟨_, by simp only [Board.act, Board.look, update_self]; exact if_pos ⟨trivial, by rw [h.1]; rfl, h.2.1⟩, fun y j u => ?_, fun x hx => ?_⟩
  · have ne : y ≠ a := fun e => (hU _ u).2 (e ▸ rfl)
    have := h.2.2 y j (hU _ u).1 (hU _ u).2
    exact ⟨this.1, (congrFun (@update_of_ne _ _ (fun _ _ => propDecidable _) _ _ ne _ _) j).trans this.2⟩
  · cases List.mem_singleton.1 hx
    exact ⟨by simp, δ, by simp [Board.check, Channels.total, one, put, h.1], by simp [one, put, e]⟩
theorem clear_watch {j} (ne : j ≠ i) (h : Clear bad U [(i, a)] B) : Clear bad U [(j, a), (i, a)] (B.look bad (.offer j none (some a))).2 := by
  have := h.2 _ List.mem_cons_self
  refine ⟨h.1, fun x hx => ?_⟩
  rcases List.mem_pair.1 hx with rfl | rfl
  exacts [⟨by simp [Board.look], this.2⟩, ⟨(update_of_ne ne.symm ..).trans this.1, this.2⟩]
variable {τ : Types} {O : Type} {R : O → Type} {S : Scheme τ O R} {w : Log S} {p : τ.Id} {n : ℕ} {x o l}
theorem started_add {j k c} : (w.add (.step p n x o l)).Started j k c ↔ w.Started j k c ∨ (j = p ∧ k = n ∧ x = .inl c) := by
  simp only [Log.Started, Log.add, List.mem_cons, Event.step.injEq]
  exact ⟨fun ⟨a, b, q⟩ => q.symm.imp (fun q => ⟨a, b, q⟩) fun q => ⟨q.1, q.2.1, q.2.2.1.symm⟩,
    fun q => q.elim (fun ⟨a, b, q⟩ => ⟨a, b, .inr q⟩) fun q => ⟨o, l, .inl ⟨q.1, q.2.1, q.2.2.symm, rfl, rfl⟩⟩⟩
theorem noted_add {j k y} : (w.add (.step p n x o l)).Noted j k y ↔ w.Noted j k y ∨ (j = p ∧ k = n ∧ y ∈ l) := by
  simp only [Log.Noted, Log.add, List.mem_cons, Event.step.injEq]
  exact ⟨fun ⟨a, b, c, q, m⟩ => q.symm.imp (fun q => ⟨a, b, c, q, m⟩) fun q => ⟨q.1, q.2.1, by rw [← q.2.2.2.2]; exact m⟩,
    fun q => q.elim (fun ⟨a, b, c, q, m⟩ => ⟨a, b, c, .inr q, m⟩) fun q => ⟨x, o, l, .inl ⟨q.1, q.2.1, rfl, rfl, rfl⟩, q.2.2⟩⟩
theorem corrupt_add : (w.add (.step p n x o l)).Corrupt = w.Corrupt := by
  funext j; simp [Log.Corrupt, Log.add]
end Block.Played
