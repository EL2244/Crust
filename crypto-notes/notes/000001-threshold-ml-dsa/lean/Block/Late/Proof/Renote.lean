import Block.Late.Statement.Scheme
import Block.Proof.Core.Local
/-! # A scheme with other notes runs as the scheme does -/
noncomputable section
namespace Block.Late
open Common Common.Threshold Moulin Classical Function
open MoulinTracked.Signer (Kit Slot row)
set_option linter.unusedSectionVars false
variable [kit : Kit]
variable {O : Type} {R : O → Type} {S : Scheme τ O R} {re : ℕ → Command τ ⊕ S.In → S.State → List (Note τ) → List (Note τ)}

theorem leaves_imp {Z α : Type} {V : Z → Type} {P P' : α → Prop} {p : Prog Z V α} (h : Leaves P p) (i : ∀ a, P a → P' a) : Leaves P' p := by
  induction p with
  | ret a => exact i a h
  | draw d k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun b => ih b (h b)
@[reducible] def un : Move (renote S re) → Move S
  | .oracle z => .oracle z | .step i n x => .step i n x | .corrupt i => .corrupt i | .ideal c x => .ideal c x
/-- The reply with the new notes. -/
def mend (st : ℕ → S.State) : (x : Move (renote S re)) → (un x).Reply → x.Reply
  | .oracle _, r => r
  | .step i n x, r => Option.map (fun o => (o.1, re n x (st i) o.2)) r
  | .corrupt _, r => r
  | .ideal .., r => r
/-- The log with the new notes. -/
def grow (st : ℕ → S.State) (w : Log (renote S re)) : (x : Move (renote S re)) → (un x).Reply → Log (renote S re)
  | .step i n x, r => Option.elim r w fun o => w.add (.step i n x o.1 (re n x (st i) o.2))
  | .oracle _, _ | .corrupt _, _ | .ideal .., _ => w
/-- The two logs have the same corruptions and starts. -/
def Twin {O' : Type} {R' : O' → Type} {S' : Scheme τ O' R'} (w : Log S) (w' : Log S') : Prop :=
  w.Corrupt = w'.Corrupt ∧ w.Started = w'.Started
theorem started_add {w : Log S} {i n x o l j k c} :
    (w.add (.step i n x o l)).Started j k c ↔ w.Started j k c ∨ (j = i ∧ k = n ∧ x = .inl c) := by
  simp only [Log.Started, Log.add, List.mem_cons, Event.step.injEq]
  exact ⟨fun ⟨a, b, q⟩ => q.symm.imp (fun q => ⟨a, b, q⟩) fun q => ⟨q.1, q.2.1, q.2.2.1.symm⟩,
    fun q => q.elim (fun ⟨a, b, q⟩ => ⟨a, b, .inr q⟩) fun q => ⟨o, l, .inl ⟨q.1, q.2.1, q.2.2.symm, rfl, rfl⟩⟩⟩
theorem noted_add {w : Log S} {i n x o l j k y} :
    (w.add (.step i n x o l)).Noted j k y ↔ w.Noted j k y ∨ (j = i ∧ k = n ∧ y ∈ l) := by
  simp only [Log.Noted, Log.add, List.mem_cons, Event.step.injEq]
  exact ⟨fun ⟨a, b, c, q, m⟩ => q.symm.imp (fun q => ⟨a, b, c, q, m⟩) fun q => ⟨q.1, q.2.1, by rw [← q.2.2.2.2]; exact m⟩,
    fun q => q.elim (fun ⟨a, b, c, q, m⟩ => ⟨a, b, c, .inr q, m⟩) fun q => ⟨x, o, l, .inl ⟨q.1, q.2.1, rfl, rfl, rfl⟩, q.2.2⟩⟩
theorem corrupt_add {w : Log S} {i n x o l} : (w.add (.step i n x o l)).Corrupt = w.Corrupt := by
  funext j; simp [Log.Corrupt, Log.add]
variable (Q : Caps) {c : Config S} {w : Log (renote S re)} (h : Twin c.log w)
include h
theorem answer_renote (x : Move (renote S re)) : (capped (renote S re) Q).answer x ⟨w, c.state, c.shared⟩ =
    (fun r => (mend c.state x r.1, ⟨grow c.state w x r.1, r.2.state, r.2.shared⟩)) <$> (capped S Q).answer (un x) c := by
  have link (bad i) : (renote S re).link bad i = S.link bad i := funext fun | .inl _ => rfl | .inr _ => rfl
  cases x with
  | oracle z => rfl
  | step i n x =>
    have e : (¬ w.Corrupt i ∧ (capped (renote S re) Q).allows w i n x ∧ (x.isLeft → ∀ t, ¬ w.Started i n t)) ↔
        ¬ c.log.Corrupt i ∧ (capped S Q).allows c.log i n x ∧ (x.isLeft → ∀ t, ¬ c.log.Started i n t) := by
      simp only [capped, ← h.1, ← h.2]
    by_cases q : ¬ c.log.Corrupt i ∧ (capped S Q).allows c.log i n x ∧ (x.isLeft → ∀ t, ¬ c.log.Started i n t)
    · refine (if_pos (e.2 q)).trans (Eq.trans ?_ (congrArg _ (if_pos q).symm))
      simp only [← h.1, link, serve_map, _root_.map_bind, bind_map_left, map_pure]; rfl
    · refine (if_neg (mt e.1 q)).trans (Eq.trans ?_ (congrArg _ (if_neg q).symm)); rfl
  | corrupt i => simp only [Model.answer, capped, Model.static, false_and, if_false]; rfl
  | ideal k y =>
    by_cases q : ∀ i ∈ k, c.log.Corrupt i
    · refine (if_pos (h.1 ▸ q)).trans (Eq.trans ?_ (congrArg _ (if_pos q).symm))
      simp only [← h.1, Functor.map_map]; rfl
    · refine (if_neg (h.1 ▸ q)).trans (Eq.trans ?_ (congrArg _ (if_neg q).symm)); rfl
theorem twin_step (x : Move (renote S re)) : Leaves (fun r => Twin r.2.log (grow c.state w x r.1)) ((capped S Q).answer (un x) c) := by
  cases x with
  | oracle z => exact fun _ => h
  | step i n x =>
    simp only [Model.answer]
    split_ifs
    swap; · exact h
    refine Core.leaves_seq _ fun _ => Core.leaves_seq _ fun r => ⟨corrupt_add.trans (h.1.trans corrupt_add.symm), ?_⟩
    funext j k t
    exact propext (started_add.trans (h.2 ▸ started_add.symm))
  | corrupt i => simp only [Model.answer, capped, Model.static, false_and, if_false]; exact h
  | ideal k y =>
    simp only [Model.answer]
    split_ifs
    · exact Core.leaves_map _ fun _ => h
    · exact h
end Block.Late
