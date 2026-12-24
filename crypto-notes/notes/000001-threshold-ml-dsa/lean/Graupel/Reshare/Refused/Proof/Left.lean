import Graupel.Reshare.Refused.Proof.Foretold
/-! # What is left of the loss -/
noncomputable section
namespace Graupel.Reshare.Refused
open Classical Finset Function Common Common.Threshold Common.Threshold.Refused.Proof
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {C : Finset (Seat L)}

/-- The reply refused. -/
abbrev no (F : Prims E L kem.CT) : (scheme F).Out := Sum.inr Reply.refused
def OnLine (w : Log (scheme F)) : Prop := ∀ i run h new aux, (w.heeded (no F)).Started i run (.reshare h new aux) →
  ∃ r r', h = ⟨w.pub.1.pk, committee r⟩ ∧ new = committee r'
variable (C) in
def Kept (first : Table → Digest) (g : Config (scheme F)) : Prop := Named first g ∧ (∀ i, g.log.Corrupt i ↔ i ∈ C) ∧ OnLine g.log
theorem Willing.onLine {first} {w : Log (scheme F)} {i h new aux} (y : Willing first w i h new aux) :
    ∃ r r', h = ⟨w.pub.1.pk, committee r⟩ ∧ new = committee r' := by
  rcases aux with a | ⟨S, d⟩
  exacts [y.elim, ⟨_, _, y.1⟩]
theorem OnLine.add {w : Log (scheme F)} (o : OnLine w) {j run x y n}
    (u : ∀ h new aux, x = .inl (.reshare h new aux) → (y = no F ∧ n = []) ∨ ∃ r r', h = ⟨w.pub.1.pk, committee r⟩ ∧ new = committee r') :
    OnLine (w.add (.step j run x y n)) := fun i r h new aux ⟨a, b, m⟩ => by
  obtain ⟨m, k⟩ := mem_heeded.1 m
  rcases List.mem_cons.1 m with e | m
  · cases e
    exact (u h new aux rfl).resolve_left k
  · exact o i r h new aux ⟨a, b, mem_heeded.2 ⟨m, k⟩⟩
theorem Kept.answer {first} (x) (g : Config (scheme F)) (o : Kept C first g) : Leaves (fun r => Kept C first r.2) ((model F).answer x g) := by
  suffices b : Leaves (fun r => (∀ i, r.2.log.Corrupt i ↔ i ∈ C) ∧ OnLine r.2.log) ((model F).answer x g) from
    (Named.answer x g o.1).and b
  rcases x with z | ⟨j, run, x⟩ | j | ⟨c, x⟩
  · exact fun _ => o.2
  · rw [answer_step]
    split_ifs with c
    · refine Leaves.bind (Leaves.of_forall (fun _ => trivial) _) fun u _ => ?_
      have : Leaves (fun r => ∀ h new aux, x = .inl (.reshare h new aux) → (r.1.1.1 = no F ∧ r.1.1.2 = []) ∨
          ∃ r r', h = ⟨g.log.pub.1.pk, committee r⟩ ∧ new = committee r') (g.step j run x u) := by
        rcases x with (_ | ⟨h, new, aux⟩ | _ | _ | _) | _
        case inl.reshare =>
          by_cases y : Willing (first g.log.pub.1) g.log j h new aux
          · exact Leaves.of_forall (fun _ _ _ _ e => by cases e; exact .inr y.onLine) _
          · rw [(Named.foretold g o.1).refuses j run h new aux u c.1 y]
            exact fun _ _ _ _ => .inl ⟨rfl, rfl⟩
        all_goals exact Leaves.of_forall (fun _ _ _ _ => nofun) _
      exact Leaves.bind this fun r a => ⟨fun i => by simpa [Log.Corrupt, Log.add] using o.2.1 i, o.2.2.add a⟩
    · exact o.2
  · rw [Model.answer, if_neg fun c => c.1]
    exact o.2
  · exact x.elim
theorem kept_start {first pub state shared} (n : Named (F := F) first ⟨⟨pub, C.toList.map .corrupt⟩, state, shared⟩) :
    Kept C first ⟨⟨pub, C.toList.map .corrupt⟩, state, shared⟩ :=
  ⟨n, fun i => by simp [Log.Corrupt], fun _ _ _ _ _ ⟨_, _, m⟩ => by simpa using (mem_heeded.1 m).1⟩
attribute [local irreducible] rings dealt Prog.via in
theorem kept_setup : Leaves (fun d => Kept C (dealtName F) ⟨⟨d.1, C.toList.map .corrupt⟩, d.2.1, d.2.2⟩) (scheme F).setup :=
  leaves_two _ _ _ fun k d => kept_start (named_cores k.1 d.1 d.2 k.2 _)
theorem Kept.protects {first} {g : Config (scheme F)} (o : Kept C first g) (fit : ∀ r : L.Place, #{s ∈ C | s.1 = r ∧ s.2.val < L.n r} < L.t r) :
    (model F).Protects (g.log.heeded (no F)) true ⟨g.log.pub.1.pk, committee 0⟩ := by
  have honest (h c) : ¬ (model F).Honest (g.log.heeded (no F)) h c ↔ c ∈ C := by
    rw [honest_heeded, ← o.2.1]
    exact ⟨fun n => by_contra fun k => n ⟨⟨c, rfl, trivial⟩, fun ⟨_, e, a, _⟩ => k (e ▸ a)⟩, fun k n => n.2 ⟨c, rfl, k, fun a => a.1⟩⟩
  have few (r : L.Place) (k) : #{c ∈ (committee (EK := kem.EK) r).parties | ¬ (model F).Honest (g.log.heeded (no F)) ⟨k, committee r⟩ c} < L.t r := by
    refine lt_of_le_of_lt (card_le_card fun c m => ?_) (fit r)
    obtain ⟨a, b⟩ := mem_filter.1 m
    exact mem_filter.2 ⟨(honest _ c).1 b, (mem_filter.1 a).2⟩
  have line (h) (a : (model F).Reach (g.log.heeded (no F)) true ⟨g.log.pub.1.pk, committee 0⟩ h) : ∃ r, h = ⟨g.log.pub.1.pk, committee r⟩ := by
    induction a with
    | first => exact ⟨0, rfl⟩
    | @next h new _ a ih =>
      obtain ⟨r, rfl⟩ := ih
      obtain ⟨aux, a⟩ := a
      rw [if_pos rfl] at a
      by_contra n
      refine (few r g.log.pub.1.pk).not_ge (a.trans (card_le_card fun c m => ?_))
      obtain ⟨m, ⟨i, -, run, s⟩ | b⟩ := mem_filter.1 m
      · obtain ⟨_, r', -, rfl⟩ := o.2.2 _ _ _ _ _ s
        exact (n ⟨r', rfl⟩).elim
      · exact mem_filter.2 ⟨m, b⟩
  refine ⟨.inl rfl, fun h a => ?_⟩
  obtain ⟨r, rfl⟩ := line h a
  exact few r _
attribute [local irreducible] Model.answer Model.play Leaves scheme Kept in
theorem kept_play {α : Type} (A : Threshold.Adversary (scheme F) α) :
    Leaves (fun r => Kept C (dealtName F) r.2) ((model F).play C A) :=
  leaves_play (M := model F) (I := Kept C (dealtName F)) kept_setup Kept.answer A
attribute [local irreducible] Model.answer Model.play Leaves Model.Protects in
theorem left : Left := fun _ _ _ _ _ => ⟨fun _ _ _ _ _ _ n y => let ⟨_, r, _, e⟩ := Willing.onLine y; n r e,
  fun _ A => (kept_play A).mono fun _ o => ⟨o.2.2, o.protects⟩⟩
end Graupel.Reshare.Refused
