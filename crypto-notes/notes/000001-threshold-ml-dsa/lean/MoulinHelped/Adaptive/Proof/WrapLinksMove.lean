import MoulinHelped.Adaptive.Proof.WrapLinksTurn
/-! # Moves that use no pad keep the streams for pads and the marks -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Wrap
open Classical Finset Function Shared.Games Moulin.Proof Common Common.Hop
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {τ : Type} {K : Kit G τ} {g : Oracles} {C F : Finset (Party G)}
variable {s : State G} {t : τ} {z : Stand G} {P : Transcript G → Prop} {L : Pads G} {u : FastState G}

/-- The step keeps the state of four-round sessions. -/
def Steady {β : Type} (u : FastState G) (q : On τ (β × State G)) : Prop := ∀ t, ∀ r ∈ (q t).support, r.1.2.fast = u
theorem Steady.pure {β : Type} (b : β) (e : s.fast = u) : Steady u (pure (b, s) : On τ _) := fun _ r hr => by
  cases (PMF.mem_support_pure_iff _ _).1 hr; exact e
theorem steady_settle (c : ℕ) (p : PostCommit G (Option ReadyBatch)) : ∀ s : State G, s.fast = u → Steady u (State.settle (K.hooks g C) c p s) := by
  induction p with
  | done b => exact fun s e => .pure _ e
  | fail => exact fun s e => .pure _ e
  | send f k _ =>
    intro s e
    simp only [State.settle]
    rcases s.runs[c]? with _ | a
    · exact .pure _ e
    · intro t r hr
      obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
      obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
      cases (PMF.mem_support_pure_iff _ _).1 hr
      refine Eq.trans ?_ e
      show (bump C s a v.1).fast = _
      unfold bump; split <;> rfl
  | ask x k ih =>
    intro s e
    simp only [State.settle]
    rcases s.runs[c]? with _ | a
    · exact .pure _ e
    · intro t r hr
      obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
      obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
      rw [@fixed_serve ⟨fun _ => False⟩] at hv
      cases (PMF.mem_support_pure_iff _ _).1 hv
      exact ih _ _ (Eq.trans (by cases x <;> rfl) e) t r hr
theorem Steady.map {β γ : Type} {q : On τ (β × State G)} (h : Steady u q) (f : β → γ) : Steady u ((fun y => (f y.1, y.2)) <$> q) := fun t r hr => by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact h t y hy
theorem Steady.same {β : Type} (q : On τ β) : Steady s.fast ((·, s) <$> q) := fun t r hr => by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  rfl
theorem steady_open (c ts msg) : Steady s.fast (State.open (K.hooks g C) c ts msg s) := by
  simp only [State.open]
  split
  · split
    · split_ifs
      · exact (steady_settle _ _ _ rfl).map (·, _)
      · exact .pure _ rfl
    · exact .pure _ rfl
  · exact .pure _ rfl
section
variable [Bad]
theorem steady_enter (e : Entry G) : Steady s.fast (State.enter (K.hooks g C) e s) := by
  rw [enter_eq]
  intro t r hr
  obtain ⟨y, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
  exact steady_settle s.runs.length e.flow (s.add (e.run s y.1)) rfl y.2 r hr
theorem steady_answer (x : OnlineMove G) (long : ¬ (x matches .fastSign .. ∨ x matches .fastNext ..)) :
    Steady s.fast (State.answer (K.hooks g C) x s) := by
  cases x with
  | ora z => exact .same _
  | look => exact .pure _ rfl
  | peek c r =>
    rw [answer_peek]; split
    exacts [.same _, .pure _ rfl]
  | next c r p =>
    rw [answer_next]; split
    · exact .pure _ rfl
    · split
      exacts [.pure _ rfl, .pure _ rfl, steady_settle _ _ _ rfl]
  | sign c ts msg =>
    rw [answer_wave]; split
    · exact .pure _ rfl
    · split
      · split_ifs
        exacts [steady_settle _ _ _ rfl, .pure _ rfl]
      · exact .pure _ rfl
  | fastSign => exact (long (.inl rfl)).elim
  | fastNext => exact (long (.inr rfl)).elim
end
/-- The computation keeps the state u of four-round sessions. -/
def Calm {β : Type} (u : FastState G) (q : StateT (State G × τ) PMF β) : Prop := ∀ y, y.1.fast = u → ∀ r ∈ (q y).support, r.2.1.fast = u
section
variable {α β : Type}
theorem Calm.pure (a : α) : Calm u (pure a : StateT (State G × τ) PMF α) := fun s h r hr => by
  cases (PMF.mem_support_pure_iff _ _).1 hr; exact h
theorem Calm.bind {x : StateT (State G × τ) PMF α} {f : α → StateT (State G × τ) PMF β} (h : Calm u x) (hf : ∀ a, Calm u (f a)) :
    Calm u (x >>= f) := fun s hs r hr => by
  obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
  exact hf y.1 y.2 (h s hs y hy) r hr
theorem Calm.map {x : StateT (State G × τ) PMF α} (f : α → β) (h : Calm u x) : Calm u (f <$> x) := by
  rw [map_eq_pure_bind]; exact h.bind fun _ => .pure _
theorem Calm.pick (p : PMF α) : Calm u fun s : State G × τ => p.map (·, s) := fun s h r hr => by
  obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; exact h
end
theorem calm_answer (x : Move G) (long : ∀ y, x = .online y → ¬ (y matches .fastSign .. ∨ y matches .fastNext ..)) (w : World G) :
    Calm u (@answer (Bad.of F) G _ _ Task.plan (K.liveMode g C F) x w) := by
  let _ := Bad.of F
  have h4 (w a κ) : Calm u ((K.liveMode g C F).firstCommit w a κ) := fun y h r hr => by
    obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; exact h
  have h5 (e) : Calm u ((K.liveMode g C F).enter e) := fun y h r hr => by
    obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    obtain ⟨e', -, hv⟩ := (PMF.mem_support_bind_iff _ _ _).1 hv
    exact (steady_enter _ _ v hv).trans h
  cases x with
  | start j t => rw [answer_start]; exact Calm.bind (fun y h r hr => by cases (PMF.mem_support_pure_iff _ _).1 hr; exact h) fun _ => .pure _
  | abort c => rw [answer_stop]; exact .pure _
  | look => exact .pure _
  | online x =>
    rw [answer_after]
    refine Calm.map _ fun y h r hr => ?_
    obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact (steady_answer x (long x rfl) _ v hv).trans h
  | reply c r p =>
    rcases hh : w.hears c r p with _ | (x | q)
    · rw [answer_reply_none _ _ w hh]; exact .pure _
    · obtain ⟨a, ha⟩ := hears_inl hh
      rw [answer_reply_word _ _ w ha hh]; exact .pure _
    · obtain ⟨a, ha, -, -⟩ := hears_inr.1 hh
      rw [answer_reply _ _ w ha hh]
      refine Calm.bind ?_ fun W => Calm.bind ?_ fun v => ?_
      · unfold World.drawn
        split
        · split_ifs
          exacts [.pure _, (Calm.pick _).map _]
        · exact .pure _
      · split_ifs
        exacts [.pick _, .pure _]
      · cases q with
        | send s k => exact .pure _
        | fail => exact .pure _
        | ask x _ => exact x.elim
        | done κ =>
          rw [settle_done]
          rcases hI : ({ heard a r p v with result := some κ } : PrepRun G).transcript.sid with _ | I
          · rw [pass_none (h := hI)]; exact .pure _
          · rw [pass_eq (h := hI)]
            refine Calm.bind ?_ fun _ => (h5 _).map _
            unfold World.firstAt
            split_ifs
            exacts [.pure _, (h4 _ _ _).map _]

/-- The state with other streams for pads. -/
abbrev linked (z : Stand G) (L : Pads G) : Stand G := { z with links := L }
/-- The act uses a pad. -/
def Rounded : Act G → Prop
  | .move (.online (.fastSign ..)) | .move (.online (.fastNext ..)) => True
  | _ => False
theorem through_side (x : Move G) (long : ¬ Rounded (.move x)) : ∀ y ∈ (K.through g C x (z, t)).support,
    y.2.1.links = z.links ∧ y.2.1.s.fast.marks = z.s.fast.marks := by
  intro y hy
  obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
  obtain ⟨v', hv', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hv
  refine ⟨rfl, congrArg (·.marks) (calm_answer x (fun y e h => long ?_) z.w (z.s, t) rfl v' hv')⟩
  subst e
  cases y <;> first | trivial | simp at h
theorem history_akin {j : Party G} (h : Akin C P z.links L) (hj : j ∈ C) : (linked z L).history j = z.history j := by
  unfold Stand.history
  congr 1
  dsimp only
  generalize z.links = L₀ at h
  induction h with
  | nil => rfl
  | @cons y y' _ _ e _ ih =>
    rw [List.filter_cons, List.filter_cons, e.1]
    split_ifs
    · rw [List.map_cons, List.map_cons, ih, e.1]
      congr 2
      funext i
      rw [e.2 j i (.inr (.inl hj)), e.2 i j (.inr (.inr hj))]
    · exact ih
theorem host_plain {x : Act G} (long : ¬ Rounded x) : K.eager g C x = K.host g C x ∧
    (∀ y ∈ (K.host g C x (z, t)).support, y.2.1.links = z.links ∧ y.2.1.s.fast.marks = z.s.fast.marks) ∧
    ((∀ j, x = .fall j → z.May j → j ∈ C) → Akin C P z.links L →
      K.host g C x (linked z L, t) = (K.host g C x (z, t)).map fun y => (y.1, linked y.2.1 L, y.2.2)) := by
  have thr (x : Move G) : K.through g C x (linked z L, t) = (K.through g C x (z, t)).map fun y => (y.1, linked y.2.1 L, y.2.2) :=
    Eq.symm (PMF.map_comp ..)
  match x with
  | .fall j =>
    refine ⟨rfl, fun y hy => ?_, fun ok h => Eq.trans ?_ (PMF.pure_map _ _).symm⟩
    · cases (PMF.mem_support_pure_iff _ _).1 hy
      split_ifs <;> exact ⟨rfl, rfl⟩
    · by_cases may : z.May j
      · refine congrArg PMF.pure ((if_pos may).trans ?_)
        rw [if_pos may, history_akin h (ok j rfl may)]
        rfl
      · exact congrArg PMF.pure ((if_neg may).trans (by rw [if_neg may]))
  | .move (.start j t') =>
    refine ⟨rfl, fun y hy => ?_, fun _ _ => Eq.trans ?_ (PMF.pure_map _ _).symm⟩
    · cases (PMF.mem_support_pure_iff _ _).1 hy
      split_ifs <;> exact ⟨rfl, rfl⟩
    · by_cases b : Begins z j t'
      · exact congrArg PMF.pure ((if_pos b).trans (by rw [if_pos b]))
      · exact congrArg PMF.pure ((if_neg b).trans (by rw [if_neg b]))
  | .move (.online (.sign c ts msg)) =>
    refine ⟨rfl, fun y hy => ?_, fun _ _ => Eq.symm (PMF.map_comp ..)⟩
    obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
    exact ⟨rfl, congrArg (·.marks) (steady_open c ts msg t v hv)⟩
  | .move (.reply c r p) => exact ⟨rfl, through_side (.reply c r (z.names c p)) id, fun _ _ => thr (.reply c r (z.names c p))⟩
  | .move (.abort c) => exact ⟨rfl, through_side (.abort c) id, fun _ _ => thr (.abort c)⟩
  | .move .look => exact ⟨rfl, through_side .look id, fun _ _ => thr .look⟩
  | .move (.online (.ora o)) => exact ⟨rfl, through_side (.online (.ora o)) id, fun _ _ => thr (.online (.ora o))⟩
  | .move (.online (.next c r p)) => exact ⟨rfl, through_side (.online (.next c r p)) id, fun _ _ => thr (.online (.next c r p))⟩
  | .move (.online .look) => exact ⟨rfl, through_side (.online .look) id, fun _ _ => thr (.online .look)⟩
  | .move (.online (.peek c r)) => exact ⟨rfl, through_side (.online (.peek c r)) id, fun _ _ => thr (.online (.peek c r))⟩
  | .move (.online (.fastSign ..)) | .move (.online (.fastNext ..)) => exact (long trivial).elim
end MoulinHelped.Adaptive.Wrap
