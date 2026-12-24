import MoulinMajority.Sealed.Proof.More
import MoulinMajority.Sealed.Identify.Proof.Plan
/-! # Each process under an identifier has a step in the log -/
noncomputable section
namespace MoulinMajority.Sealed.Identify
open Classical Finset Function Common Common.Threshold Common.Hop
variable {G : Setup} {V α : Type} {D : Form G V}

def Marked (w : Log (layered D)) (desk : Party G → Desk G V) : Prop := ∀ i p, ∀ a ∈ (desk i).procs p, a.depth ≠ 0 →
  ∃ run x y n notes, .step i run x (y, some (a.t, a.rid, n)) notes ∈ w.events
theorem desk_marks (q : Desk G V) (i l x) : Pay (fun _ => 0) (q.step i D l x) 0 fun y =>
    ∀ p, ∀ a ∈ y.2.procs p, a.depth ≠ 0 → (∃ p', a ∈ q.procs p') ∨ ∃ n, y.1.2 = some (a.t, a.rid, n) := by
  have old : ∀ p, ∀ a ∈ q.procs p, a.depth ≠ 0 → (∃ p', a ∈ q.procs p') ∨ ∃ n, (none : Option (Task G × Dig × ℕ)) = some (a.t, a.rid, n) :=
    fun p _ m _ => .inl ⟨p, m⟩
  rcases x with x | ⟨p, t, z⟩ | ⟨p, p'⟩ | ⟨p, z⟩
  · cases x <;> exact .ret old
  · rw [Desk.step]; split_ifs
    swap; · exact .ret old
    refine .map _ ((Pay.free _).mono le_rfl fun _ _ k a m d => ?_)
    by_cases e : k = p
    · subst e; simp only [update_self] at m; cases m; exact (d rfl).elim
    · simp only [update_of_ne e] at m; exact .inl ⟨k, m⟩
  · refine .ret fun k a m _ => .inl ?_
    dsimp only at m; split_ifs at m
    · by_cases e : k = p'
      · subst e; simp only [update_self] at m; exact ⟨p, m⟩
      · simp only [update_of_ne e] at m; exact ⟨k, m⟩
    · exact ⟨k, m⟩
  · rw [Desk.step]; split
    swap; · exact .ret old
    refine Pay.bind (n := 0) (m := 0) (Pay.free _) fun y _ => ?_
    rcases y with _ | ⟨y, b⟩
    · exact .ret old
    refine .ret fun k a m d => ?_
    by_cases e : k = p
    · subst e; simp only [update_self] at m; cases m
      exact .inr ⟨_, if_neg d⟩
    · simp only [update_of_ne e] at m; exact .inl ⟨k, m⟩
theorem marked_step (x) {c : Config (layered D)} (h : Marked c.log fun i => (c.state i).2) :
    Pay (fun _ => 0) ((model D).answer x c) 0 fun y => Marked y.2.log fun i => (y.2.state i).2 := by
  cases x with
  | oracle z => exact .map _ ((Pay.free _).mono le_rfl fun _ _ => h)
  | corrupt i => rw [Model.answer, if_neg fun u => u.1]; exact .ret h
  | ideal _ x => exact x.elim
  | step i run x =>
    rw [Model.answer]; split_ifs
    swap; · exact .ret h
    have k (v) : Pay (fun _ => 0) ((layered D).step i run x v (c.state i)) 0 fun y =>
        ∀ p, ∀ a ∈ y.2.2.procs p, a.depth ≠ 0 → (∃ p', a ∈ (c.state i).2.procs p') ∨ ∃ n, y.1.1.2 = some (a.t, a.rid, n) :=
      Pay.via (w := fun _ => 0) (Pay.map _ ((desk_marks (D := D) _ i _ x).via fun _ => Pay.free _)) fun _ => Pay.free _
    refine Pay.bind (n := 0) (m := 0) (Pay.free _) fun v _ => Pay.bind (n := 0) (m := 0) ((k v).serve (fun _ _ => Pay.free _) _) fun ⟨⟨y, s⟩, _⟩ u => .ret
      fun j p a m d => ?_
    have up {j : Party G} : (∃ run x y n notes, Event.step j run x (y, some (a.t, a.rid, n)) notes ∈ c.log.events) →
        ∃ run' x' y' n notes, Event.step j run' x' (y', some (a.t, a.rid, n)) notes ∈ (c.log.add (.step i run x y.1 y.2)).events :=
      fun ⟨r, x, y, n, l, v⟩ => ⟨r, x, y, n, l, .tail _ v⟩
    by_cases e : j = i
    · subst e; simp only [update_self] at m
      rcases u p a m d with ⟨p', v⟩ | ⟨n, v⟩
      · exact up (h j p' a v d)
      · exact ⟨run, x, y.1.1, n, y.2, by rw [← v]; exact .head _⟩
    · have q : a ∈ (c.state j).2.procs p := @update_of_ne _ _ (fun a b => propDecidable (a = b)) _ _ e s c.state ▸ m
      exact up (h j p a q d)
/-- The event may ask for the marks. -/
theorem marked_le (P : Config (layered D) → Prop) (A : Threshold.Adversary (layered D) α) :
    (model D).adv (.random (Oracle.law G)) G.corrupt (fun _ g => pure (P g)) A ≤
      (model D).adv (.random (Oracle.law G)) G.corrupt (fun _ g => pure (P g ∧ Marked g.log fun i => (g.state i).2)) A := by
  have := countable_oracle (G := G)
  rw [adv_eq', adv_eq']
  refine on_le _ (fun _ c c' => c = c' ∧ Marked c.log fun i => (c.state i).2) (fun g F F' h => avg_le_avg fun y m => h _ _ _ ⟨rfl, ?_⟩)
    (fun g x c c' F F' ⟨u, s⟩ h => u ▸ avg_le_avg fun y m => h _ _ _ ⟨rfl, (marked_step x s).support g y m⟩) (fun g f c c' ⟨u, s⟩ => ?_) A
  · refine Pay.support (w := fun _ => 0) (n := 0) (P := fun y : Start D × Config (layered D) => Marked y.2.log fun i => (y.2.state i).2) (.map _ ?_) g y m
    exact Pay.bind (n := 0) (m := 0) (Pay.free _) fun _ _ => Pay.bind (n := 0) (m := 0) (Pay.free _) fun _ _ => Pay.bind (n := 0) (m := 0) (Pay.free _) fun _ _ =>
      .ret fun _ _ _ v => by cases v
  · subst u
    by_cases v : P c <;> simp [v, s]
end MoulinMajority.Sealed.Identify
