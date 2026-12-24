import MoulinHelped.Proof.LinkFindSound
noncomputable section
namespace MoulinHelped.ByteBlame.Road.Empty
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Linking.Keep MoulinHelped.Linking.Mch MoulinHelped.ByteBlame.Finding
variable {G : Setup} {α β : Type} {m : CoordRuns G} {z : St G}

def All (P : β → Prop) (p : Coordinator G β) : Prop := ∀ m, Any (fun r => P r.1) (p m)
theorem all_then {P : β → Prop} (p : Coordinator G α) {f : α → Coordinator G β} (h : ∀ a, All P (f a)) : All P (p >>= f) :=
  fun m => any_then (p m) fun r => h r.1 r.2
theorem All.bind {P : α → Prop} {P' : β → Prop} {p : Coordinator G α} {f : α → Coordinator G β} (h : All P p) (u : ∀ a, P a → All P' (f a)) :
    All P' (p >>= f) := fun m => by
  have := h m
  show Any _ ((p m).bind _)
  generalize p m = x at this
  induction x with
  | ret a => exact u a.1 this a.2
  | draw q f ih => exact fun b => ih b (this b)
  | ask x f ih => exact fun y => ih y (this y)
theorem all_pure {P : β → Prop} {b} (h : P b) : All (G := G) P (pure b) := fun _ => h
theorem all_ite {P : β → Prop} {c : Prop} [Decidable c] {p q : Coordinator G β} (a : c → All P p) (b : ¬ c → All P q) : All P (if c then p else q) := by
  split_ifs with e; exacts [a e, b e]
theorem All.map {P : α → Prop} {P' : β → Prop} {p : Coordinator G α} {f : α → β} (h : All P p) (u : ∀ a, P a → P' (f a)) : All P' (f <$> p) := by
  have := h.bind (P' := P') (f := fun a => pure (f a)) fun a ha => all_pure (u a ha)
  simpa only [bind_pure_comp] using this
theorem late_some {S} (p : PostCommit G β) : ∀ l v x new opens c due, All (fun r => ∀ y ∈ r.getLeft?, Finding.Nonempty y) (coordAfterCommit S p l v x new opens c due) := by
  induction p with
  | done b =>
    intros; simp only [coordAfterCommit]; refine all_then _ fun _ => all_pure ?_
    split_ifs <;> first | (rintro _ ⟨⟩; assumption) | rintro _ ⟨⟩
  | fail =>
    intros; simp only [coordAfterCommit]; refine all_then _ fun _ => all_pure ?_
    split_ifs <;> first | (rintro _ ⟨⟩; assumption) | rintro _ ⟨⟩
  | ask z f ih => intros; rw [coordAfterCommit]; exact all_then _ fun _ => ih _ _ _ _ _ _ _ _
  | send s f ih =>
    intros; rw [coordAfterCommit]
    refine all_then _ fun _ => all_ite (fun e => all_pure (by rintro _ ⟨⟩; exact e)) fun _ =>
      all_ite (fun e => all_pure (by rintro _ ⟨⟩; exact .inl e)) fun _ => ?_
    split
    · exact all_ite (fun _ => all_pure nofun) fun _ => all_then _ fun _ => ih _ _ _ _ _ _ _ _ _
    · exact all_pure (by rintro _ ⟨⟩; exact .inr (.inr (.inr rfl)))
theorem brief_some {S} (p : PostCommit G β) : ∀ l v x new c, All (fun r => ∀ y ∈ r, Finding.Nonempty y) (fastSession S p l v x new c) := by
  induction p with
  | done b =>
    intros; simp only [fastSession]; refine all_then _ fun _ => all_pure ?_
    split_ifs with e
    exacts [by rintro _ ⟨⟩; exact .inr (.inl e), nofun]
  | fail =>
    intros; simp only [fastSession]; refine all_then _ fun _ => all_pure ?_
    split_ifs with e
    exacts [by rintro _ ⟨⟩; exact .inr (.inl e), nofun]
  | ask z f ih => intros; rw [fastSession]; exact all_then _ fun _ => ih _ _ _ _ _ _
  | send s f ih =>
    intros; rw [fastSession]
    exact all_then _ fun _ => all_ite (fun e => all_pure (by rintro _ ⟨⟩; exact e)) fun _ =>
      all_ite (fun _ => all_pure nofun) fun _ => all_then _ fun _ => all_then _ fun _ => ih _ _ _ _ _ _ _

theorem waves_some {S} (l : Link G) (c n) : ∀ p signed, All (fun r => ∀ y ∈ r.1, Finding.Nonempty y) (signingSessions l S c n p signed) := by
  induction n with
  | zero => exact fun _ _ => all_pure nofun
  | succ n ih =>
    intro p signed; rw [signingSessions]
    refine all_then _ fun a => ?_
    dsimp only; split
    · refine all_then _ fun _ => All.bind (P := fun r => ∀ y ∈ r.getLeft?, Finding.Nonempty y) ?_ ?_
      · split_ifs
        · exact (brief_some _ _ _ _ _ _).map fun r h => by
            cases r with
            | none => exact nofun
            | some y => rintro _ ⟨⟩; exact h y rfl
        · exact late_some _ _ _ _ _ _ _ _
      rintro (y | y) u
      exacts [all_pure u, all_then _ fun _ => ih _ _]
    · exact all_pure nofun

end MoulinHelped.ByteBlame.Road.Empty
