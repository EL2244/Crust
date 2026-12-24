import RobustTables.Proof.Ahead.Pairs.Rear
import RobustTables.Proof.Ahead.Pairs.Front

/-! # No key of an honest pair opens, and honest parties are cleared -/
noncomputable section
namespace RobustTables
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Finset Function Classical Firm After
namespace Pairs
variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {Q : ℕ} {key : Key} {ε : ℝ} (g : All X)

/-- The parts of the fixed functions. -/
def hashOf : Hasher Unit := fun z t => .pure (g (.inl (.inl (.inl z))), t)
def wiresOf : Wires X := fun z => g (.inl (.inl (.inr z)))
def latesOf : Lates X := fun z => g (.inl (.inr z))
theorem fixed_rear {β : Type} (c : X.Rear β) :
    fixed g (lift c) = (lawWith (rearBy (hashOf g) (wiresOf g) (latesOf g)) c ()).map Prod.fst := by
  rw [fixed_lift, fixed_eq_lawWith]
  refine congrArg (fun h => (lawWith h c ()).map Prod.fst) (funext₂ fun z t => ?_)
  rcases z with (z | z) | z <;> rfl
theorem mem_rear {β : Type} {c : X.Rear β} {r} (e : r ∈ (fixed g (lift c)).support) :
    ∃ t, (r, t) ∈ (lawWith (rearBy (hashOf g) (wiresOf g) (latesOf g)) c ()).support := by
  rw [fixed_rear] at e
  obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 e
  exact ⟨u.2, hu⟩
variable (C C' key) in
/-- The invariant of the whole game. -/
def Whole (s : X.State) : Prop := Sound C C' key (wiresOf g) (latesOf g) s.2.1 s.2.2 ∧ Before C' g s.1 s.2.1.desk.book s.2.2
variable {g}
theorem whole_step {F F' W V} (h : Whole C C' key g (F, W, V)) (b : Before C' g F' W.desk.book V) (x : X.Step) {r}
    (e : r ∈ (fixed g (lift (step C C' Q key x (W, V)))).support) : Whole C C' key g (F', r.2) := by
  obtain ⟨t, e⟩ := mem_rear g e
  obtain ⟨a, c⟩ := step_keeps h.1 x e
  exact ⟨a, b.grow c.made c.nonces⟩
theorem move_late (x : X.Step) (F W V) : (∃ y, Firm.move C C' Q key (.late x) (F, W, V) = pure (y, F, W, V)) ∨
    Firm.move C C' Q key (.late x) (F, W, V) = (fun r => (r.1, F.note ∅ (.late x), r.2)) <$> lift (step C C' Q key x (W, V)) := by
  cases x with
  | call x named => cases x <;> first | exact .inr rfl | exact .inl ⟨_, rfl⟩
  | _ => exact .inr rfl
theorem move_keeps (ok : X.Ok ε) (x : X.Move) (s : X.State) (h : Whole C C' key g s) {r} (e : r ∈ (fixed g (Firm.move C C' Q key x s)).support) :
    Whole C C' key g r.2 := by
  obtain ⟨F, W, V⟩ := s
  cases x with
  | ask | keys | judge => obtain ⟨_, -, rfl⟩ := mem_map.1 e; exact h
  | shown => rw [mem_pure.1 e]; exact h
  | name y m n => rw [mem_pure.1 e]; exact ⟨h.1, h.2.note subset_rfl (.name y m n)⟩
  | spoil b => rw [mem_pure.1 e]; exact ⟨h.1, h.2.note (Set.empty_subset _) (.spoil b)⟩
  | ready j b => rw [mem_pure.1 e]; exact ⟨h.1, h.2.note (Set.empty_subset _) (.ready j b)⟩
  | pass j b K => rw [mem_pure.1 e]; exact ⟨h.1, h.2.note (Set.empty_subset _) (.pass j b K)⟩
  | dismiss j b => rw [mem_pure.1 e]; exact ⟨h.1, h.2.note (Set.empty_subset _) (.dismiss j b)⟩
  | lock j b =>
    simp only [Firm.move] at e
    split_ifs at e with a
    · obtain ⟨_, -, e⟩ := mem_seq.1 e
      obtain ⟨_, -, e⟩ := mem_seq.1 e
      rw [mem_pure.1 e]; exact ⟨h.1, h.2.moves rfl rfl rfl rfl (.inr a.2.2.2)⟩
    · rw [mem_pure.1 e]; exact h
  | hold j y =>
    simp only [Firm.move] at e
    split_ifs at e
    · obtain ⟨u, hu, rfl⟩ := mem_map.1 e; exact whole_step h h.2 _ hu
    · rw [mem_pure.1 e]; exact h
  | commit j a =>
    simp only [Firm.move] at e
    by_cases c : F.MayHold j (.attempt a) ∧ W.desk.Waits j a
    swap
    · rw [if_neg c] at e; rw [mem_pure.1 e]; exact h
    rw [if_pos c] at e
    obtain ⟨u, hu, e⟩ := mem_seq.1 e
    obtain ⟨t, hu⟩ := mem_rear g hu
    rw [law_lift] at hu
    rw [mem_pure.1 e]
    obtain ⟨b, c⟩ := commit_keeps h.1 (insert (j, a) W.desk.committed) hu
    split_ifs
    exacts [⟨b, h.2.grow c.made c.nonces⟩, ⟨b, h.2.grow c.made c.nonces⟩, h]
  | audit j a =>
    simp only [Firm.move] at e
    split_ifs at e
    · obtain ⟨_, -, rfl⟩ := mem_map.1 e; exact h
    · rw [mem_pure.1 e]; exact h
  | sums j a s =>
    simp only [Firm.move] at e
    split_ifs at e with c
    · obtain ⟨y, hy, rfl⟩ := mem_map.1 e
      exact ⟨h.1, h.2.tell (c := .sums ..) (h.2.audits ok c.1) (sums_hold hy) _⟩
    · rw [mem_pure.1 e]; exact h
  | single j a =>
    simp only [Firm.move] at e
    split_ifs at e with c
    · obtain ⟨y, hy, rfl⟩ := mem_map.1 e
      exact ⟨h.1, h.2.tell (c := .keys ..) (h.2.audits ok c) (keys_hold hy) F.summed⟩
    · rw [mem_pure.1 e]; exact h
  | late x =>
    rcases move_late (C := C) (C' := C') (Q := Q) (key := key) x F W V with ⟨y, a⟩ | a <;> rw [a] at e
    · rw [mem_pure.1 e]; exact h
    · obtain ⟨u, hu, rfl⟩ := mem_map.1 e; exact whole_step h (h.2.note (Set.empty_subset _) _) x hu
end Pairs
open Pairs

theorem pairsShut : PairsShut := fun p X C C' Q ε key α A g fine r hr => by
  have h : Whole C C' key g r.2 := fixed_keeps g _ (Whole C C' key g) (fun x s h r e => by
    rcases x with z | x
    · obtain ⟨_, -, rfl⟩ := mem_map.1 e; exact h
    · exact move_keeps fine.ok x s h e) A _ ⟨sound_first, Before.first⟩ r hr
  obtain ⟨a, F, W, V⟩ := r
  refine ⟨h.1.opened, fun j => ⟨fun c e => (h.2.told j c e).2, fun c e => ?_⟩⟩
  rw [fixed_rear, gives_holds, PMF.pure_map, eq_true (h.1.told j c e).2]; rfl

end RobustTables
