import RobustTables.Proof.Sound.KeepsState

/-! # Progress: each move keeps the facts on states -/
noncomputable section
namespace RobustTables.Sound
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open MoulinCores (Chal)
namespace Keep
variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {Q : ℕ} {key : Key} {g : X.Fixed} {F : X.Front} {W W' : X.Held} {V V' : Vault p}

/-- A showing changes the book as Reclaim does. -/
theorem show_effect {j n i k} {D : Desk X.R} {r} (h : r ∈ (fixed g.wire (Wire.move C C' Q key (.show j n i k) (D, V))).support) :
    ∃ B, r.2.1 = { D with book := B } ∧ Base key D.book V B V ∧ Shrinks D.book B := by
  have same : ∃ B, D = { D with book := B } ∧ Base key D.book V B V ∧ Shrinks D.book B := ⟨_, rfl, .of_ext rfl rfl (.refl _), .refl _⟩
  simp only [Wire.move] at h
  generalize D.kitAt j n i = o at h
  rcases o with _ | κ
  · rw [Option.elim_none, mem_fixed_pure] at h; subst h; exact same
  · rw [Option.elim_some, mem_fixed_bind] at h
    obtain ⟨s, -, h⟩ := h
    split at h
    · obtain ⟨⟨⟨a, B⟩, U⟩, h', rfl⟩ := mem_fixed_map.1 h
      have := step_effect (mem_booked.1 h')
      exact ⟨B, rfl, this.1.same, this.2⟩
    · rw [mem_fixed_pure] at h; subst h; exact same
theorem show_keeps (i : Sane C key (F, W, V)) {j n k l r} (h : r ∈ (fixed g.wire (Wire.move C C' Q key (.show j n k l) (W.desk, V))).support)
    (e : W'.desk = r.2.1) (e' : W'.seen = W.seen) : Sane C key (F, W', V) ∧ Later (F, W, V) (F, W', V) := by
  obtain ⟨B, e₁, b, s⟩ := show_effect h
  rw [e₁] at e
  exact small i (by rw [e]; exact b) (by rw [e]; exact s) (by rw [e]) e'
theorem onShowing_keeps {β : Type} (i : Sane C key (F, W, V)) {j n k l} {f : Open p → X.Held → X.Rear (β × X.Held)}
    (hf : ∀ o U, ∀ y ∈ (fixed g.rear (f o U)).support, y.2.toCore = U.toCore) {r} (h : r ∈ (fixed g.rear (onShowing C C' Q key j n k l W V f)).support) :
    Sane C key (F, r.2) ∧ Later (F, W, V) (F, r.2) := by
  have same := And.intro i (later_refl (F, W, V))
  unfold onShowing at h
  generalize W.seen j n = o at h
  rcases o with _ | o
  · rw [Option.elim_none, mem_fixed_pure] at h; subst h; exact same
  · rw [Option.elim_some] at h
    split at h
    · obtain ⟨s, -, h⟩ := mem_fixed_bind.1 h
      split at h
      · obtain ⟨⟨a, D, U⟩, h₁, h⟩ := mem_fixed_bind.1 h
        obtain ⟨y, h₂, rfl⟩ := mem_fixed_map.1 h
        have e := hf _ _ y h₂
        rw [fixed_rear_lift] at h₁
        exact show_keeps i h₁ (by rw [e]) (by rw [e])
      · rw [mem_fixed_pure] at h; subst h; exact same
    · rw [mem_fixed_pure] at h; subst h; exact same

/-- A move after the message. -/
theorem step_keeps (i : Sane C key (F, W, V)) {x : X.Step} {r} (h : r ∈ (fixed g.rear (step C C' Q key x (W, V))).support)
    (hx : ∀ j y named, x = .call (.hold j y) named → named = F.at' ∧ F.names none ≠ none ∧ F.names (some y) ≠ none) :
    Sane C key (F, r.2) ∧ Later (F, W, V) (F, r.2) := by
  have same := And.intro i (later_refl (F, W, V))
  cases x with
  | hash z => obtain ⟨_, -, rfl⟩ := mem_fixed_map.1 h; exact same
  | ask z => obtain ⟨_, -, rfl⟩ := mem_fixed_map.1 h; exact same
  | masks d => obtain ⟨_, -, rfl⟩ := mem_fixed_map.1 h; exact same
  | probe v k j l => obtain ⟨_, -, rfl⟩ := mem_fixed_map.1 h; exact same
  | judge j c => obtain ⟨_, -, rfl⟩ := mem_fixed_map.1 h; exact same
  | pads l e =>
    simp only [step] at h
    split at h
    · obtain ⟨_, -, rfl⟩ := mem_fixed_map.1 h; exact same
    · rw [mem_fixed_pure] at h; subst h; exact same
  | call x named =>
    by_cases c : W.desk.Admits x ∧ X.Allows x
    · obtain ⟨a, B, U, h₁, h₂⟩ := (mem_step_call c).1 h
      dsimp only at h₂
      split at h₂
      · obtain ⟨_, -, rfl⟩ := h₂
        exact call_keeps i h₁ (fun j y e => hx j y named (e ▸ rfl)) rfl
      · subst h₂
        exact call_keeps i h₁ (fun j y e => hx j y named (e ▸ rfl)) rfl
    · simp only [step, if_neg c, mem_fixed_pure] at h; subst h; exact same
  | «show» j n k l =>
    obtain ⟨y, h₁, rfl⟩ := mem_fixed_map.1 h
    rw [fixed_rear_lift] at h₁
    exact show_keeps i h₁ rfl rfl
  | dispute j n k dl ch =>
    simp only [step] at h
    generalize W.seen j n = o at h
    rcases o with _ | o
    · rw [Option.elim_none, mem_fixed_pure] at h; subst h; exact same
    · rw [Option.elim_some] at h
      split at h
      · obtain ⟨s, -, h⟩ := mem_fixed_bind.1 h
        split at h
        · simp only [mem_fixed_bind, mem_fixed_pure] at h
          obtain ⟨_, -, _, -, _, -, rfl⟩ := h
          exact small i (.of_ext rfl rfl (.refl _)) (shrinks_leave ..) rfl rfl
        · rw [mem_fixed_pure] at h; subst h; exact same
      · rw [mem_fixed_pure] at h; subst h; exact same
  | sign j n l =>
    simp only [step, mem_fixed_pure] at h
    subst h
    generalize W.answered j n = o
    rcases o with _ | o
    · exact same
    · rw [Option.elim_some]
      split
      exacts [still i rfl, same]
  | pair j l d ψ ψ' =>
    simp only [step] at h
    split at h
    · obtain ⟨_, -, rfl⟩ := mem_fixed_map.1 h; exact still i rfl
    · rw [mem_fixed_pure] at h; subst h; exact same
  | lanes j n k l s =>
    simp only [step] at h
    refine onShowing_keeps i (fun o U y hy => ?_) h
    obtain ⟨_, -, e⟩ := mem_fixed_bind.1 hy
    rw [mem_fixed_pure.1 e]
  | places j n k l => simp only [step] at h; exact onShowing_keeps i (fun o U y hy => by rw [mem_fixed_pure.1 hy]) h
  | dismiss j n => simp only [step, mem_fixed_pure] at h; subst h; exact still i rfl

theorem late_eq {x : X.Step} (hx : ∀ j y n, x ≠ .call (.hold j y) n) :
    Firm.move C C' Q key (.late x) (F, W, V) = (fun r => (r.1, F.note ∅ (.late x), r.2)) <$> lift (step C C' Q key x (W, V)) := by
  cases x with
  | call y n => cases y <;> first | rfl | exact (hx _ _ _ rfl).elim
  | _ => rfl
theorem move_keeps {ε : ℝ} (ok : X.Ok ε) (i : Sane C key (F, W, V)) {x : X.Move} {r} (h : r ∈ (fixed g (Firm.move C C' Q key x (F, W, V))).support) :
    Sane C key r.2 ∧ Later (F, W, V) r.2 := by
  have same := And.intro i (later_refl (F, W, V))
  have told {F' : X.Front} (a : F'.names = F.names) (b : F'.points = F.points) (c : F'.stage = F.stage) : Sane C key (F', W, V) ∧ Later (F, W, V) (F', W, V) :=
    front_stage i a b fun _ _ h => .inl (c ▸ h)
  cases x with
  | ask z => obtain ⟨_, -, rfl⟩ := mem_fixed_map.1 h; exact same
  | keys a => obtain ⟨_, -, rfl⟩ := mem_fixed_map.1 h; exact same
  | judge j c => obtain ⟨_, -, rfl⟩ := mem_fixed_map.1 h; exact same
  | shown y => rw [mem_fixed_pure.1 h]; exact same
  | name y m n => rw [mem_fixed_pure.1 h]; exact note_keeps i subset_rfl _
  | spoil b => rw [mem_fixed_pure.1 h]; exact note_keeps i (Set.empty_subset _) _
  | ready j b => rw [mem_fixed_pure.1 h]; exact note_keeps i (Set.empty_subset _) _
  | pass j b K => rw [mem_fixed_pure.1 h]; exact note_keeps i (Set.empty_subset _) _
  | dismiss j b => rw [mem_fixed_pure.1 h]; exact note_keeps i (Set.empty_subset _) _
  | lock j b =>
    simp only [Firm.move] at h
    split at h
    · rename_i c
      simp only [mem_fixed_bind, mem_fixed_pure] at h
      obtain ⟨_, -, _, -, rfl⟩ := h
      refine front_stage i rfl rfl fun l b' h => ?_
      rcases stage_move (F := F) (j := j) (b := b) (x := .locked) (P := (· ∈ [Firm.Stage.locked, .ready, .passed])) h with h | ⟨rfl, rfl, -⟩
      exacts [.inl h, .inr c.2.2]
    · rw [mem_fixed_pure.1 h]; exact same
  | hold j y =>
    simp only [Firm.move] at h
    split at h
    · rename_i c
      obtain ⟨u, h', rfl⟩ := mem_fixed_map.1 h
      rw [fixed_whole_lift] at h'
      refine step_keeps i h' fun j' y' n e => ?_
      cases e
      have : F.stage j (X.batch y) ∈ [Firm.Stage.locked, .ready, .passed] := by
        cases y <;> simp only [Front.MayHold] at c
        · simp [c.1]
        all_goals rcases c with c | c <;> simp [c]
      have s := i.stage j _ this
      exact ⟨rfl, s.1, s.2 y (((ok.items _).2 y).2 rfl)⟩
    · rw [mem_fixed_pure.1 h]; exact same
  | commit j a =>
    simp only [Firm.move] at h
    split at h
    · obtain ⟨⟨⟨c, B⟩, U⟩, h₁, h⟩ := mem_fixed_bind.1 h
      rw [fixed_whole_lift, fixed_rear_lift] at h₁
      have e := step_effect (mem_booked.1 h₁)
      rw [mem_fixed_pure.1 h]
      split
      exacts [small i e.1.same e.2 rfl rfl, same]
    · rw [mem_fixed_pure.1 h]; exact same
  | audit j a =>
    simp only [Firm.move] at h
    split at h
    · obtain ⟨_, -, rfl⟩ := mem_fixed_map.1 h; exact same
    · rw [mem_fixed_pure.1 h]; exact same
  | sums j a s =>
    simp only [Firm.move] at h
    split at h
    · obtain ⟨_, -, rfl⟩ := mem_fixed_map.1 h; exact told rfl rfl rfl
    · rw [mem_fixed_pure.1 h]; exact same
  | single j a =>
    simp only [Firm.move] at h
    split at h
    · obtain ⟨_, -, rfl⟩ := mem_fixed_map.1 h; exact told rfl rfl rfl
    · rw [mem_fixed_pure.1 h]; exact same
  | late x =>
    by_cases hx : ∃ j y n, x = .call (.hold j y) n
    · obtain ⟨j, y, n, rfl⟩ := hx
      rw [mem_fixed_pure.1 h]; exact same
    · have hx' : ∀ j y n, x ≠ .call (.hold j y) n := fun j y n e => hx ⟨j, y, n, e⟩
      rw [late_eq hx'] at h
      obtain ⟨⟨a, U, V'⟩, h', rfl⟩ := mem_fixed_map.1 h
      rw [fixed_whole_lift] at h'
      have e := step_keeps i h' fun j y n e => (hx' j y n e).elim
      have e' := note_keeps e.1 (Set.empty_subset _) (.late x)
      exact ⟨e'.1, later_trans e.2 e'.2⟩
end Keep

theorem keeps : Keeps := fun p X C C' Q ε key g fine => by
  refine ⟨⟨nofun, fun _ h => (h rfl).elim, nofun, fun _ _ h => by simp at h, fun _ _ h => (h rfl).elim, nofun, nofun, nofun⟩, fun x s r t h i => ?_⟩
  obtain ⟨F, W, V⟩ := s
  cases x with
  | inl z => obtain ⟨_, -, e⟩ := mem_fixed_map.1 h; cases e; exact ⟨i, Keep.later_refl _⟩
  | inr x => exact Keep.move_keeps fine.ok i h

end RobustTables.Sound
