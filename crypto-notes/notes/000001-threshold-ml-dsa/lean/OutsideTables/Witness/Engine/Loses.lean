import OutsideTables.Proof.Engine.Whole
import OutsideTables.Proof.Engine.Over.SimLate
import OutsideTables.Proof.Engine.Over.SimHand
import OutsideTables.Witness.Wins

/-! # The games on the engine can be lost

A forger whose output sets all hints wins only by two requests under one name. If all its requests name the same set, sizes and salts of all holders, it never wins. -/
noncomputable section
namespace OutsideTables.Run.Witness
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Frame Over
open MoulinTables (Shares)
open OutsideTables.Witness (heavy)
variable {p : Profile} {F : Frame p} {C : Finset p.Helper} {C' : Sets p.Helper p.h} {Q Z β α : Type} {A : Q → Type} {B : Z → Type}

/-- The move starts or joins on a request with another set, other sizes or other salts of holders than `x`. -/
def Other (x : OutsideTables.Order p) : Bytes ⊕ F.Turn C C' Z → Bool
  | .inr (.start _ (.inl o)) | .inr (.join _ o) => decide (o.toOrder ≠ x)
  | _ => false
/-- No clash, and only `x` is filed. -/
def Single (x : OutsideTables.Order p) (s : F.Home) : Prop := ¬ s.clash ∧ ∀ b y, s.desk.book.orders b = some y → y = x
variable {x : OutsideTables.Order p} {s : F.Home} {Cs : Finset p.Holder} {cap : ℕ} {key : Key}
theorem single_file (h : Single x s) (rid) {o : F.Order} (e : o.toOrder = x) : Single x (s.file rid o) := by
  unfold Home.file; dsimp only; split
  · refine ⟨h.1, fun b y hy => ?_⟩
    by_cases c : b = F.number rid
    · subst c; exact (Option.some.inj ((update_self (F.number rid) (some o.toOrder) s.desk.book.orders).symm.trans hy)).symm.trans e
    · exact h.2 b y ((update_of_ne c ..).symm.trans hy)
  · rename_i y hy
    exact ⟨fun c => c.elim h.1 fun c => c ((h.2 _ y hy).trans e.symm), h.2⟩
variable [Draws]
theorem single_wired (h : Single x s) (y : Move F.R) (hy : Frame.Late y ∨ (∃ k, y = .key k) ∨ ∃ j b, y = .call (.join j b)) :
    Leaves (fun r => Single x r.2) (wired C C' Cs cap key y s : F.Code Q A _) := by
  rw [wired_eq]
  suffices k : Leaves (fun r => r.2.1.book.orders = s.desk.book.orders) (move C C'.1 Cs cap key y (s.desk, { shifts := s.shifts })) from
    Kernel.leaves_map (Kernel.leaves_mono (Kernel.leaves_via k _) fun r e => ⟨h.1, fun b z hz => h.2 b z (e ▸ hz)⟩)
  have sg (z : Move F.R) (hz : Signing z) : Leaves (fun r => r.2.1.book.orders = s.desk.book.orders) (move C C'.1 Cs cap key z (s.desk, { shifts := s.shifts })) :=
    Kernel.leaves_mono (move_still z hz) fun _ e => e.2.2
  rcases hy with hy | ⟨k, rfl⟩ | ⟨j, b, rfl⟩
  · by_cases he : ∃ a S, y = .enrol a S
    · obtain ⟨a, S, rfl⟩ := he
      rw [move]
      exact leaves_ite (Kernel.leaves_bind (Kernel.leaves_true _) fun _ _ => Kernel.leaves_map (Kernel.leaves_all _ fun _ => rfl)) rfl
    · exact sg y (signing_of hy he)
  · rw [move]
    refine Kernel.leaves_bind (P := fun r => r.2.1.book.orders = s.desk.book.orders) ?_ fun r e => ?_
    · rw [booked]
      refine Kernel.leaves_map (Kernel.leaves_serve (P := fun r : _ × Book p => r.2.orders = s.desk.book.orders) ?_ _ _)
      unfold Book.step; dsimp only; split
      · rfl
      · exact leaves_ite rfl (Kernel.leaves_map (Kernel.leaves_all _ fun _ => rfl))
    · show _ = _
      dsimp only; split_ifs <;> exact e
  · exact sg _ fun _ => trivial
variable (E : Ports F C C' Q A Z β B) (υ : F.Dg → F.Rounds)
theorem single_turn (h : Single x s) (y : F.Turn C C' Z) (hy : Other x (.inr y) = false) : Leaves (fun r => Single x r.2) (turnBy Cs cap E key υ y s) := by
  cases y with
  | key named ring =>
    refine Kernel.leaves_bind (single_wired h _ (.inr (.inl ⟨_, rfl⟩))) fun r e => ?_
    dsimp only; split
    exacts [Kernel.leaves_bind (Kernel.leaves_true _) fun _ _ => e, e]
  | fix k => exact leaves_ite h (Kernel.leaves_map (Kernel.leaves_all _ fun _ => h))
  | read rid => exact h
  | draw a => exact leaves_ite h (Kernel.leaves_map (Kernel.leaves_all _ fun _ => by dsimp only; split_ifs <;> exact h))
  | start a y =>
    refine leaves_ite (Kernel.leaves_map (Kernel.leaves_all _ fun b => ?_)) h
    dsimp only; split
    exacts [single_file (by exact h) _ (by simpa [Other] using hy), h]
  | hand a n ν =>
    simp only [turnBy]
    cases s.runs a n with
    | none => exact h
    | some r =>
      obtain ⟨c, t, e⟩ := Hand.counted_form (cap := cap) (F.number r.1) (List.range r.2.attempts) s.desk.book
      have o : ((List.range r.2.attempts).foldl (fun B i => counted cap B (nameOf (F.number r.1) i)) s.desk.book).orders = s.desk.book.orders :=
        congrArg (·.orders) (e s.desk.book.made)
      have k : ∀ b y, ((List.range r.2.attempts).foldl (fun B i => counted cap B (nameOf (F.number r.1) i)) s.desk.book).orders b = some y → y = x := o ▸ h.2
      refine leaves_ite h (Kernel.leaves_bind (Kernel.leaves_true _) fun out _ => ?_)
      cases out with
      | none => exact h
      | some out => exact leaves_ite (Kernel.leaves_bind (Kernel.leaves_true _) fun _ _ => Kernel.leaves_map (Kernel.leaves_all _ fun _ => ⟨h.1, k⟩)) ⟨h.1, k⟩
  | join j o =>
    exact leaves_ite h (Kernel.leaves_bind (Kernel.leaves_true _) fun rid _ => Kernel.leaves_map (single_wired (single_file h _ (by simpa [Other] using hy)) _ (.inr (.inr ⟨_, _, rfl⟩))))
  | late y =>
    show Leaves _ (if Frame.Late y then _ else _)
    split_ifs with l
    exacts [single_wired h y (.inl l), h]
  | engine z => exact Kernel.leaves_map (Kernel.leaves_all _ fun _ => h)
theorem single_serve {P : F.Player C C' Z β B α} (hP : P.Calls (Other x) 0) (h : Single x s) :
    Leaves (fun r => Single x r.2) (P.serve (Swap.hosting Cs cap E key υ) s) := by
  induction P generalizing s with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (hP b) h
  | ask z k ih =>
    have hz : Other x z = false := by have := hP.1; revert this; cases Other x z <;> simp
    have hk (r) : (k r).Calls (Other x) 0 := by have := hP.2 r; rwa [Nat.zero_sub] at this
    refine Kernel.leaves_bind (P := fun r => Single x r.2) ?_ fun r e => ih r.1 (hk _) e
    cases z with
    | inl z => exact Kernel.leaves_map (Kernel.leaves_all _ fun _ => h)
    | inr y => exact single_turn E υ h y hz
theorem heavy_loses (W : Env Q A) (P : Draws.W → F.Player C C' Z β B α) (hP : ∀ w, (P w).Calls (Other x) 0) (msg : Bytes) :
    W.Pr (playBy Cs cap E fun w => (fun _ => (msg, heavy)) <$> P w) = 0 := by
  have l : Leaves (¬ ·) (playBy Cs cap E fun w => (fun _ => (msg, heavy)) <$> P w) := by
    rw [Swap.play_eq]
    refine Kernel.leaves_map (Kernel.leaves_serve (Kernel.leaves_map (Kernel.leaves_serve ?_ _ _)) _ _)
    refine Kernel.leaves_bind (Kernel.leaves_true _) fun key _ => Kernel.leaves_bind (Kernel.leaves_true _) fun w _ => Kernel.leaves_bind (Kernel.leaves_true _) fun υ _ => ?_
    rw [serve_map, bind_map_left]
    refine Kernel.leaves_bind (single_serve E υ (hP w) ⟨id, nofun⟩) fun r e => Kernel.leaves_bind (P := (¬ ·)) ?_ fun b hb => fun y => y.elim e.1 fun y => hb y.1
    exact Kernel.leaves_bind (Kernel.leaves_true _) fun _ _ y => absurd y.2 (by simp [heavy, weight])
  refine (congrArg ENNReal.toReal ?_).trans ENNReal.toReal_zero
  refine (PMF.apply_eq_zero_iff _ _).2 fun m => ?_
  obtain ⟨u, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain ⟨r, hr, e⟩ := (PMF.mem_support_map_iff ..).1 m
  exact lawWith_leaves l _ r hr (of_eq_true e)

omit [Draws] in
/-- **The games can be lost,** for each frame, rules, corrupt sets, cap and sampler. -/
theorem allLost (Cs : Finset p.Holder) (cap : ℕ) (X : F.Rules C C') (ν : Shares → PMF Pair) (x : OutsideTables.Order p) (msg : Bytes) :
    (∀ P : F.MailPlayer C C' α, P.Calls (Other x) 0 → onMessages Cs cap X ((fun _ => (msg, heavy)) <$> P) = 0) ∧
    (∀ P : F.RunPlayer C C' α, P.Calls (Other x) 0 → onRuns Cs cap X ((fun _ => (msg, heavy)) <$> P) = 0) ∧
    ∀ P : MoulinTables.KeyShown → F.MailPlayer C C' α, (∀ w, (P w).Calls (Other x) 0) →
      onMessagesShown ν Cs cap X (fun w => (fun _ => (msg, heavy)) <$> P w) = 0 := by
  refine ⟨fun P hP => (MoulinCores.Run.Swap.pr_same _ (play_exact Cs cap _ _)).symm.trans (@heavy_loses _ _ _ _ _ _ _ _ _ _ x _ _ exactDraws _ _ (fun _ => P) (fun _ => hP) _),
    fun P hP => (MoulinCores.Run.Swap.pr_same _ (play_exact Cs cap _ _)).symm.trans (@heavy_loses _ _ _ _ _ _ _ _ _ _ x _ _ exactDraws _ _ (fun _ => P) (fun _ => hP) _),
    fun P hP => ?_⟩
  rw [onMessagesShown, ← play_with]; exact @heavy_loses _ _ _ _ _ _ _ _ _ _ x _ _ (drawsBy ν) _ _ P hP _

end OutsideTables.Run.Witness
