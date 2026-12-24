import MoulinMajority.Counted.Proof.Coordinator.HubBase
open Cost MoulinMajority.Counted.Programs
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
set_option exponentiation.threshold 400
set_option linter.unusedVariables false
namespace MoulinMajority.Counted.Cheaters.Coordinator
open Classical Finset Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val MoulinMajority.Counted.Programs
open Cost.Data (code)
variable {G : Setup} {E : Library} {v w : Val} {c c' : Code} {a m m' n j β π : ℕ} {b : Turn G} {l : List (Party G)}

theorem evK (h : Ev E v b (turn β j) c m) : Ev E v b.K (upto 32) (.ite (.comp (placeCode 7) (.comp (placeCode 2) c)) (.num 4)
    (.comp (placeCode 1) (.comp (placeCode 0) c))) (2 * m + 40) :=
  have A : Ev E v b.c.K (upto 32) _ (m + 2 + 4) := inferInstance
  have B : Ev E v b.p _ _ (m + 6) := inferInstance
  have C : Ev E v 4 (upto 32) (.num 4) 4 := ⟨_, 4, rfl, ⟨rfl, by decide⟩, le_rfl⟩
  ((ev_failed B).branch (e := b.K) (p := b.p.failed = true) (m' := 4) (m'' := m + 2 + 4) (fun _ => test_bool)
    (fun e => by rw [Turn.K, if_pos e]; exact C) fun e => by rw [Turn.K, if_neg e]; exact A).le (by omega)
theorem seats_code (h : seatsOn a n l w) : w = code l := (code_of_many h.1).1
theorem turn.record (h : turn β j b w) : Programs.record b.c.a.key (code b.c.a.key) := h.1.1.1.1.1 ▸ h.1.1.1
theorem turn.task [Fair G] (h : turn β j b w) : Programs.task b.task (code b.task) := task_of_ok h.ok h.record
theorem turn.later [Fair G] (h : turn β j b w) : Programs.task b.task.afterCommit (code b.task.afterCommit) :=
  task_of_ok h.afterOk (by rw [h.after]; exact h.record)
theorem batch_made : Made 256 fun g => ∀ (G : Setup) [Fair G] E β j (b : Turn G) w, turn β j b w → Ev E w b.task task g 128 :=
  ⟨_, fun G _ E β j b w h => by
    have H := ev_id (E := E) h
    refine (((evTag 1).two (Ev.two (ev b.S) (Ev.two (ev b.c.a.key) (Ev.two (evK H) (Ev.two (ev b.size.slots) (ev b.size.signerCount)))))).as ?_).le (by decide)
    rintro _ ⟨_, _, rfl, rfl, _, _, rfl, p, _, _, rfl, q, _, _, rfl, q₁, _, _, rfl, q₂, q₃⟩
    rw [seats_code p, q.1.1, q₁.1, q₂.1, q₃.1, ← h.sorted]; exact h.task, Sized.out.trans (by decide +kernel)⟩
theorem later_made : Made 256 fun g => ∀ (G : Setup) [Fair G] E β j (b : Turn G) w, turn β j b w → Ev E w b.task.afterCommit task g 128 :=
  ⟨_, fun G _ E β j b w h => by
    have H := ev_id (E := E) h
    refine (((evTag 1).two (Ev.two (ev (b.i :: b.W)) (Ev.two (ev b.c.a.key) (Ev.two (evK H) (Ev.two evEnd evEnd))))).as ?_).le (by decide)
    rintro _ ⟨_, _, rfl, rfl, _, _, rfl, p, _, _, rfl, q, _, _, rfl, q₁, _, _, rfl, rfl, rfl⟩
    have := h.later
    rw [h.after] at this ⊢
    rw [seats_code p, q.1.1, q₁.1]; dsimp only; conv_rhs => rw [← h.signers]
    exact this, Sized.out.trans (by decide +kernel)⟩
theorem passed_made : Made 1024 fun g => ∀ (G : Setup) [Fair G] E β j (b : Turn G) l wb wl, turn β j b wb → follows β b l wl → 0 < l.n → l.n ≤ 30 →
    Ev E (pair wb wl) (b.passed l) (fun l' w => trails β b l' w ∧ 0 < l'.n ∧ l'.n ≤ 30) g 1024 :=
  ⟨_, fun G _ E β j b l wb wl h h' e e' => by
    have B : Ev E (pair wb wl) b (turn β j) .fst 1 := ⟨_, _, rfl, h, le_rfl⟩
    have L : Ev E (pair wb wl) l (follows β b) .snd 1 := ev_snd h'
    have T := B.comp (later_made.spec G E β j b)
    have A : Ev E (pair wb wl) { l with task := b.task.afterCommit } (Wire.linkRep β <| Wire.linkParts ·) _ _ := evSet 1 L T fun _ _ p q => by
      have := p.1.1.1.1; revert this; unfold Wire.linkParts; apply setTail; exact setHead q
    have N : Ev E (pair wb wl) 17 cnt (.num 17) 6 := ⟨_, _, rfl, Wire.cnt_of (by decide), le_rfl⟩
    have C : Ev E (pair wb wl) { l with task := b.task.afterCommit, n := 17 } (Wire.linkRep β <| Wire.linkParts ·) _ _ := evSet 14 A N fun _ _ p q => by
      revert p; unfold Wire.linkParts; iterate 14 apply setTail
      exact setHead q
    refine ((ev b.size.slots (E := E) (v := pair wb wl)).branch (p := b.task.slots ≠ 0) (fun _ q => by rw [q.1]; exact num.injEq .. ▸ not_not.symm)
      (fun g => C.as fun _ q => ?_) fun g => L.as fun _ q => ?_).le (by decide)
    · rw [Turn.passed, if_neg g]
      exact ⟨⟨⟨⟨⟨q, .inl (h'.2.1 ▸ h.signer), fun g => absurd g (by simp), fun _ => (after_facts _ _ b.size).2.2.2⟩, ⟨_, _, _, h.after⟩,
        h'.1.1.2.2⟩, rfl⟩, h'.2.1, h.signer⟩, by simp, by simp⟩
    · have g : b.task.slots = 0 := not_not.1 g
      have : b.task.afterCommit = b.task := by
        unfold Turn.task at g ⊢; generalize b.size = s at g ⊢; obtain ⟨_, _, _⟩ := s; obtain rfl : _ = 0 := g; rfl
      rw [Turn.passed, if_pos g]; exact ⟨by unfold trails; rw [this]; exact q, e, e'⟩, Sized.out.trans (by decide +kernel)⟩
end MoulinMajority.Counted.Cheaters.Coordinator
