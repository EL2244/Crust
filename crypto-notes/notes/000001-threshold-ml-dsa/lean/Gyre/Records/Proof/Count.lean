import Gyre.Records.Proof.CountCode
import Gyre.Records.Proof.Defs
/-! # The simulator's calls of the ideal game -/
noncomputable section
namespace Gyre.Records
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Suite Note Ext header Coins gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask Bounded luck rowsOf dealt program slice)
open Gyre.Keyed (Key closed Digest Long spread start inlay closed_calls calls_bind0 calls_bindL calls_each0 calls_elim calls_aside)
variable {p : Setup} {π : Primitives} {α β : Type} {o : Reshare.Move p → Bool}

/-- From each state the simulator's code makes at most `n` moves that `o` marks. -/
structure Moves (o : Reshare.Move p → Bool) (c : Sim p π α) (n : ℕ) : Prop where
  out : ∀ s, (c s).Calls (Sum.elim o fun _ => false) n
namespace Moves
theorem mono {c : Sim p π α} {a b : ℕ} (h : Moves o c a) (l : a ≤ b) : Moves o c b := ⟨fun s => (h.out s).mono l⟩
theorem pure (a : α) (n) : Moves o (Pure.pure a : Sim p π α) n := ⟨fun _ => trivial⟩
theorem bind {c : Sim p π α} {f : α → Sim p π β} {a b : ℕ} (h : Moves o c a) (hf : ∀ x, Moves o (f x) b) :
    Moves o (c >>= f) (a + b) := ⟨fun s => (h.out s).bind fun r => (hf r.1).out r.2⟩
theorem bind0 {c : Sim p π α} {f : α → Sim p π β} {n : ℕ} (h : Moves o c 0) (hf : ∀ x, Moves o (f x) n) :
    Moves o (c >>= f) n := (h.bind hf).mono (by omega)
theorem bindL {c : Sim p π α} {f : α → Sim p π β} {n : ℕ} (h : Moves o c n) (hf : ∀ x, Moves o (f x) 0) :
    Moves o (c >>= f) n := h.bind hf
theorem map {c : Sim p π α} {f : α → β} {n : ℕ} (h : Moves o c n) : Moves o (f <$> c) n := by
  rw [← bind_pure_comp]; exact h.bindL fun _ => pure ..
theorem each {m n : ℕ} {f : Fin m → Sim p π α} (h : ∀ i, Moves o (f i) 0) : Moves o (Common.each m f) n := by
  induction m generalizing n with
  | zero => exact pure ..
  | succ m ih => exact bind0 (h 0) fun _ => bind0 (ih fun _ => h _) fun _ => pure ..
theorem lift {c : Outer p π α} {n} (h : c.Calls (Sum.elim o fun _ => false) n) : Moves o (StateT.lift c : Sim p π α) n :=
  ⟨fun _ => calls_bindL h fun _ => trivial⟩
theorem get (n) : Moves o (MonadState.get : Sim p π _) n := ⟨fun _ => trivial⟩
theorem modify (f n) : Moves o (_root_.modify f : Sim p π _) n := ⟨fun _ => trivial⟩
theorem elim {c : Sim p π β} {f : α → Sim p π β} {n} (x : Option α) (h : Moves o c n) (hf : ∀ a, Moves o (f a) n) :
    Moves o (x.elim c f) n := by cases x; exact h; exact hf _
theorem ideal (mv) : Moves o (ideal (π := π) mv) (o mv).toNat := lift (.call _)
theorem hidden (x : In p π) (n) : Moves o (hidden x) n := lift (.call_zero rfl _)
theorem table (x : In p π) (n) : Moves o (table x) n := bind0 (lift (.call_zero rfl _)) fun _ => by
  dsimp only; split <;> exact ⟨fun _ => trivial⟩
theorem entry (sid : Batch p π) (i w n) : Moves o (entry sid i w) n := by
  unfold Records.entry
  repeat' first
    | with_reducible first
      | exact pure .. | exact get _ | exact modify .. | exact table .. | apply map | apply bind0 | apply each | intro _
    | split
end Moves
/-- Code that may fail and makes no marked move. -/
structure Idle (o : Reshare.Move p → Bool) (c : OptionT (Sim p π) α) : Prop where
  run : Moves o c.run 0
namespace Idle
theorem pure (a : α) : Idle o (Pure.pure a : OptionT (Sim p π) α) := ⟨Moves.pure ..⟩
theorem fail : Idle o (failure : OptionT (Sim p π) α) := ⟨Moves.pure ..⟩
theorem bind {c : OptionT (Sim p π) α} {f : α → OptionT (Sim p π) β} (h : Idle o c) (hf : ∀ x, Idle o (f x)) :
    Idle o (c >>= f) := ⟨by
  rw [OptionT.run_bind]; exact Moves.bind0 h.run fun x => by cases x; exact Moves.pure ..; exact (hf _).run⟩
theorem map {c : OptionT (Sim p π) α} {f : α → β} (h : Idle o c) : Idle o (f <$> c) := by
  rw [← bind_pure_comp]; exact h.bind fun _ => pure _
theorem each {m : ℕ} {f : Fin m → OptionT (Sim p π) α} (h : ∀ i, Idle o (f i)) : Idle o (Common.each m f) := by
  induction m with
  | zero => exact pure _
  | succ m ih => exact bind (h 0) fun _ => bind (ih fun _ => h _) fun _ => pure _
theorem lift {c : Sim p π α} (h : Moves o c 0) : Idle o (OptionT.lift c) := ⟨Moves.bind0 h fun _ => Moves.pure ..⟩
theorem elim {c : OptionT (Sim p π) β} {f : α → OptionT (Sim p π) β} (x : Option α) (h : Idle o c) (hf : ∀ a, Idle o (f a)) :
    Idle o (x.elim c f) := by cases x; exact h; exact hf _
theorem view (sid : Batch p π) (V) : Idle o (view sid V) := by
  unfold Records.view
  repeat' first
    | with_reducible first
      | exact pure _ | exact fail | exact Moves.get _ | exact Moves.entry .. | apply map | apply bind | apply each | apply lift
      | apply elim | intro _
    | split
theorem name (a : Label p π) : Idle o (name a) := by
  induction a with
  | born => exact map (view ..)
  | moved old R r M V ih => unfold Records.name; split; exacts [fail, bind ih fun _ => map (view ..)]
theorem task (a : Job p π) : Idle o (task a) := by cases a; exacts [map (pure _), map (map (name _)), map (map (name _))]
theorem batch (a : Batch p π) : Idle o (batch a) := map (task _)
theorem halfOf (sid : Batch p π) (V i l) : Idle o (halfOf sid V i l) := by
  unfold Records.halfOf
  repeat' first
    | with_reducible first
      | exact pure _ | exact fail | exact Moves.get _ | exact Moves.entry .. | exact Moves.table .. | exact Moves.hidden ..
      | apply map | apply bind | apply lift | intro _
    | split
end Idle
variable (z : Seeds p.N π) (width : Batch p π → Script p π → ℕ)
theorem keyed0 (h x k) (sid : Batch p π) (i l f n) : Moves o (keyed h x k sid i l f) n := by
  unfold keyed
  repeat' first
    | with_reducible first
      | exact .pure .. | exact .get _ | exact .table .. | exact .hidden .. | apply Moves.map | apply Moves.bind0 | intro _
    | split
/-- A read makes one move `hash` at most, and only for a challenge. -/
theorem read_moves (pad : ∀ x, o (.pad x) = false) {k : ℕ} (hash : ∀ x, (o (.hash x)).toNat ≤ k) (h) (x : In p π) :
    Moves o (read z width h x) (k * (isG (.inr x)).toNat) := by
  have g (y) : Moves o (idealG (π := π) y) (k * true.toNat) := .map ((Moves.ideal _).mono (by simpa using hash y))
  have pd (y n) : Moves o (ideal (π := π) (.pad y)) n := (Moves.ideal _).mono (by simp [pad])
  cases x <;> simp only [read, pairPad, block, isG] <;> repeat' first
    | with_reducible first
      | exact .pure .. | exact Idle.pure _ | exact Idle.fail | exact .get _ | exact .table .. | exact .hidden .. | exact keyed0 ..
      | exact .entry .. | exact g _ | exact pd .. | exact Idle.batch _ | exact Idle.view .. | exact Idle.halfOf ..
      | apply Idle.run | apply Idle.bind | apply Moves.map | apply Moves.bind0 | apply Moves.each | intro _
    | split
theorem service_calls {Q : Type} {R : Q → Type} {o : Q → Bool} (a b : Prop) (x bk n) :
    (service (Q := Q) (R := R) p.C a b z x bk).Calls o n := by
  cases x <;> simp only [service, serveWith] <;> repeat' first
    | with_reducible first
      | exact Prog.Calls.pure _ _ | exact closed_calls _ _ | apply Prog.Calls.map | apply calls_elim | intro _
    | split
theorem run_moves (pad : ∀ x, o (.pad x) = false) {k : ℕ} (hash : ∀ x, (o (.hash x)).toNat ≤ k) {c : Code p π α} {n : ℕ}
    (h : c.Calls isG n) : Moves o (run z width c) (k * n) := ⟨fun s => Prog.Calls.serve (fun x s => by
      cases x with
      | inl x => exact .map (service_calls ..)
      | inr x => exact (read_moves z _ pad hash True x).out s) h s⟩
variable (enc : Text p π → Bytes) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (keys : ℕ → Party p → Key)
/-- With `k` for a move `hash` and `j` for a move of a process, a move costs `k N + j` at most. -/
theorem mimic_moves (pad : ∀ x, o (.pad x) = false) {k j : ℕ} (hash : ∀ x, (o (.hash x)).toNat ≤ k)
    (other : ∀ x, ¬ x matches .hash _ → (o x).toNat ≤ j) (mv) : Moves o (mimic z enc Γ H E keys mv) (k * p.N + j) := by
  have r0 {α : Type} {c : Code p π α} (h : c.Calls isG 0) : Moves o (run z (widthOf Γ H E) c) 0 := run_moves z _ pad hash h
  have sh (mv) : Moves o (shadowed z enc Γ H E mv) (k * p.N) :=
    .bind0 (.get _) fun _ => .bindL (run_moves z _ pad hash (driveN ..)) fun _ => .bind0 (.modify ..) fun _ => .pure ..
  have id (x) (h : ¬ x matches .hash _) : Moves o (ideal (π := π) x) j := (Moves.ideal x).mono (other x h)
  have af (mv x) (h : ¬ x matches .hash _) : Moves o (after z enc Γ H E mv x) (k * p.N + j) := (sh mv).bind fun _ => by
    dsimp only; split
    · exact .bindL (id x h) fun _ => .pure ..
    · exact .pure ..
  have g (i : Party p) (y) : Moves o (idealG (π := π) y) (k * p.N) :=
    .map ((Moves.ideal _).mono ((hash y).trans (Nat.le_mul_of_pos_right _ i.pos)))
  cases mv <;> simp only [mimic]
  case deal =>
    refine .bind0 (.get _) fun _ => ?_; split; swap; · exact .pure ..
    rename_i x _
    refine .bind0 (.lift (.sample _ _)) fun _ => .bind0 (.get _) fun _ => .bind0 (r0 (admit0 ..)) fun _ => ?_
    split; swap; · exact .pure ..
    refine .bind0 (Idle.batch _).run fun _ => ?_; split; swap; · exact .pure ..
    refine Moves.mono (a := j + k * p.N) ?_ (by omega)
    exact .bind (id _ (by simp)) fun _ => .bindL (g x.party _) fun _ => .bind0 (.lift (.sample _ _)) fun _ =>
      .bind0 (.each fun _ => .hidden ..) fun _ => .bind0 (r0 (publish_calls enc _ _ _ _ _ _ _ _ _ _ _ _ fun _ => .pure ..)) fun _ =>
      .bind0 (.modify ..) fun _ => .pure ..
  case test =>
    refine .bind0 (.get _) fun _ => ?_; split; swap; · exact .pure ..
    split; swap; · exact .pure ..
    refine .bind0 (Idle.view ..).run fun _ => .bind (sh _) fun _ => .bind0 (.get _) fun _ => ?_
    repeat' first | exact .pure .. | exact .map (id _ (by simp)) | split
  case release =>
    refine Moves.mono (a := j) (.bind0 (.get _) fun _ => ?_) (by omega)
    repeat' first
      | exact .pure ..
      | exact .bindL (id _ (by simp)) fun _ => .bind0 (r0 (tagsOn0 ..)) fun _ => .bind0 (.modify ..) fun _ => .pure ..
      | exact .bindL (id _ (by simp)) fun _ => .bind0 (.pure ..) fun _ => .bind0 (.modify ..) fun _ => .pure ..
      | exact .bindL (id _ (by simp)) fun _ => .bind0 (r0 (hand0 ..)) fun _ => .bind0 (.modify ..) fun _ => .pure ..
      | refine .bind0 (r0 (reach0 ..)) fun _ => ?_
      | split
  case receive =>
    refine .bind0 (Idle.run (.bind (.batch _) fun _ => .bind (.view ..) fun _ => .pure _)) fun _ => .bind0 (.get _) fun _ =>
      .bind0 (r0 (arrive0 ..)) fun _ => ?_
    split; swap; · exact .pure ..
    refine Moves.mono (a := j) (.bindL (id _ (by simp)) fun _ => ?_) (by omega)
    split; exacts [.pure .., .bind0 (.modify ..) fun _ => .pure ..]
  case disclose =>
    refine .bind (sh _) fun _ => ?_
    split; swap; · exact .pure ..
    refine .bindL (id _ (by simp)) fun _ => .bind0 (.get _) fun _ => ?_
    split; exacts [.bind0 (.modify ..) fun _ => .pure .., .pure ..]
  case start =>
    refine .bind0 (Idle.task _).run fun _ => ?_; split
    · exact af _ _ (by simp)
    · exact .pure ..
  case parts =>
    refine .bind0 (.get _) fun _ => ?_
    repeat' first | exact .pure .. | exact .map ((id _ (by simp)).mono (by omega)) | split
  all_goals first | exact af _ _ (by simp) | exact .map ((sh _).mono (by omega))

theorem counts : Counts Γ := fun p π enc H E 𝒜 _ _ Q a ⟨_, _, _, _, _, c, _⟩ => by
  have all (o : Reshare.Move p → Bool) (pad : ∀ x, o (.pad x) = false) (k j : ℕ) (hash : ∀ x, (o (.hash x)).toNat ≤ k)
      (other : ∀ x, ¬ x matches .hash _ → (o x).toNat ≤ j) : (simulator enc Γ H E 𝒜).Calls o (k * Q + (k * p.N + j) * a) := by
    refine calls_bind0 (closed_calls ..) fun z => calls_bind0 (.sample _ _) fun keys => calls_aside _ (calls_bindL ?_ fun _ => ?_)
    · refine Prog.Calls.serve_two (o := Sum.isLeft) (fun x s => ?_) (c _).1 ((c _).2.of_le fun x => by cases x <;> simp) _
      cases x with
      | inl x => exact ((read_moves z _ pad hash False x).out s).mono (by cases isG (.inr x) <;> simp)
      | inr mv => exact (mimic_moves z enc Γ H E _ pad hash other mv).out s
    · exact calls_bind0 ((Idle.name _).run.out _) fun _ => .pure ..
  exact ⟨(all _ (fun _ => rfl) 1 0 (fun _ => le_rfl) fun x h => by cases x <;> first | exact le_rfl | exact absurd rfl h).mono (by simp),
    (all _ (fun _ => rfl) 0 1 (fun _ => le_rfl) fun x _ => Bool.toNat_le _).mono (by simp)⟩
end Gyre.Records
