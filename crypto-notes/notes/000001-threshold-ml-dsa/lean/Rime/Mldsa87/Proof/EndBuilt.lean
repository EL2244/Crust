import Common.Hops.Proof.Basic
import Common.Hops.Proof.LawVia
import Common.Tools.Prog
import Rime.Mldsa87.Proof.BoxGiven
import Rime.Mldsa87.Proof.EndSpec
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Ideal
open Classical Finset Function Shared.Games Common
namespace Shaping
variable {ρ : Row} {T : ℕ} {Cn : Type} [Fintype Cn] [Nonempty Cn] (O : Opener ρ Cn) {α β : Type} {k n n' : ℕ}

def Heavy (k : ℕ) (p : X ρ T Cn α) (n : ℕ) : Prop := Weigh (fun _ => true) k (upper p) n
omit [Fintype Cn] [Nonempty Cn] in
theorem heavy_le {p : X ρ T Cn α} {f : α → X ρ T Cn β} {w : ℕ} (h : Heavy k p n) (h' : ∀ a, Heavy k (f a) n') (l : n + n' ≤ w) :
    Heavy k (p >>= f) w := by
  unfold Heavy upper
  rw [Hop.via_bind]
  exact weigh_mono (weigh_bind h h') l
omit [Fintype Cn] [Nonempty Cn] in
theorem heavy_map {p : X ρ T Cn α} (f : α → β) (h : Heavy k p n) : Heavy k (f <$> p) n :=
  heavy_le (n' := 0) h (fun _ => trivial) le_rfl
omit [Fintype Cn] [Nonempty Cn] in
theorem heavy_each {j : ℕ} {f : Fin j → X ρ T Cn α} (h : ∀ i, Heavy k (f i) n) : Heavy k (each j f) (j * n) := by
  induction j with
  | zero => trivial
  | succ j ih => exact heavy_le (h 0) (fun _ => heavy_le (n' := 0) (ih fun i => h i.succ) (fun _ => trivial) le_rfl) (by ring_nf; omega)
omit [Fintype Cn] [Nonempty Cn] in
theorem heavy_f (y : Bytes) : Heavy k (cell (.f y) : X ρ T Cn _) k := ⟨rfl, le_rfl, fun _ => trivial⟩
omit [Fintype Cn] [Nonempty Cn] in
theorem heavy_side (z : Cell ρ T) (h : ∀ y, z ≠ .f y) : Heavy k (cell z : X ρ T Cn _) 1 := by
  cases z with
  | f y => exact absurd rfl (h y)
  | _ => exact ⟨le_rfl, fun _ => trivial⟩
variable (m : Mode) (d : Data ρ) (tk : Fin T) (mu : Dig)
omit [Fintype Cn] [Nonempty Cn] in
theorem heavy_hidden : Heavy k (hidden m d tk mu : X ρ T Cn _) 3 := by
  unfold hidden
  dsimp only
  split_ifs
  · exact heavy_le (heavy_side _ nofun) (fun _ => heavy_le (heavy_side _ nofun)
      (fun _ => heavy_le (n' := 0) (heavy_side _ nofun) (fun _ => trivial) le_rfl) le_rfl) le_rfl
  · trivial
omit [Fintype Cn] [Nonempty Cn] in
theorem heavy_opened (h : Option (Hidden ρ Cn)) (j : Fin ρ.K) : Heavy k (opened (T := T) O d h j) k := by
  unfold opened
  cases h.filter (d.All ·.β j) with
  | none => trivial
  | some h => exact heavy_map _ (heavy_f _)
omit [Fintype Cn] [Nonempty Cn] in
theorem heavy_view : Heavy k (view O m d tk mu) (ρ.K * k + 4) :=
  heavy_le (heavy_side _ nofun) (fun _ => heavy_le (heavy_hidden m d tk mu) (fun h =>
    heavy_le (n' := 0) (heavy_each (heavy_opened O d h)) (fun _ => trivial) le_rfl) le_rfl) (by omega)
omit [Fintype Cn] [Nonempty Cn] in
theorem heavy_claim (s : Slots ρ T) (y : Bytes) : Heavy k (claim O m s y) (ρ.K * k + 7) := by
  unfold claim
  split_ifs
  · refine heavy_le (n' := ρ.K * k + 6) (heavy_side _ nofun) (fun g => ?_) (by omega)
    split_ifs
    · exact heavy_le (heavy_view O m _ _ _) (fun _ => heavy_le (heavy_side _ nofun)
        (fun _ => heavy_le (n' := 0) (heavy_side _ nofun) (fun _ => trivial) le_rfl) le_rfl) (by omega)
    · trivial
  · trivial
omit [Fintype Cn] [Nonempty Cn] in
theorem heavy_read (s : Slots ρ T) (y : Bytes) : Heavy k (read O m s y) ((ρ.K + 1) * k + 7) := by
  unfold read
  split_ifs
  · refine heavy_le (n' := k) (heavy_claim O m s y) (fun r => ?_) (by rw [Nat.add_mul]; omega)
    cases r with
    | none => exact heavy_f y
    | some o => trivial
  · exact weigh_mono (heavy_f y) (by rw [Nat.add_mul]; omega)
omit [Fintype Cn] [Nonempty Cn] in
theorem heavy_reading (s : Slots ρ T) (x : Call ρ T) : Heavy k (reading O m s x) ((ρ.K + 1) * k + 7) := by
  cases x with
  | f y => exact heavy_read O m s y
  | gm h => exact weigh_mono (heavy_side _ nofun) (by omega)
  | digits tk mu j =>
    simp only [reading]
    cases s tk with
    | none => trivial
    | some d => exact heavy_le (heavy_side _ nofun) (fun _ => heavy_le (heavy_hidden m d tk mu) (fun h =>
        heavy_le (n' := 0) (heavy_opened O d h j) (fun _ => trivial) le_rfl) le_rfl) (by rw [Nat.add_mul]; omega)
  | offset tk mu j =>
    simp only [reading]
    cases s tk with
    | none => trivial
    | some d => exact weigh_mono (heavy_map _ (heavy_side _ nofun)) (by omega)
  | _ => trivial

omit [Fintype Cn] [Nonempty Cn] in
theorem Heavy.calls {p : X ρ T Cn α} (h : Heavy 1 p n) : Law.Calls (fun _ => true) p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q f ih => exact h.elim
  | ask z f ih =>
    cases z with
    | f y => exact ⟨h.2.1, fun r => ih r (h.2.2 r)⟩
    | _ => exact ⟨h.1, fun r => ih r (h.2 r)⟩
omit [Fintype Cn] [Nonempty Cn] in
theorem Heavy.lower {p : X ρ T Cn α} {o : Empty → Bool} (h : Heavy 1 p n) : Weigh o k (Hop.lower p) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q f ih => exact h.elim
  | ask z f ih =>
    cases z with
    | f y => exact ⟨h.2.1, fun r => ih r (h.2.2 r)⟩
    | _ => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem calls_below {Q Z : Type} {R : Q → Type} {V : Z → Type} {f : Prog (Q ⊕ Z) (Two R V) α} {j : ℕ}
    (h : Weigh (fun _ => true) k f n) (l : n < (j + 1) * k) : Law.Calls (onBelow fun _ => true) f j := by
  induction f generalizing n j with
  | ret a => trivial
  | draw q f ih => exact h.elim
  | ask z f ih =>
    rcases z with x | z
    · obtain ⟨-, le, h⟩ := h
      obtain _ | j := j
      · omega
      · exact ⟨Nat.le_add_left .., fun r => ih r (h r) (by rw [Nat.add_mul (j + 1), one_mul] at l; simp; omega)⟩
    · exact ⟨Nat.zero_le _, fun r => ih r (h.2 r) (by simp; omega)⟩

theorem calls_if {Q : Type} {R : Q → Type} {c : Q → Bool} {p p' : Prog Q R α} {b : Prop} {i : Decidable b}
    (h : Law.Calls c p n) (h' : Law.Calls c p' n) : Law.Calls c (@ite _ b i p p') n := by cases i <;> assumption
omit [Fintype Cn] [Nonempty Cn] in
theorem calls_read (s : Slots ρ T) (y : Bytes) : Law.Calls (fun _ => true) (read O m s y) (ρ.K + 8) :=
  Law.calls_mono (heavy_read (k := 1) O m s y).calls (by omega)
omit [Fintype Cn] [Nonempty Cn] in
theorem calls_pick (s : Slots ρ T) (filt : ℕ) (y : Bytes) :
    Law.Calls (fun _ => true) (Stamped.pick (read O m s) filt y) (2 * (ρ.K + 8)) :=
  calls_le (Law.calls_map.2 (calls_read O m s y)) (fun _ => calls_add (m := 0) (calls_read O m s _) fun _ => trivial) (by omega)
omit [Fintype Cn] [Nonempty Cn] in
theorem calls_answer (x : Call ρ T) (s : State ρ T) (hx : ¬ x.isOra) : Law.Calls (fun _ => true) (answer O m x s) (work ρ) := by
  cases x with
  | deal rest => exact calls_pure _
  | plant tk a => exact calls_pure _
  | peek tk mu i =>
    simp only [answer]
    split
    · refine calls_if (calls_le (m := ρ.K + 4 + (ρ.K * (2 * (ρ.K + 8)) + 1)) (calls_one _) (fun g => calls_if
        (calls_le (m := ρ.K * (2 * (ρ.K + 8)) + 1) (Law.calls_mono (heavy_view (k := 1) O m _ tk mu).calls (by omega : _ ≤ ρ.K + 4))
          (fun v => calls_le (n := 0) (calls_sample _) (fun fail => calls_if (calls_pure _) (calls_add
            (calls_each fun j => calls_pick O m _ _ _) fun p => calls_add (m := 0) (calls_one _) fun β => calls_if (calls_pure _)
              (calls_le (n := 0) (m := 0) (calls_sample _) (fun _ => calls_pure _) le_rfl))) (by omega)) le_rfl) (calls_pure _))
        (by unfold work; nlinarith)) (calls_pure _)
    · exact calls_pure _
  | _ => exact absurd rfl hx
omit [Fintype Cn] [Nonempty Cn] in
theorem calls_ending (w : Win) (o : Dig × Bytes) (s : State ρ T) : Law.Calls (fun _ => true) (ending O m w o s) (work ρ) := by
  unfold ending
  cases s.dealt with
  | none => trivial
  | some t =>
    refine calls_le (n := 2 * (ρ.K + 8)) (m := ρ.K + 7) ?_ (fun r => ?_) (by unfold work; nlinarith)
    · unfold accepted
      cases Strong.sigDecode o.2 with
      | none => trivial
      | some y => exact calls_le (calls_read O m _ _) (fun _ => calls_add (m := 0) (calls_read O m _ _) fun _ => trivial) (by omega)
    · cases r with
      | none => trivial
      | some x =>
        cases w with
        | given => trivial
        | unset => exact Law.calls_map.2 (Law.calls_mono (heavy_claim (k := 1) O m _ x).calls (by omega))
omit [Fintype Cn] [Nonempty Cn] in
theorem calls_lower {p : X ρ T Cn α} (h : Law.Calls (fun _ => true) p n) : Law.Calls (fun _ => true) (lower p) n :=
  Law.calls_mono (calls_via (k := 1) h fun _ => calls_one _) (by omega)
omit [Fintype Cn] [Nonempty Cn] in
theorem calls_upper {p : X ρ T Cn α} (h : Law.Calls (fun _ => true) p n) : Law.Calls (fun _ => true) (upper p) n :=
  Law.calls_mono (calls_via (k := 1) h fun z => by cases z <;> exact calls_one _) (by omega)
end Shaping
open Rime.Mldsa87.Ideal.Shaping in
theorem shape (_G : Given) : Shape := by
  intro ρ T Cn _ _ O
  refine ⟨⟨fun s x h => ?_, fun t x k _ => Heavy.lower (weigh_mono (heavy_reading (k := 1) O .planted t x) (by omega))⟩,
    ⟨fun i _ _ => trivial, fun x s h _ => spends_of (calls_lower (calls_answer O _ x s h)) (leaves_true _),
      fun a s _ => calls_lower (calls_ending O _ _ a s)⟩,
    ⟨fun s x h => ?_, fun t x k _ => heavy_reading O .planted t x⟩,
    ⟨fun i _ _ => trivial, fun x s h _ => spends_of (calls_upper (calls_answer O _ x s h)) (leaves_true _), fun a s _ => calls_upper ?_⟩,
    fun s x => calls_below (heavy_reading (k := 8) O .planted s x) (by omega), fun z => by cases z <;> exact ⟨_, inferInstance, rfl⟩⟩
  · cases x <;> first | exact Hop.via_map .. | cases h
  · cases x <;> first | exact Hop.via_map .. | cases h
  · split
    · exact Law.calls_map.2 (Law.calls_mono (calls_one _) (by unfold work; nlinarith))
    · trivial
end Rime.Mldsa87.Ideal
