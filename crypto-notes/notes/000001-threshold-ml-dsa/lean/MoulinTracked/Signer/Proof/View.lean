import MoulinTracked.Signer.Proof.Ties
import Moulin.Proof.Lines.Chain.OneBase
import Moulin.Proof.Lines.Chain.SetLayer
/-! # The signer's state as a view of the state of the games below -/
noncomputable section
namespace MoulinTracked.Signer
open Common Moulin Classical Function
open IdealSigner (Oracle Caps Run Stage Attempt wide Output ValidKey Fresh Table Code coin width Instance fixed_digest fixed_verify val_via
  modq_shift okAt muAt fixed_ok fixed_mu pure_le up aside_up Side simLaw real fixed_balls lazy_mul Written write_ne digest_length calls_read
  left random_law rom_pr aside_then lazy_aside pure_true rom_map length_pk Fixed plainH seenH read_at seen_free ok_iff mu_eq fixed_left ok_free
  pkOf Rare rare_of Log Met logs check fixed_check watched mark law_flat)
variable [K : Kit] [W : Widths]
open Common.Hop (val val_draw val_ask val_ret)
open scoped ENNReal

def caps (C : Caps) : Moulin.Proof.Lines.Box.Caps := ⟨1, C.resharings, C.blocks, C.attempts⟩
def newRun (x : Moulin.Proof.Lines.Box.Run) : Run := ⟨x.rid, x.ω, x.Xi.isSome⟩
def newStage : Moulin.Proof.Lines.Box.Stage → Stage
  | .made => .made | .opened _ _ p => .opened (p.map newPick) | .gated _ _ p c v => .tested (p.map newPick) c v | .done => .spent
def newAttempt (τ : Moulin.Proof.Lines.Box.Attempt) : Attempt := ⟨τ.x, τ.gn, τ.gr, τ.a, τ.e, (modq τ.y.1, modq τ.y.2), newStage τ.stage⟩
def view (runs : List (ℕ × Moulin.Proof.Lines.Box.Run)) (shown : Bool) (key : Option (PK × Vec 6 Fq)) (t : Moulin.Proof.Lines.Box.Attempts)
    (log : List (Bytes × Bytes)) : State :=
  ⟨runs.map fun b => (b.1, newRun b.2), shown, key, t.blocks.map fun b => (b.1, fun j => newAttempt (b.2 j)), log, t.drawn⟩
variable {runs : List (ℕ × Moulin.Proof.Lines.Box.Run)} {shown : Bool} {key : Option (PK × Vec 6 Fq)} {t : Moulin.Proof.Lines.Box.Attempts} {log : List (Bytes × Bytes)}
theorem view_run (n : ℕ) : (view runs shown key t log).runs.lookup n = (runs.lookup n).map newRun := by
  induction runs with
  | nil => rfl
  | cons b l ih => simp only [view, List.map_cons, List.lookup] at ih ⊢; cases n == b.1; exacts [ih, rfl]
theorem view_setRun (n : ℕ) (x : Moulin.Proof.Lines.Box.Run) : (view runs shown key t log).setRun n (newRun x) =
    view (runs.map fun b => if b.1 = n then (n, x) else b) shown key t log := by
  simp only [view, State.setRun, List.map_map]; congr 1
  exact List.map_congr_left fun b _ => by simp only [comp]; split_ifs <;> rfl
theorem view_block (no : ℕ) : (view runs shown key t log).blocks.lookup no =
    (t.blocks.lookup no).map fun f j => newAttempt (f j) := by
  obtain ⟨l, m, d⟩ := t
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [view, List.map_cons, List.lookup] at ih ⊢
    cases no == b.1; exacts [ih, rfl]
theorem view_attempt (no : ℕ) (j) : (view runs shown key t log).attempt no j = (t.get no j).map newAttempt := by
  simp only [State.attempt, view_block, Moulin.Proof.Lines.Box.Attempts.get, Option.map_map]; rfl
theorem view_setAttempt (no : ℕ) (j) (τ : Moulin.Proof.Lines.Box.Attempt) : (view runs shown key t log).setAttempt no j (newAttempt τ) =
    view runs shown key (t.put no j τ) log := by
  simp only [view, State.setAttempt, Moulin.Proof.Lines.Box.Attempts.put, List.map_map]; congr 1
  refine List.map_congr_left fun b _ => ?_
  simp only [comp]
  split_ifs with e
  · refine Prod.ext rfl (funext fun i => ?_)
    by_cases c : i = j
    · subst c; simp only [update_self]
    · simp only [update_of_ne c]
  · rfl
theorem view_starts (C : Caps) (n : ℕ) : (view runs shown key t log).Starts C n ↔
    runs.lookup n = none ∧ runs.length ≤ C.resharings ∧ (n = 0 ∨ key.isSome) := by
  rw [State.Starts, view_run, Option.map_eq_none_iff]; simp only [view, List.length_map]
theorem view_makes (C : Caps) (no : ℕ) : (view runs shown key t log).Makes C no ↔
    key.isSome ∧ t.blocks.lookup no = none ∧ t.blocks.length < C.blocks := by
  rw [State.Makes, view_block, Option.map_eq_none_iff]; simp only [view, List.length_map]
theorem view_draws (C : Caps) (no : ℕ) : (view runs shown key t log).Draws C no ↔
    key.isSome ∧ t.drawn.lookup no = none ∧ t.drawn.length < C.blocks := Iff.rfl
theorem view_append (no : ℕ) (τ : Slot → Moulin.Proof.Lines.Box.Attempt) :
    view runs shown key { t with blocks := t.blocks ++ [(no, τ)] } log =
    { view runs shown key t log with blocks := (view runs shown key t log).blocks ++ [(no, fun j => newAttempt (τ j))] } := by
  simp only [view, List.map_append, List.map_cons, List.map_nil]

/-! ## Programs that call the hash alone -/
section
variable {Z : Type} {V : Z → Type} {g : (z : Z) → V z} {h : Bytes → Prog Z V Out} {H : Bytes → Out}
  (e : ∀ x, fixed g (h x) = .pure (H x))
include e
theorem fixed_steer (r A mu w) : fixed g (Moulin.Proof.Lines.pickOffset r h A mu w) = fixed H (Moulin.Proof.Lines.pickOffset r call A mu w) := by
  rw [← Moulin.Proof.Lines.OneKey.fixed_via' g H e, Moulin.Proof.Lines.Chain.SetAt.via_steer]
end
end MoulinTracked.Signer
