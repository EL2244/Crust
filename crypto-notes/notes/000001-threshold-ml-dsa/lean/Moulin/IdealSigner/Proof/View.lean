import Moulin.IdealSigner.Proof.Ties
import Moulin.Proof.Chain.OneBase
import Moulin.Proof.Chain.SetLayer
/-! # The signer's state as a view of the state of the games below -/
noncomputable section
namespace Moulin.IdealSigner
open Common Classical Function
open Common.Hop (val val_draw val_ask val_ret)
open scoped ENNReal

def caps (C : Caps) : Proof.Box.Caps := ⟨1, C.resharings, C.blocks, C.attempts⟩
def newRun (x : Proof.Box.Run) : Run := ⟨x.rid, x.ω, x.Xi.isSome⟩
def newStage : Proof.Box.Stage → Stage
  | .made => .made | .opened _ _ p => .opened (p.map newPick) | .gated _ _ p c v => .tested (p.map newPick) c v | .done => .spent
def newAttempt (τ : Proof.Box.Attempt) : Attempt := ⟨τ.x, τ.gn, τ.gr, τ.a, τ.e, (modq τ.y.1, modq τ.y.2), newStage τ.stage⟩
def view (runs : List (ℕ × Proof.Box.Run)) (shown : Bool) (key : Option (PK × Vec 6 Fq)) (t : Proof.Box.Attempts)
    (log : List (Bytes × Bytes)) : State :=
  ⟨runs.map fun b => (b.1, newRun b.2), shown, key, t.blocks.map fun b => (dec b.1, fun j => newAttempt (b.2 j)), log⟩
variable {runs : List (ℕ × Proof.Box.Run)} {shown : Bool} {key : Option (PK × Vec 6 Fq)} {t : Proof.Box.Attempts} {log : List (Bytes × Bytes)}
theorem view_run (n : ℕ) : (view runs shown key t log).runs.lookup n = (runs.lookup n).map newRun := by
  induction runs with
  | nil => rfl
  | cons b l ih => simp only [view, List.map_cons, List.lookup] at ih ⊢; cases n == b.1; exacts [ih, rfl]
theorem view_setRun (n : ℕ) (x : Proof.Box.Run) : (view runs shown key t log).setRun n (newRun x) =
    view (runs.map fun b => if b.1 = n then (n, x) else b) shown key t log := by
  simp only [view, State.setRun, List.map_map]; congr 1
  exact List.map_congr_left fun b _ => by simp only [comp]; split_ifs <;> rfl
theorem view_block (no : BlockId) : (view runs shown key t log).blocks.lookup no =
    (t.blocks.lookup (enc no)).map fun f j => newAttempt (f j) := by
  obtain ⟨l, m⟩ := t
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [view, List.map_cons, List.lookup] at ih ⊢
    have : (no == dec b.1) = (enc no == b.1) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, eq_comm, dec_eq, eq_comm]
    rw [this]; cases enc no == b.1; exacts [ih, rfl]
theorem view_attempt (no : BlockId) (j) : (view runs shown key t log).attempt no j = (t.get (enc no) j).map newAttempt := by
  simp only [State.attempt, view_block, Proof.Box.Attempts.get, Option.map_map]; rfl
theorem view_setAttempt (no : BlockId) (j) (τ : Proof.Box.Attempt) : (view runs shown key t log).setAttempt no j (newAttempt τ) =
    view runs shown key (t.put (enc no) j τ) log := by
  simp only [view, State.setAttempt, Proof.Box.Attempts.put, List.map_map]; congr 1
  refine List.map_congr_left fun b _ => ?_
  simp only [comp, dec_eq]
  split_ifs with e
  · refine Prod.ext (dec_enc no).symm (funext fun i => ?_)
    by_cases c : i = j
    · subst c; simp only [update_self]
    · simp only [update_of_ne c]
  · rfl
theorem view_starts (C : Caps) (n : ℕ) : (view runs shown key t log).Starts C n ↔
    runs.lookup n = none ∧ runs.length ≤ C.resharings ∧ (n = 0 ∨ key.isSome) := by
  rw [State.Starts, view_run, Option.map_eq_none_iff]; simp only [view, List.length_map]
theorem view_makes (C : Caps) (no : BlockId) : (view runs shown key t log).Makes C no ↔
    key.isSome ∧ t.blocks.lookup (enc no) = none ∧ t.blocks.length < C.blocks := by
  rw [State.Makes, view_block, Option.map_eq_none_iff]; simp only [view, List.length_map]
theorem view_append (no : BlockId) (τ : Fin 4 → Proof.Box.Attempt) :
    view runs shown key { t with blocks := t.blocks ++ [(enc no, τ)] } log =
    { view runs shown key t log with blocks := (view runs shown key t log).blocks ++ [(no, fun j => newAttempt (τ j))] } := by
  simp only [view, List.map_append, List.map_cons, List.map_nil, dec_enc]

/-! ## Programs that call the hash alone -/
section
variable {Z : Type} {V : Z → Type} {g : (z : Z) → V z} {h : Bytes → Prog Z V Out} {H : Bytes → Out}
  (e : ∀ x, fixed g (h x) = .pure (H x))
include e
theorem fixed_digest (k m) : fixed g (digest h k m) = fixed H (digest call k m) := by
  rw [← Proof.OneKey.fixed_via' g H e, Shared.Games.Listed.via_digest]
theorem fixed_verify (k m σ) : fixed g (verify h k m σ) = fixed H (verify call k m σ) := by
  rw [← Proof.OneKey.fixed_via' g H e, Shared.Games.Listed.via_verify]
theorem fixed_steer (r A mu w) : fixed g (Proof.pickOffset r h A mu w) = fixed H (Proof.pickOffset r call A mu w) := by
  rw [← Proof.OneKey.fixed_via' g H e, Proof.Chain.SetAt.via_steer]
end
/-- The value of a program whose calls are answered by short programs. -/
theorem val_via {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q') → σ → PMF (R' x × σ)) (fin : β → σ → ℝ≥0∞)
    (r : (x : Q) → Prog Q' R' (R x)) (f : α → β) (p : Prog Q R α) (s : σ) :
    val h fin (f <$> p.via r) s = val (fun x s => lawWith h (r x) s) (fun a => fin (f a)) p s := by
  have bind {γ δ : Type} (fin : δ → σ → ℝ≥0∞) (q : Prog Q' R' γ) (k : γ → Prog Q' R' δ) (s : σ) :
      val h fin (q.bind k) s = avg (lawWith h q s) fun y => val h fin (k y.1) y.2 := by
    induction q generalizing s with
    | ret a => exact (avg_pure (a, s) fun y => val h fin (k y.1) y.2).symm
    | draw d c ih => exact (val_draw ..).trans ((congrArg _ (funext fun b => ih b s)).trans (avg_bind ..).symm)
    | ask x c ih => exact (val_ask ..).trans ((congrArg _ (funext fun y : R' x × σ => ih y.1 y.2)).trans (avg_bind ..).symm)
  induction p generalizing s with
  | ret a => exact (val_ret ..).trans (val_ret _ (fun a => fin (f a)) a s).symm
  | draw d c ih => exact (val_draw ..).trans ((congrArg _ (funext fun b => ih b s)).trans (val_draw ..).symm)
  | ask x c ih =>
    rw [val_ask]
    exact (congrArg (val h fin · s) (_root_.map_bind f (r x) fun y => (c y).via r)).trans
      ((bind ..).trans (congrArg _ (funext fun y => ih y.1 y.2)))
end Moulin.IdealSigner
