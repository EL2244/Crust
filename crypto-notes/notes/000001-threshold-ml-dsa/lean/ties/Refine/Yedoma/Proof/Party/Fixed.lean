import Refine.Yedoma.Statement.Rounds
import Refine.Yedoma.Proof.Basics
/-! # The profile, the online set, μ and the number of gates stay through a run -/
noncomputable section
namespace Refine.Yedoma.PartyProof
open Aeneas Aeneas.Std Rust yedoma Classical Sign Sign.Script
variable [X : Engine] {α β : Type}
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

abbrev Fixture := Profile × U32 × Common.Bytes × ℕ
def fixture (s : Script) : Fixture := (s.p, s.online, s.mu, s.gates)
/-- The step keeps the fixture c. -/
structure Firm (c : Fixture) (x : Grows α) : Prop where
  run : ∀ s a s', fixture s = c → x s = some (a, s') → fixture s' = c
namespace Firm
variable {c : Fixture}
theorem pure (a : α) : Firm c (Pure.pure a) := ⟨fun s b s' h e => by cases e; exact h⟩
theorem bind {x : Grows α} {f : α → Grows β} (hx : Firm c x) (hf : ∀ a, Firm c (f a)) : Firm c (x >>= f) := ⟨fun s b s' h e => by
  obtain ⟨a, t, h1, h2⟩ := run_bind.1 e
  exact (hf a).run _ _ _ (hx.run _ _ _ h h1) h2⟩
theorem get {f : Script → Grows β} (hf : ∀ s, fixture s = c → Firm c (f s)) : Firm c (MonadState.get >>= f) := ⟨fun s b s' h e =>
  (hf s h).run s b s' h e⟩
theorem map {x : Grows α} (g : α → β) (hx : Firm c x) : Firm c (g <$> x) := ⟨fun s b s' h e => by
  obtain ⟨a, t, h1, h2⟩ := run_map.1 e
  cases h2; exact hx.run _ _ _ h h1⟩
theorem need (p : Prop) : Firm c (need p : Grows Unit) := ⟨fun s a s' h e => by cases (run_need.1 e).2; exact h⟩
theorem entry (l : List α) (i : ℕ) : Firm c (entry l i : Grows α) := ⟨fun s a s' h e => by obtain ⟨_, e⟩ := run_entry.1 e; cases e; exact h⟩
theorem on (x : Build.Makes α) : Firm c (on x) := ⟨fun s a s' h e => by
  obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.1 e; cases e; exact h⟩
theorem reply (x : Option α) : Firm c (reply x) := ⟨fun s a s' h e => by
  obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.1 e; cases e; exact h⟩
theorem modify {f : Script → Script} (hf : ∀ s, fixture (f s) = fixture s) : Firm c (modify f : Grows Unit) := ⟨fun s a s' h e => by
  cases e; exact (hf s).trans h⟩
theorem set {t : Script} (ht : fixture t = c) : Firm c (MonadStateOf.set t : Grows Unit) := ⟨fun s a s' _ e => by cases e; exact ht⟩
theorem ite {p : Prop} [Decidable p] {x y : Grows α} (hx : Firm c x) (hy : Firm c y) : Firm c (if p then x else y) := by
  split <;> assumption
theorem forM {l : List α} {f : α → Grows PUnit} (h : ∀ a, Firm c (f a)) : Firm c (l.forM f) := by
  induction l with
  | nil => exact pure _
  | cons a l ih => exact (h a).bind fun _ => ih
theorem foldlM {l : List α} {f : β → α → Grows β} {b : β} (h : ∀ b a, Firm c (f b a)) : Firm c (l.foldlM f b) := by
  induction l generalizing b with
  | nil => exact pure _
  | cons a l ih => rw [List.foldlM_cons]; exact (h b a).bind fun _ => ih
theorem mapM {l : List α} {f : α → Grows β} (h : ∀ a, Firm c (f a)) : Firm c (l.mapM f) := by
  rw [mapM_as_fold]; exact foldlM fun _ a => (h a).map _
theorem attempt (a : ℕ) : Firm c (attempt a) := get fun _ _ => entry _ _
theorem places (a part : ℕ) : Firm c (places a part) := (attempt a).bind fun _ => entry _ _
theorem tagged (i : ℕ) : Firm c (tagged i) := on _
theorem setTry (a t) : Firm c (setTry a t) := modify fun _ => rfl
theorem edit (a part f) : Firm c (edit a part f) :=
  (attempt a).bind fun _ => (places a part).bind fun _ => (need _).bind fun _ => setTry _ _
theorem want (ring n what) : Firm c (want ring n what) :=
  get fun _ _ => (on _).bind fun _ => get fun _ _ => (need _).bind fun _ => bind (by refine modify ?_; exact fun _ => rfl) fun _ => pure _
theorem due : Firm c due := get fun s _ => by
  cases s.check with
  | none => exact pure _
  | some k => exact (on _).map _
theorem openTop_firm (ap x) : Firm c (Script.openTop ap x) := by
  unfold Script.openTop
  repeat' first
    | with_reducible first
      | exact pure _ | exact setTry _ _ | exact need _ | exact entry _ _ | exact on _ | exact reply _ | exact attempt _
      | exact places _ _ | exact tagged _ | exact edit _ _ _ | exact want _ _ _ | exact due | refine get fun _ _ => ?_
      | refine bind ?_ fun _ => ?_ | refine map _ ?_ | refine ite ?_ ?_ | refine forM fun _ => ?_ | refine foldlM fun _ _ => ?_ | refine mapM fun _ => ?_
    | ((with_reducible refine modify ?_); exact fun _ => rfl) | ((with_reducible refine set ?_); assumption) | split | dsimp only
theorem hash_firm (y) : Firm c (Script.hash y) := by
  unfold Script.hash
  repeat' first
    | with_reducible first
      | exact pure _ | exact setTry _ _ | exact need _ | exact entry _ _ | exact on _ | exact reply _ | exact attempt _
      | exact places _ _ | exact tagged _ | exact edit _ _ _ | exact want _ _ _ | exact due | exact openTop_firm _ _
      | refine get fun _ _ => ?_ | refine bind ?_ fun _ => ?_ | refine map _ ?_ | refine ite ?_ ?_ | refine forM fun _ => ?_ | refine foldlM fun _ _ => ?_
      | refine mapM fun _ => ?_
    | ((with_reducible refine modify ?_); exact fun _ => rfl) | ((with_reducible refine set ?_); assumption) | split | dsimp only
theorem fetch_firm (a part keep) : Firm c (Script.fetch a part keep) := by
  unfold Script.fetch
  repeat' first
    | with_reducible first
      | exact pure _ | exact setTry _ _ | exact need _ | exact entry _ _ | exact on _ | exact reply _ | exact attempt _
      | exact places _ _ | exact tagged _ | exact edit _ _ _ | exact want _ _ _ | exact due | exact openTop_firm _ _
      | exact hash_firm _ | refine get fun _ _ => ?_ | refine bind ?_ fun _ => ?_ | refine map _ ?_ | refine ite ?_ ?_ | refine forM fun _ => ?_
      | refine foldlM fun _ _ => ?_ | refine mapM fun _ => ?_
    | ((with_reducible refine modify ?_); exact fun _ => rfl) | ((with_reducible refine set ?_); assumption) | split | dsimp only
theorem shift_firm (a part) : Firm c (Script.shift a part) := by
  unfold Script.shift
  repeat' first
    | with_reducible first
      | exact pure _ | exact setTry _ _ | exact need _ | exact entry _ _ | exact on _ | exact reply _ | exact attempt _
      | exact places _ _ | exact tagged _ | exact edit _ _ _ | exact want _ _ _ | exact due | exact openTop_firm _ _
      | exact hash_firm _ | exact fetch_firm _ _ _ | refine get fun _ _ => ?_ | refine bind ?_ fun _ => ?_ | refine map _ ?_ | refine ite ?_ ?_
      | refine forM fun _ => ?_ | refine foldlM fun _ _ => ?_ | refine mapM fun _ => ?_
    | ((with_reducible refine modify ?_); exact fun _ => rfl) | ((with_reducible refine set ?_); assumption) | split | dsimp only
theorem afterwards_firm (side) : Firm c (Script.afterwards side) := by
  unfold Script.afterwards
  repeat' first
    | with_reducible first
      | exact pure _ | exact setTry _ _ | exact need _ | exact entry _ _ | exact on _ | exact reply _ | exact attempt _
      | exact places _ _ | exact tagged _ | exact edit _ _ _ | exact want _ _ _ | exact due | exact openTop_firm _ _
      | exact hash_firm _ | exact fetch_firm _ _ _ | exact shift_firm _ _ | refine get fun _ _ => ?_ | refine bind ?_ fun _ => ?_ | refine map _ ?_
      | refine ite ?_ ?_ | refine forM fun _ => ?_ | refine foldlM fun _ _ => ?_ | refine mapM fun _ => ?_
    | ((with_reducible refine modify ?_); exact fun _ => rfl) | ((with_reducible refine set ?_); assumption) | split | dsimp only
theorem mark_firm (y a part) : Firm c (Script.mark y a part) := by
  unfold Script.mark
  repeat' first
    | with_reducible first
      | exact pure _ | exact setTry _ _ | exact need _ | exact entry _ _ | exact on _ | exact reply _ | exact attempt _
      | exact places _ _ | exact tagged _ | exact edit _ _ _ | exact want _ _ _ | exact due | exact openTop_firm _ _
      | exact hash_firm _ | exact fetch_firm _ _ _ | exact shift_firm _ _ | exact afterwards_firm _ | refine get fun _ _ => ?_ | refine bind ?_ fun _ => ?_
      | refine map _ ?_ | refine ite ?_ ?_ | refine forM fun _ => ?_ | refine foldlM fun _ _ => ?_ | refine mapM fun _ => ?_
    | ((with_reducible refine modify ?_); exact fun _ => rfl) | ((with_reducible refine set ?_); assumption) | split | dsimp only
theorem filter_firm (y side) : Firm c (Script.filter y side) := by
  unfold Script.filter
  repeat' first
    | with_reducible first
      | exact pure _ | exact setTry _ _ | exact need _ | exact entry _ _ | exact on _ | exact reply _ | exact attempt _
      | exact places _ _ | exact tagged _ | exact edit _ _ _ | exact want _ _ _ | exact due | exact openTop_firm _ _
      | exact hash_firm _ | exact fetch_firm _ _ _ | exact shift_firm _ _ | exact afterwards_firm _ | exact mark_firm _ _ _ | refine get fun _ _ => ?_
      | refine bind ?_ fun _ => ?_ | refine map _ ?_ | refine ite ?_ ?_ | refine forM fun _ => ?_ | refine foldlM fun _ _ => ?_ | refine mapM fun _ => ?_
    | ((with_reducible refine modify ?_); exact fun _ => rfl) | ((with_reducible refine set ?_); assumption) | split | dsimp only
theorem checks_firm (n) : Firm c (Script.checks n) := by
  unfold Script.checks
  repeat' first
    | with_reducible first
      | exact pure _ | exact setTry _ _ | exact need _ | exact entry _ _ | exact on _ | exact reply _ | exact attempt _
      | exact places _ _ | exact tagged _ | exact edit _ _ _ | exact want _ _ _ | exact due | exact openTop_firm _ _
      | exact hash_firm _ | exact fetch_firm _ _ _ | exact shift_firm _ _ | exact afterwards_firm _ | exact mark_firm _ _ _ | exact filter_firm _ _
      | refine get fun _ _ => ?_ | refine bind ?_ fun _ => ?_ | refine map _ ?_ | refine ite ?_ ?_ | refine forM fun _ => ?_ | refine foldlM fun _ _ => ?_
      | refine mapM fun _ => ?_
    | ((with_reducible refine modify ?_); exact fun _ => rfl) | ((with_reducible refine set ?_); assumption) | split | dsimp only
theorem begin_firm : Firm c (Script.begin) := by
  unfold Script.begin
  repeat' first
    | with_reducible first
      | exact pure _ | exact setTry _ _ | exact need _ | exact entry _ _ | exact on _ | exact reply _ | exact attempt _
      | exact places _ _ | exact tagged _ | exact edit _ _ _ | exact want _ _ _ | exact due | exact openTop_firm _ _
      | exact hash_firm _ | exact fetch_firm _ _ _ | exact shift_firm _ _ | exact afterwards_firm _ | exact mark_firm _ _ _ | exact filter_firm _ _
      | exact checks_firm _ | refine get fun _ _ => ?_ | refine bind ?_ fun _ => ?_ | refine map _ ?_ | refine ite ?_ ?_ | refine forM fun _ => ?_
      | refine foldlM fun _ _ => ?_ | refine mapM fun _ => ?_
    | ((with_reducible refine modify ?_); exact fun _ => rfl) | ((with_reducible refine set ?_); assumption) | split | dsimp only
theorem opens_firm (st n) : Firm c (Script.opens st n) := by
  unfold Script.opens
  repeat' first
    | with_reducible first
      | exact pure _ | exact setTry _ _ | exact need _ | exact entry _ _ | exact on _ | exact reply _ | exact attempt _
      | exact places _ _ | exact tagged _ | exact edit _ _ _ | exact want _ _ _ | exact due | exact openTop_firm _ _
      | exact hash_firm _ | exact fetch_firm _ _ _ | exact shift_firm _ _ | exact afterwards_firm _ | exact mark_firm _ _ _ | exact filter_firm _ _
      | exact checks_firm _ | exact begin_firm | refine get fun _ _ => ?_ | refine bind ?_ fun _ => ?_ | refine map _ ?_ | refine ite ?_ ?_
      | refine forM fun _ => ?_ | refine foldlM fun _ _ => ?_ | refine mapM fun _ => ?_
    | ((with_reducible refine modify ?_); exact fun _ => rfl) | ((with_reducible refine set ?_); assumption) | split | dsimp only
theorem after_firm (n) : Firm c (Script.after n) := by
  unfold Script.after Script.sealLow
  repeat' first
    | with_reducible first
      | exact pure _ | exact setTry _ _ | exact need _ | exact entry _ _ | exact on _ | exact reply _ | exact attempt _
      | exact places _ _ | exact tagged _ | exact edit _ _ _ | exact want _ _ _ | exact due | exact openTop_firm _ _
      | exact hash_firm _ | exact fetch_firm _ _ _ | exact shift_firm _ _ | exact afterwards_firm _ | exact mark_firm _ _ _ | exact filter_firm _ _
      | exact checks_firm _ | exact begin_firm | exact opens_firm _ _ | refine get fun _ _ => ?_ | refine bind ?_ fun _ => ?_ | refine map _ ?_
      | refine ite ?_ ?_ | refine forM fun _ => ?_ | refine foldlM fun _ _ => ?_ | refine mapM fun _ => ?_
    | ((with_reducible refine modify ?_); exact fun _ => rfl) | ((with_reducible refine set ?_); assumption) | split | dsimp only
theorem counted_firm (g n) : Firm c (Script.counted g n) := by
  unfold Script.counted
  repeat' first
    | with_reducible first
      | exact pure _ | exact setTry _ _ | exact need _ | exact entry _ _ | exact on _ | exact reply _ | exact attempt _
      | exact places _ _ | exact tagged _ | exact edit _ _ _ | exact want _ _ _ | exact due | exact openTop_firm _ _
      | exact hash_firm _ | exact fetch_firm _ _ _ | exact shift_firm _ _ | exact afterwards_firm _ | exact mark_firm _ _ _ | exact filter_firm _ _
      | exact checks_firm _ | exact begin_firm | exact opens_firm _ _ | exact after_firm _ | refine get fun _ _ => ?_ | refine bind ?_ fun _ => ?_
      | refine map _ ?_ | refine ite ?_ ?_ | refine forM fun _ => ?_ | refine foldlM fun _ _ => ?_ | refine mapM fun _ => ?_
    | ((with_reducible refine modify ?_); exact fun _ => rfl) | ((with_reducible refine set ?_); assumption) | split | dsimp only
theorem enter_firm (side) : Firm c (Script.enter side) := by
  unfold Script.enter
  repeat' first
    | with_reducible first
      | exact pure _ | exact setTry _ _ | exact need _ | exact entry _ _ | exact on _ | exact reply _ | exact attempt _
      | exact places _ _ | exact tagged _ | exact edit _ _ _ | exact want _ _ _ | exact due | exact openTop_firm _ _
      | exact hash_firm _ | exact fetch_firm _ _ _ | exact shift_firm _ _ | exact afterwards_firm _ | exact mark_firm _ _ _ | exact filter_firm _ _
      | exact checks_firm _ | exact begin_firm | exact opens_firm _ _ | exact after_firm _ | exact counted_firm _ _ | refine get fun _ _ => ?_
      | refine bind ?_ fun _ => ?_ | refine map _ ?_ | refine ite ?_ ?_ | refine forM fun _ => ?_ | refine foldlM fun _ _ => ?_ | refine mapM fun _ => ?_
    | ((with_reducible refine modify ?_); exact fun _ => rfl) | ((with_reducible refine set ?_); assumption) | split | dsimp only
theorem marks_firm (y side) : Firm c (Script.marks y side) := by
  unfold Script.marks
  repeat' first
    | with_reducible first
      | exact pure _ | exact setTry _ _ | exact need _ | exact entry _ _ | exact on _ | exact reply _ | exact attempt _
      | exact places _ _ | exact tagged _ | exact edit _ _ _ | exact want _ _ _ | exact due | exact openTop_firm _ _
      | exact hash_firm _ | exact fetch_firm _ _ _ | exact shift_firm _ _ | exact afterwards_firm _ | exact mark_firm _ _ _ | exact filter_firm _ _
      | exact checks_firm _ | exact begin_firm | exact opens_firm _ _ | exact after_firm _ | exact counted_firm _ _ | exact enter_firm _
      | refine get fun _ _ => ?_ | refine bind ?_ fun _ => ?_ | refine map _ ?_ | refine ite ?_ ?_ | refine forM fun _ => ?_ | refine foldlM fun _ _ => ?_
      | refine mapM fun _ => ?_
    | ((with_reducible refine modify ?_); exact fun _ => rfl) | ((with_reducible refine set ?_); assumption) | split | dsimp only
theorem marked_firm (y side) : Firm c (Script.marked y side) := by
  unfold Script.marked
  repeat' first
    | with_reducible first
      | exact pure _ | exact setTry _ _ | exact need _ | exact entry _ _ | exact on _ | exact reply _ | exact attempt _
      | exact places _ _ | exact tagged _ | exact edit _ _ _ | exact want _ _ _ | exact due | exact openTop_firm _ _
      | exact hash_firm _ | exact fetch_firm _ _ _ | exact shift_firm _ _ | exact afterwards_firm _ | exact mark_firm _ _ _ | exact filter_firm _ _
      | exact checks_firm _ | exact begin_firm | exact opens_firm _ _ | exact after_firm _ | exact counted_firm _ _ | exact enter_firm _
      | exact marks_firm _ _ | refine get fun _ _ => ?_ | refine bind ?_ fun _ => ?_ | refine map _ ?_ | refine ite ?_ ?_ | refine forM fun _ => ?_
      | refine foldlM fun _ _ => ?_ | refine mapM fun _ => ?_
    | ((with_reducible refine modify ?_); exact fun _ => rfl) | ((with_reducible refine set ?_); assumption) | split | dsimp only
theorem tallies_firm (y t) : Firm c (Script.tallies y t) := by
  unfold Script.tallies
  repeat' first
    | with_reducible first
      | exact pure _ | exact setTry _ _ | exact need _ | exact entry _ _ | exact on _ | exact reply _ | exact attempt _
      | exact places _ _ | exact tagged _ | exact edit _ _ _ | exact want _ _ _ | exact due | exact openTop_firm _ _
      | exact hash_firm _ | exact fetch_firm _ _ _ | exact shift_firm _ _ | exact afterwards_firm _ | exact mark_firm _ _ _ | exact filter_firm _ _
      | exact checks_firm _ | exact begin_firm | exact opens_firm _ _ | exact after_firm _ | exact counted_firm _ _ | exact enter_firm _
      | exact marks_firm _ _ | exact marked_firm _ _ | refine get fun _ _ => ?_ | refine bind ?_ fun _ => ?_ | refine map _ ?_ | refine ite ?_ ?_
      | refine forM fun _ => ?_ | refine foldlM fun _ _ => ?_ | refine mapM fun _ => ?_
    | ((with_reducible refine modify ?_); exact fun _ => rfl) | ((with_reducible refine set ?_); assumption) | split | dsimp only
theorem banded_firm (y) : Firm c (Script.banded y) := by
  unfold Script.banded
  repeat' first
    | with_reducible first
      | exact pure _ | exact setTry _ _ | exact need _ | exact entry _ _ | exact on _ | exact reply _ | exact attempt _
      | exact places _ _ | exact tagged _ | exact edit _ _ _ | exact want _ _ _ | exact due | exact openTop_firm _ _
      | exact hash_firm _ | exact fetch_firm _ _ _ | exact shift_firm _ _ | exact afterwards_firm _ | exact mark_firm _ _ _ | exact filter_firm _ _
      | exact checks_firm _ | exact begin_firm | exact opens_firm _ _ | exact after_firm _ | exact counted_firm _ _ | exact enter_firm _
      | exact marks_firm _ _ | exact marked_firm _ _ | exact tallies_firm _ _ | refine get fun _ _ => ?_ | refine bind ?_ fun _ => ?_ | refine map _ ?_
      | refine ite ?_ ?_ | refine forM fun _ => ?_ | refine foldlM fun _ _ => ?_ | refine mapM fun _ => ?_
    | ((with_reducible refine modify ?_); exact fun _ => rfl) | ((with_reducible refine set ?_); assumption) | split | dsimp only
theorem step_firm (y t) : Firm c (Script.step y t) := by
  unfold Script.step
  repeat' first
    | with_reducible first
      | exact pure _ | exact setTry _ _ | exact need _ | exact entry _ _ | exact on _ | exact reply _ | exact attempt _
      | exact places _ _ | exact tagged _ | exact edit _ _ _ | exact want _ _ _ | exact due | exact openTop_firm _ _
      | exact hash_firm _ | exact fetch_firm _ _ _ | exact shift_firm _ _ | exact afterwards_firm _ | exact mark_firm _ _ _ | exact filter_firm _ _
      | exact checks_firm _ | exact begin_firm | exact opens_firm _ _ | exact after_firm _ | exact counted_firm _ _ | exact enter_firm _
      | exact marks_firm _ _ | exact marked_firm _ _ | exact tallies_firm _ _ | exact banded_firm _ | refine get fun _ _ => ?_ | refine bind ?_ fun _ => ?_
      | refine map _ ?_ | refine ite ?_ ?_ | refine forM fun _ => ?_ | refine foldlM fun _ _ => ?_ | refine mapM fun _ => ?_
    | ((with_reducible refine modify ?_); exact fun _ => rfl) | ((with_reducible refine set ?_); assumption) | split | dsimp only
theorem spends_firm : Firm c (Script.spends) := by
  unfold Script.spends
  repeat' first
    | with_reducible first
      | exact pure _ | exact setTry _ _ | exact need _ | exact entry _ _ | exact on _ | exact reply _ | exact attempt _
      | exact places _ _ | exact tagged _ | exact edit _ _ _ | exact want _ _ _ | exact due | exact openTop_firm _ _
      | exact hash_firm _ | exact fetch_firm _ _ _ | exact shift_firm _ _ | exact afterwards_firm _ | exact mark_firm _ _ _ | exact filter_firm _ _
      | exact checks_firm _ | exact begin_firm | exact opens_firm _ _ | exact after_firm _ | exact counted_firm _ _ | exact enter_firm _
      | exact marks_firm _ _ | exact marked_firm _ _ | exact tallies_firm _ _ | exact banded_firm _ | exact step_firm _ _ | refine get fun _ _ => ?_
      | refine bind ?_ fun _ => ?_ | refine map _ ?_ | refine ite ?_ ?_ | refine forM fun _ => ?_ | refine foldlM fun _ _ => ?_ | refine mapM fun _ => ?_
    | ((with_reducible refine modify ?_); exact fun _ => rfl) | ((with_reducible refine set ?_); assumption) | split | dsimp only
theorem next_firm (y t) : Firm c (Script.next y t) := by
  unfold Script.next
  repeat' first
    | with_reducible first
      | exact pure _ | exact setTry _ _ | exact need _ | exact entry _ _ | exact on _ | exact reply _ | exact attempt _
      | exact places _ _ | exact tagged _ | exact edit _ _ _ | exact want _ _ _ | exact due | exact openTop_firm _ _
      | exact hash_firm _ | exact fetch_firm _ _ _ | exact shift_firm _ _ | exact afterwards_firm _ | exact mark_firm _ _ _ | exact filter_firm _ _
      | exact checks_firm _ | exact begin_firm | exact opens_firm _ _ | exact after_firm _ | exact counted_firm _ _ | exact enter_firm _
      | exact marks_firm _ _ | exact marked_firm _ _ | exact tallies_firm _ _ | exact banded_firm _ | exact step_firm _ _ | exact spends_firm
      | refine get fun _ _ => ?_ | refine bind ?_ fun _ => ?_ | refine map _ ?_ | refine ite ?_ ?_ | refine forM fun _ => ?_ | refine foldlM fun _ _ => ?_
      | refine mapM fun _ => ?_
    | ((with_reducible refine modify ?_); exact fun _ => rfl) | ((with_reducible refine set ?_); assumption) | split | dsimp only
end Firm

theorem new_fixture {p t online approvers mu gates facts limits s P}
    (e : Script.new p t online approvers mu gates facts limits = some (.ok (s, P))) : fixture s = (p, online, mu, gates) := by
  simp only [Script.new, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
  obtain ⟨c, _, ⟨plan, s2⟩, h1, e⟩ := e
  obtain rfl : s2 = s := by cases plan <;> cases e; rfl
  exact ((Firm.get fun _ _ => .ite (.on _) (.pure _) : Firm _ guarded).bind fun _ =>
    (Firm.forM fun x => Firm.openTop_firm approvers x).bind fun _ => Firm.on _).run _ _ _ rfl h1
theorem next_fixture {y t s o s'} (e : Script.next y t s = some (o, s')) : fixture s' = fixture s := (Firm.next_firm y t).run _ _ _ rfl e

end Refine.Yedoma.PartyProof
