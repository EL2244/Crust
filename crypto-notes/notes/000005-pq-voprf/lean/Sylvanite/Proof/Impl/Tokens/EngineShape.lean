import Sylvanite.Gen.Tokens.Machine
/-! Sessions are open only between the first Blind and the end of an operation, and no key is loaded then. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open Aeneas Aeneas.Std sylvanite_tokens machine
namespace Sylvanite.Impl.Tok.Shape

/-- Whatever `x` returns satisfies `P`. -/
def Post {α} (x : Result α) (P : α → Prop) : Prop := ∀ r, x = .ok r → P r

theorem Post.ok {α} {a : α} {P} (h : P a) : Post (.ok a) P := fun _ e => Result.ok_injective e ▸ h
theorem Post.fail {α} {e} {P : α → Prop} : Post (.fail e) P := fun _ e => (fail_not_ok e).elim
theorem Post.bind {α β} {x : Result α} {f : α → Result β} {P} (h : ∀ a, x = .ok a → Post (f a) P) :
    Post (x >>= f) P := fun r e => by
  revert h e
  refine x.cases (motive := fun x => (∀ a, x = .ok a → Post (f a) P) → x >>= f = .ok r → P r) ?_ ?_ ?_
  · intro a h e; exact h a rfl r (by simpa using e)
  · intro _ _ _ e; simp at e
  · intro _ e; simp at e
theorem Post.mono {α} {x : Result α} {P Q : α → Prop} (h : Post x P) (i : ∀ a, P a → Q a) : Post x Q :=
  fun r e => i r (h r e)

def ends : Action → Bool | .Header _ | .Count _ | .Fail _ => true | _ => false

/-- The most sessions that an object at this position holds. -/
def room : At → ℕ
  | .Blind _ _ _ r => r.length
  | .Post .. | .Finalize .. | .AddRead .. | .AddSwap .. | .RefundRead .. | .RefundSwap .. => Usize.max + 1
  | _ => 0

def Fits (pos : At) : Action → Prop
  | .Blind .. => ∃ p e t r, pos = .Blind p e t r ∧ r.length < Usize.max
  | .Validate .. | .Load .. => room pos = 0
  | _ => True

def Good (n : ℕ) (x : At × Action) : Prop := (ends x.2 ∨ n ≤ room x.1) ∧ Fits x.1 x.2

abbrev top := Usize.max + 1

theorem fail_good (n e) : Post (machine.fail e) (Good n) := .ok ⟨.inl rfl, trivial⟩
theorem finish_good (n e) : Post (finish e) (Good n) := by
  unfold finish; split
  all_goals first | exact fail_good _ _ | exact .ok ⟨.inl rfl, trivial⟩ | exact .bind fun _ _ => .ok ⟨.inl rfl, trivial⟩
theorem refund_good {n} (h : n ≤ top) (t e) : Post (refund t e) (Good n) :=
  by unfold refund; exact .ok ⟨.inr h, trivial⟩
theorem with_mem {n} {x : Result (At × Action)} (h : Post x (Good n)) (m : Memory) :
    Post (x >>= fun p => .ok (p, m)) fun r => Good n r.1 := .bind fun a e => .ok (h a e)

theorem max_pos : 0 < Usize.max := by scalar_tac

theorem have_key_good (x0 x1) : Post (have_key x0 x1) (Good 0) := by
  unfold have_key
  repeat' first
    | exact fail_good _ _ | exact with_mem (fail_good _ _) _ | exact finish_good _ _ | exact with_mem (finish_good _ _) _ | exact refund_good le_rfl _ _ | exact refund_good (Nat.zero_le _) _ _
    | (refine Post.ok ?_; simp [Good, Fits, room, ends, max_pos]; done) | exact .fail
    | refine .bind fun _ _ => ?_ | split | dsimp only | simp only [uncurry]

theorem need_key_good (x0 x1 x2) : Post (need_key x0 x1 x2) fun r => Good 0 r.1 := by
  unfold need_key
  repeat' first
    | exact fail_good _ _ | exact with_mem (fail_good _ _) _ | exact finish_good _ _ | exact with_mem (finish_good _ _) _ | exact refund_good le_rfl _ _ | exact refund_good (Nat.zero_le _) _ _ | exact have_key_good _ _ | exact with_mem (have_key_good _ _) _
    | (refine Post.ok ?_; simp [Good, Fits, room, ends, max_pos]; done) | exact .fail
    | refine .bind fun _ _ => ?_ | split | dsimp only | simp only [uncurry]

theorem show_good (x0 x1 x2 x3 x4) : Post (machine.show x0 x1 x2 x3 x4) fun r => Good 0 r.1 := by
  unfold machine.show
  repeat' first
    | exact fail_good _ _ | exact with_mem (fail_good _ _) _ | exact finish_good _ _ | exact need_key_good _ _ _
    | (refine Post.ok ?_; simp [Good, Fits, room, ends, max_pos]; done) | exact .fail
    | refine .bind fun _ _ => ?_ | split | dsimp only | simp only [uncurry]

theorem start_good (x0 x1 x2 x3 x4 x5) : Post (machine.start x0 x1 x2 x3 x4 x5) fun r => Good 0 r.1 := by
  unfold machine.start
  repeat' first
    | exact fail_good _ _ | exact with_mem (fail_good _ _) _ | exact finish_good _ _ | exact need_key_good _ _ _ | exact show_good _ _ _ _ _
    | (refine Post.ok ?_; simp [Good, Fits, room, ends, max_pos]; done) | exact .fail
    | refine .bind fun _ _ => ?_ | split | dsimp only | simp only [uncurry]

theorem due_read_good (x0 x1 x2) : Post (machine.due_read x0 x1 x2) (Good 0) := by
  unfold machine.due_read
  repeat' first
    | exact fail_good _ _ | exact with_mem (fail_good _ _) _ | exact finish_good _ _ | exact need_key_good _ _ _
    | (refine Post.ok ?_; simp [Good, Fits, room, ends, max_pos]; done) | exact .fail
    | refine .bind fun _ _ => ?_ | split | dsimp only | simp only [uncurry]

theorem listed_good (x0 x1 x2 x3 x4) : Post (machine.listed x0 x1 x2 x3 x4) (Good 0) := by
  unfold machine.listed
  repeat' first
    | exact fail_good _ _ | exact with_mem (fail_good _ _) _ | exact finish_good _ _ | exact need_key_good _ _ _
    | (refine Post.ok ?_; simp [Good, Fits, room, ends, max_pos]; done) | exact .fail
    | refine .bind fun _ _ => ?_ | split | dsimp only | simp only [uncurry]

theorem due_swap_good (x0 x1 x2 x3) : Post (machine.due_swap x0 x1 x2 x3) fun r => Good 0 r.1 := by
  unfold machine.due_swap
  repeat' first
    | exact fail_good _ _ | exact with_mem (fail_good _ _) _ | exact finish_good _ _ | exact need_key_good _ _ _
    | (refine Post.ok ?_; simp [Good, Fits, room, ends, max_pos]; done) | exact .fail
    | refine .bind fun _ _ => ?_ | split | dsimp only | simp only [uncurry]

theorem take_read_good (x0 x1 x2) : Post (machine.take_read x0 x1 x2) (Good 0) := by
  unfold machine.take_read
  repeat' first
    | exact fail_good _ _ | exact with_mem (fail_good _ _) _ | exact finish_good _ _ | exact need_key_good _ _ _
    | (refine Post.ok ?_; simp [Good, Fits, room, ends, max_pos]; done) | exact .fail
    | refine .bind fun _ _ => ?_ | split | dsimp only | simp only [uncurry]

theorem take_swap_good (x0 x1) : Post (machine.take_swap x0 x1) (Good 0) := by
  unfold machine.take_swap
  repeat' first
    | exact fail_good _ _ | exact with_mem (fail_good _ _) _ | exact finish_good _ _ | exact need_key_good _ _ _
    | (refine Post.ok ?_; simp [Good, Fits, room, ends, max_pos]; done) | exact .fail
    | refine .bind fun _ _ => ?_ | split | dsimp only | simp only [uncurry]

theorem forget_read_good (x0) : Post (machine.forget_read x0) (Good 0) := by
  unfold machine.forget_read
  repeat' first
    | exact fail_good _ _ | exact with_mem (fail_good _ _) _ | exact finish_good _ _ | exact need_key_good _ _ _
    | (refine Post.ok ?_; simp [Good, Fits, room, ends, max_pos]; done) | exact .fail
    | refine .bind fun _ _ => ?_ | split | dsimp only | simp only [uncurry]

theorem forget_swap_good (x0) : Post (machine.forget_swap x0) (Good 0) := by
  unfold machine.forget_swap
  repeat' first
    | exact fail_good _ _ | exact with_mem (fail_good _ _) _ | exact finish_good _ _ | exact need_key_good _ _ _
    | (refine Post.ok ?_; simp [Good, Fits, room, ends, max_pos]; done) | exact .fail
    | refine .bind fun _ _ => ?_ | split | dsimp only | simp only [uncurry]

theorem key_get_good (x0 x1 x2 x3) : Post (key_get x0 x1 x2 x3) (Good 0) := by
  unfold key_get
  repeat' first
    | exact fail_good _ _ | exact with_mem (fail_good _ _) _ | exact finish_good _ _ | exact with_mem (finish_good _ _) _ | exact refund_good le_rfl _ _ | exact refund_good (Nat.zero_le _) _ _
    | (refine Post.ok ?_; simp [Good, Fits, room, ends, max_pos]; done) | exact .fail
    | refine .bind fun _ _ => ?_ | split | dsimp only | simp only [uncurry]

theorem key_read_good (x0 x1 x2 x3) : Post (key_read x0 x1 x2 x3) (Good 0) := by
  unfold key_read
  repeat' first
    | exact fail_good _ _ | exact with_mem (fail_good _ _) _ | exact finish_good _ _ | exact with_mem (finish_good _ _) _ | exact refund_good le_rfl _ _ | exact refund_good (Nat.zero_le _) _ _ | exact key_get_good _ _ _ _ | exact with_mem (key_get_good _ _ _ _) _
    | (refine Post.ok ?_; simp [Good, Fits, room, ends, max_pos]; done) | exact .fail
    | refine .bind fun _ _ => ?_ | split | dsimp only | simp only [uncurry]

theorem key_check_good (x0 x1 x2 x3 x4) : Post (key_check x0 x1 x2 x3 x4) (Good 0) := by
  unfold key_check
  repeat' first
    | exact fail_good _ _ | exact with_mem (fail_good _ _) _ | exact finish_good _ _ | exact with_mem (finish_good _ _) _ | exact refund_good le_rfl _ _ | exact refund_good (Nat.zero_le _) _ _ | exact key_get_good _ _ _ _ | exact with_mem (key_get_good _ _ _ _) _
    | (refine Post.ok ?_; simp [Good, Fits, room, ends, max_pos]; done) | exact .fail
    | refine .bind fun _ _ => ?_ | split | dsimp only | simp only [uncurry]

theorem key_old_good (x0 x1 x2 x3 x4 x5) : Post (key_old x0 x1 x2 x3 x4 x5) fun r => Good 0 r.1 := by
  unfold key_old
  repeat' first
    | exact fail_good _ _ | exact with_mem (fail_good _ _) _ | exact finish_good _ _ | exact with_mem (finish_good _ _) _ | exact refund_good le_rfl _ _ | exact refund_good (Nat.zero_le _) _ _ | exact have_key_good _ _ | exact with_mem (have_key_good _ _) _ | exact key_get_good _ _ _ _ | exact with_mem (key_get_good _ _ _ _) _
    | (refine Post.ok ?_; simp [Good, Fits, room, ends, max_pos]; done) | exact .fail
    | refine .bind fun _ _ => ?_ | split | dsimp only | simp only [uncurry]

theorem key_fetched_good (x0 x1 x2 x3 x4) : Post (key_fetched x0 x1 x2 x3 x4) (Good 0) := by
  unfold key_fetched
  repeat' first
    | exact fail_good _ _ | exact with_mem (fail_good _ _) _ | exact finish_good _ _ | exact with_mem (finish_good _ _) _ | exact refund_good le_rfl _ _ | exact refund_good (Nat.zero_le _) _ _
    | (refine Post.ok ?_; simp [Good, Fits, room, ends, max_pos]; done) | exact .fail
    | refine .bind fun _ _ => ?_ | split | dsimp only | simp only [uncurry]

theorem key_new_good (x0 x1 x2 x3 x4 x5 x6) : Post (key_new x0 x1 x2 x3 x4 x5 x6) fun r => Good 0 r.1 := by
  unfold key_new
  repeat' first
    | exact fail_good _ _ | exact with_mem (fail_good _ _) _ | exact finish_good _ _ | exact with_mem (finish_good _ _) _ | exact refund_good le_rfl _ _ | exact refund_good (Nat.zero_le _) _ _
    | (refine Post.ok ?_; simp [Good, Fits, room, ends, max_pos]; done) | exact .fail
    | refine .bind fun _ _ => ?_ | split | dsimp only | simp only [uncurry]

theorem key_seal_good (x0 x1 x2 x3 x4) : Post (key_seal x0 x1 x2 x3 x4) (Good 0) := by
  unfold key_seal
  repeat' first
    | exact fail_good _ _ | exact with_mem (fail_good _ _) _ | exact finish_good _ _ | exact with_mem (finish_good _ _) _ | exact refund_good le_rfl _ _ | exact refund_good (Nat.zero_le _) _ _
    | (refine Post.ok ?_; simp [Good, Fits, room, ends, max_pos]; done) | exact .fail
    | refine .bind fun _ _ => ?_ | split | dsimp only | simp only [uncurry]

theorem key_swap_good (x0 x1 x2) : Post (key_swap x0 x1 x2) (Good 0) := by
  unfold key_swap
  repeat' first
    | exact fail_good _ _ | exact with_mem (fail_good _ _) _ | exact finish_good _ _ | exact with_mem (finish_good _ _) _ | exact refund_good le_rfl _ _ | exact refund_good (Nat.zero_le _) _ _ | exact have_key_good _ _ | exact with_mem (have_key_good _ _) _
    | (refine Post.ok ?_; simp [Good, Fits, room, ends, max_pos]; done) | exact .fail
    | refine .bind fun _ _ => ?_ | split | dsimp only | simp only [uncurry]

theorem begin_read_good (x0 x1 x2 x3 x4) : Post (begin_read x0 x1 x2 x3 x4) (Good 0) := by
  unfold begin_read
  repeat' first
    | exact fail_good _ _ | exact with_mem (fail_good _ _) _ | exact finish_good _ _ | exact with_mem (finish_good _ _) _ | exact refund_good le_rfl _ _ | exact refund_good (Nat.zero_le _) _ _
    | (refine Post.ok ?_; simp [Good, Fits, room, ends, max_pos]; done) | exact .fail
    | refine .bind fun _ _ => ?_ | split | dsimp only | simp only [uncurry]

theorem begin_swap_good (x0 x1 x2 x3 x4) : Post (begin_swap x0 x1 x2 x3 x4) (Good 0) := by
  unfold begin_swap
  repeat' first
    | exact fail_good _ _ | exact with_mem (fail_good _ _) _ | exact finish_good _ _ | exact with_mem (finish_good _ _) _ | exact refund_good le_rfl _ _ | exact refund_good (Nat.zero_le _) _ _
    | (refine Post.ok ?_; simp [Good, Fits, room, ends, max_pos]; done) | exact .fail
    | refine .bind fun _ _ => ?_ | split | dsimp only | simp only [uncurry]

theorem drawn_good (x0 x1 x2 x3) : Post (drawn x0 x1 x2 x3) (Good 0) := by
  unfold drawn
  repeat' first
    | exact fail_good _ _ | exact with_mem (fail_good _ _) _ | exact finish_good _ _ | exact with_mem (finish_good _ _) _ | exact refund_good le_rfl _ _ | exact refund_good (Nat.zero_le _) _ _
    | (refine Post.ok ?_; simp [Good, Fits, room, ends, max_pos]; done) | exact .fail
    | refine .bind fun _ _ => ?_ | split | dsimp only | simp only [uncurry]

theorem refund_read_good (x0 x1 x2 x3) : Post (refund_read x0 x1 x2 x3) (Good top) := by
  unfold refund_read
  repeat' first
    | exact fail_good _ _ | exact with_mem (fail_good _ _) _ | exact finish_good _ _ | exact with_mem (finish_good _ _) _ | exact refund_good le_rfl _ _ | exact refund_good (Nat.zero_le _) _ _
    | (refine Post.ok ?_; simp [Good, Fits, room, ends, max_pos]; done) | exact .fail
    | refine .bind fun _ _ => ?_ | split | dsimp only | simp only [uncurry]

theorem refund_swap_good (x0 x1 x2 x3) : Post (refund_swap x0 x1 x2 x3) (Good top) := by
  unfold refund_swap
  repeat' first
    | exact fail_good _ _ | exact with_mem (fail_good _ _) _ | exact finish_good _ _ | exact with_mem (finish_good _ _) _ | exact refund_good le_rfl _ _ | exact refund_good (Nat.zero_le _) _ _
    | (refine Post.ok ?_; simp [Good, Fits, room, ends, max_pos]; done) | exact .fail
    | refine .bind fun _ _ => ?_ | split | dsimp only | simp only [uncurry]

theorem posted_good (x0 x1 x2 x3 x4) : Post (posted x0 x1 x2 x3 x4) (Good top) := by
  unfold posted
  repeat' first
    | exact fail_good _ _ | exact with_mem (fail_good _ _) _ | exact finish_good _ _ | exact with_mem (finish_good _ _) _ | exact refund_good le_rfl _ _ | exact refund_good (Nat.zero_le _) _ _
    | (refine Post.ok ?_; simp [Good, Fits, room, ends, max_pos]; done) | exact .fail
    | refine .bind fun _ _ => ?_ | split | dsimp only | simp only [uncurry]

theorem finalized_good (x0 x1 x2 x3 x4 x5 x6 x7) : Post (finalized x0 x1 x2 x3 x4 x5 x6 x7) (Good top) := by
  unfold finalized
  repeat' first
    | exact fail_good _ _ | exact with_mem (fail_good _ _) _ | exact finish_good _ _ | exact with_mem (finish_good _ _) _ | exact refund_good le_rfl _ _ | exact refund_good (Nat.zero_le _) _ _
    | (refine Post.ok ?_; simp [Good, Fits, room, ends, max_pos]; done) | exact .fail
    | refine .bind fun _ _ => ?_ | split | dsimp only | simp only [uncurry]

theorem add_read_good (x0 x1 x2 x3) : Post (add_read x0 x1 x2 x3) (Good top) := by
  unfold add_read
  repeat' first
    | exact fail_good _ _ | exact with_mem (fail_good _ _) _ | exact finish_good _ _ | exact with_mem (finish_good _ _) _ | exact refund_good le_rfl _ _ | exact refund_good (Nat.zero_le _) _ _
    | (refine Post.ok ?_; simp [Good, Fits, room, ends, max_pos]; done) | exact .fail
    | refine .bind fun _ _ => ?_ | split | dsimp only | simp only [uncurry]

theorem add_swap_good (x0 x1 x2) : Post (add_swap x0 x1 x2) (Good top) := by
  unfold add_swap
  repeat' first
    | exact fail_good _ _ | exact with_mem (fail_good _ _) _ | exact finish_good _ _ | exact with_mem (finish_good _ _) _ | exact refund_good le_rfl _ _ | exact refund_good (Nat.zero_le _) _ _
    | (refine Post.ok ?_; simp [Good, Fits, room, ends, max_pos]; done) | exact .fail
    | refine .bind fun _ _ => ?_ | split | dsimp only | simp only [uncurry]

theorem blinded_good (c p e t r ev) : Post (blinded c p e t r ev) (Good (r.length + 1)) := by
  unfold blinded
  refine .bind fun _ _ => ?_
  split
  swap; · exact fail_good _ _
  iterate 3 (refine .bind fun _ _ => ?_; try dsimp only)
  refine .bind fun r' hr => ?_
  have l : r'.length = r.length + 1 := by
    unfold alloc.vec.Vec.push at hr
    dsimp only at hr
    split at hr
    · rw [← Result.ok_injective hr]; simp
    · exact (fail_not_ok hr).elim
  refine .bind fun n _ => ?_
  split
  · repeat refine .bind fun _ _ => ?_
    exact .ok ⟨.inr l.ge, _, _, _, _, rfl, by scalar_tac⟩
  · repeat refine .bind fun _ _ => ?_
    exact .ok ⟨.inr (by simp only [room]; scalar_tac), trivial⟩

/-- The sessions held after an action at `pos`. -/
def after : At → ℕ
  | .Blind _ _ _ r => r.length + 1
  | pos => room pos

theorem step_good (c m pos ev) : Post (step c m pos ev) fun r => Good (after pos) r.1 := by
  cases pos <;> unfold step <;> dsimp only [after, room] <;> first
    | exact with_mem (fail_good _ _) _ | exact with_mem (blinded_good _ _ _ _ _ _) _
    | exact with_mem (due_read_good _ _ _) _
    | exact with_mem (listed_good _ _ _ _ _) _
    | exact due_swap_good _ _ _ _
    | exact with_mem (take_read_good _ _ _) _
    | exact with_mem (take_swap_good _ _) _
    | exact with_mem (forget_read_good _) _
    | exact with_mem (forget_swap_good _) _
    | exact with_mem (key_read_good _ _ _ _) _
    | exact with_mem (key_check_good _ _ _ _ _) _
    | exact key_old_good _ _ _ _ _ _
    | exact with_mem (key_fetched_good _ _ _ _ _) _
    | exact key_new_good _ _ _ _ _ _ _
    | exact with_mem (key_seal_good _ _ _ _ _) _
    | exact with_mem (key_swap_good _ _ _) _
    | exact with_mem (begin_read_good _ _ _ _ _) _
    | exact with_mem (begin_swap_good _ _ _ _ _) _
    | exact with_mem (drawn_good _ _ _ _) _
    | exact with_mem (refund_read_good _ _ _ _) _
    | exact with_mem (refund_swap_good _ _ _ _) _
    | exact with_mem (posted_good _ _ _ _ _) _
    | exact with_mem (finalized_good _ _ _ _ _ _ _ _) _
    | exact with_mem (add_read_good _ _ _ _) _
    | exact with_mem (add_swap_good _ _ _) _

theorem blind_failed (c m p k t r e) : Post (step c m (.Blind p k t r) (.Failed e)) fun r => ends r.1.2 := by
  simp only [step, blinded, machine.bytes, machine.error, machine.fail, bind_tc_ok]; exact .ok rfl

end Sylvanite.Impl.Tok.Shape
