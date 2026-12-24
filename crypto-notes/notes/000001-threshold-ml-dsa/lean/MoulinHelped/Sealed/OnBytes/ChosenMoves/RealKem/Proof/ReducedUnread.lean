import MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem.Proof.Plan
/-! # The steps of the books do not read the list of secrets -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem.Unread
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {G : Setup} {α β : Type} {W : Wire G} {L : List ((Party G × Ct) × Short)}

@[reducible] def told (L : List ((Party G × Ct) × Short)) (b : Books W) : Books W := { b with learnt := L }
/-- On books with another list of secrets, p' does what p does. -/
def Twin (L : List ((Party G × Ct) × Short)) (p p' : Act W α) : Prop := ∀ b, p' (told L b) = (fun r => (r.1, told L r.2)) <$> p b
namespace Twin
theorem ret (a : α) : Twin (W := W) L (pure a) (pure a) := fun _ => rfl
theorem bind {p p' : Act W α} {f f' : α → Act W β} (h : Twin L p p') (h' : ∀ a, Twin L (f a) (f' a)) : Twin L (p >>= f) (p' >>= f') := fun b => by
  show p' (told L b) >>= (fun r => f' r.1 r.2) = _ <$> (p b >>= fun r => f r.1 r.2)
  rw [h b, bind_map_left, _root_.map_bind]; exact congrArg _ (funext fun r => h' r.1 r.2)
theorem map {p p' : Act W α} (f : α → β) (h : Twin L p p') : Twin L (f <$> p) (f <$> p') := fun b => by
  show p' (told L b) >>= (fun r => pure (f r.1, r.2)) = _ <$> (p b >>= fun r => pure (f r.1, r.2))
  rw [h b, bind_map_left, _root_.map_bind]; rfl
theorem reads {f f' : Books W → Act W α} (h : ∀ b, Twin L (f b) (f' (told L b))) : Twin L (get >>= f) (get >>= f') := fun b => h b b
theorem sets {x y : Books W} (h : y = told L x) : Twin L (set x : Act W PUnit) (set y) := fun _ => h ▸ rfl
theorem edits {g g' : Books W → Books W} (h : ∀ b, g' (told L b) = told L (g b)) : Twin L (modify g : Act W PUnit) (modify g') := fun b =>
  congrArg (fun x => Prog.ret (PUnit.unit, x)) (h b)
theorem lifts (q : Deeds G α) : Twin (W := W) L (liftM q) (liftM q) := fun b => by
  show q >>= (fun a => pure (a, told L b)) = _ <$> (q >>= fun a => pure (a, b))
  rw [_root_.map_bind]; rfl
theorem cond {c c' : Prop} {i : Decidable c} {i' : Decidable c'} {p p' q q' : Act W α} (e : c = c') (h : Twin L p p') (h' : Twin L q q') :
    Twin L (@ite _ c i p q) (@ite _ c' i' p' q') := by
  subst e; cases Subsingleton.elim i i'; split_ifs; exacts [h, h']
theorem all {A : Type} {f f' : A → Act W α} (l : List A) (h : ∀ a, Twin L (f a) (f' a)) : Twin L (l.mapM f) (l.mapM f') := by
  induction l with
  | nil => exact ret _
  | cons x l ih => rw [List.mapM_cons, List.mapM_cons]; exact (h x).bind fun _ => ih.bind fun _ => ret _
theorem loop {A : Type} {f f' : A → β → Act W (ForInStep β)} (l : List A) (h : ∀ a u, Twin L (f a u) (f' a u)) (u : β) : Twin L (forIn l u f) (forIn l u f') := by
  induction l generalizing u with
  | nil => exact ret _
  | cons x l ih => rw [List.forIn_cons, List.forIn_cons]; exact (h x u).bind fun r => by cases r; exacts [ret _, ih _]
theorem opt {A : Type} {o : Option A} {p p' : Act W α} {f f' : A → Act W α} (h : Twin L p p') (h' : ∀ a, Twin L (f a) (f' a)) : Twin L (o.elim p f) (o.elim p' f') := by
  cases o; exacts [h, h' _]
end Twin
variable (b : Books W)
theorem told_key : (told L b).key = b.key := rfl
theorem told_mark : (told L b).mark = b.mark := rfl
theorem told_echo : (told L b).echo = b.echo := rfl
theorem told_runKey : (told L b).runKey = b.runKey := rfl
theorem told_sum : (told L b).sum = b.sum := rfl
theorem told_truth : (told L b).truth = b.truth := rfl
theorem told_mock : (told L b).mock = b.mock := rfl
theorem told_mended : (told L b).mended = b.mended := rfl
theorem told_pad : (told L b).pad = b.pad := rfl
theorem told_known : (told L b).known = b.known := rfl
theorem told_owed : (told L b).owed = b.owed := rfl
theorem twin_setBase (rid j p) : Twin (W := W) L (setBase rid j p) (setBase rid j p) := by
  unfold setBase
  repeat' first
    | with_reducible_and_instances exact Twin.ret _
    | with_reducible_and_instances exact Twin.lifts _
    | ((with_reducible_and_instances refine Twin.sets ?_); exact rfl)
    | ((with_reducible_and_instances refine Twin.edits fun _ => ?_); exact rfl)
    | ((with_reducible_and_instances refine Twin.reads fun b => ?_); (try dsimp only [told_key, told_mark, told_echo, told_runKey, told_sum, told_truth, told_mock, told_mended, told_pad, told_known, told_owed]))
    | with_reducible_and_instances refine Twin.map _ ?_
    | with_reducible_and_instances refine Twin.bind ?_ fun _ => ?_
    | ((with_reducible_and_instances refine Twin.cond ?_ ?_ ?_); exact rfl)
    | with_reducible_and_instances refine Twin.all _ fun _ => ?_
    | with_reducible_and_instances refine Twin.loop _ (fun _ _ => ?_) _
    | with_reducible_and_instances refine Twin.opt ?_ fun _ => ?_
    | dsimp only
    | split
theorem twin_tagged (i κ v e y) : Twin (W := W) L (tagged i κ v e y) (tagged i κ v e y) := by
  unfold tagged
  repeat' first
    | with_reducible_and_instances exact Twin.ret _
    | with_reducible_and_instances exact Twin.lifts _
    | ((with_reducible_and_instances refine Twin.sets ?_); exact rfl)
    | ((with_reducible_and_instances refine Twin.edits fun _ => ?_); exact rfl)
    | ((with_reducible_and_instances refine Twin.reads fun b => ?_); (try dsimp only [told_key, told_mark, told_echo, told_runKey, told_sum, told_truth, told_mock, told_mended, told_pad, told_known, told_owed]))
    | with_reducible_and_instances refine Twin.map _ ?_
    | with_reducible_and_instances refine Twin.bind ?_ fun _ => ?_
    | ((with_reducible_and_instances refine Twin.cond ?_ ?_ ?_); exact rfl)
    | with_reducible_and_instances refine Twin.all _ fun _ => ?_
    | with_reducible_and_instances refine Twin.loop _ (fun _ _ => ?_) _
    | with_reducible_and_instances refine Twin.opt ?_ fun _ => ?_
    | dsimp only
    | split
theorem twin_starting (a) : Twin (W := W) L (starting a) (starting a) := by
  unfold starting
  repeat' first
    | with_reducible_and_instances exact Twin.ret _
    | with_reducible_and_instances exact Twin.lifts _
    | ((with_reducible_and_instances refine Twin.sets ?_); exact rfl)
    | ((with_reducible_and_instances refine Twin.edits fun _ => ?_); exact rfl)
    | ((with_reducible_and_instances refine Twin.reads fun b => ?_); (try dsimp only [told_key, told_mark, told_echo, told_runKey, told_sum, told_truth, told_mock, told_mended, told_pad, told_known, told_owed]))
    | with_reducible_and_instances refine Twin.map _ ?_
    | with_reducible_and_instances refine Twin.bind ?_ fun _ => ?_
    | ((with_reducible_and_instances refine Twin.cond ?_ ?_ ?_); exact rfl)
    | with_reducible_and_instances refine Twin.all _ fun _ => ?_
    | with_reducible_and_instances refine Twin.loop _ (fun _ _ => ?_) _
    | with_reducible_and_instances refine Twin.opt ?_ fun _ => ?_
    | dsimp only
    | split
theorem twin_firstReply (i a n) : Twin (W := W) L (firstReply i a n) (firstReply i a n) := by
  unfold firstReply
  repeat' first
    | with_reducible_and_instances exact Twin.ret _
    | with_reducible_and_instances exact Twin.lifts _
    | ((with_reducible_and_instances refine Twin.sets ?_); exact rfl)
    | ((with_reducible_and_instances refine Twin.edits fun _ => ?_); exact rfl)
    | ((with_reducible_and_instances refine Twin.reads fun b => ?_); (try dsimp only [told_key, told_mark, told_echo, told_runKey, told_sum, told_truth, told_mock, told_mended, told_pad, told_known, told_owed]))
    | with_reducible_and_instances refine Twin.map _ ?_
    | with_reducible_and_instances refine Twin.bind ?_ fun _ => ?_
    | ((with_reducible_and_instances refine Twin.cond ?_ ?_ ?_); exact rfl)
    | with_reducible_and_instances refine Twin.all _ fun _ => ?_
    | with_reducible_and_instances refine Twin.loop _ (fun _ _ => ?_) _
    | with_reducible_and_instances refine Twin.opt ?_ fun _ => ?_
    | dsimp only
    | split
theorem twin_dealing (i a) : Twin (W := W) L (dealing i a) (dealing i a) := by
  unfold dealing
  repeat' first
    | with_reducible_and_instances exact Twin.ret _
    | with_reducible_and_instances exact Twin.lifts _
    | ((with_reducible_and_instances refine Twin.sets ?_); exact rfl)
    | ((with_reducible_and_instances refine Twin.edits fun _ => ?_); exact rfl)
    | with_reducible_and_instances exact twin_starting ..
    | with_reducible_and_instances exact twin_firstReply ..
    | ((with_reducible_and_instances refine Twin.reads fun b => ?_); (try dsimp only [told_key, told_mark, told_echo, told_runKey, told_sum, told_truth, told_mock, told_mended, told_pad, told_known, told_owed]))
    | with_reducible_and_instances refine Twin.map _ ?_
    | with_reducible_and_instances refine Twin.bind ?_ fun _ => ?_
    | ((with_reducible_and_instances refine Twin.cond ?_ ?_ ?_); exact rfl)
    | with_reducible_and_instances refine Twin.all _ fun _ => ?_
    | with_reducible_and_instances refine Twin.loop _ (fun _ _ => ?_) _
    | with_reducible_and_instances refine Twin.opt ?_ fun _ => ?_
    | dsimp only
    | split
theorem twin_greeting (i p d) : Twin (W := W) L (greeting i p d) (greeting i p d) := by
  unfold greeting
  repeat' first
    | with_reducible_and_instances exact Twin.ret _
    | with_reducible_and_instances exact Twin.lifts _
    | ((with_reducible_and_instances refine Twin.sets ?_); exact rfl)
    | ((with_reducible_and_instances refine Twin.edits fun _ => ?_); exact rfl)
    | with_reducible_and_instances exact twin_starting ..
    | with_reducible_and_instances exact twin_firstReply ..
    | ((with_reducible_and_instances refine Twin.reads fun b => ?_); (try dsimp only [told_key, told_mark, told_echo, told_runKey, told_sum, told_truth, told_mock, told_mended, told_pad, told_known, told_owed]))
    | with_reducible_and_instances refine Twin.map _ ?_
    | with_reducible_and_instances refine Twin.bind ?_ fun _ => ?_
    | ((with_reducible_and_instances refine Twin.cond ?_ ?_ ?_); exact rfl)
    | with_reducible_and_instances refine Twin.all _ fun _ => ?_
    | with_reducible_and_instances refine Twin.loop _ (fun _ _ => ?_) _
    | with_reducible_and_instances refine Twin.opt ?_ fun _ => ?_
    | dsimp only
    | split
theorem twin_marking (i l v s last x) : Twin (W := W) L (marking i l v s last x) (marking i l v s last x) := by
  unfold marking
  repeat' first
    | with_reducible_and_instances exact Twin.ret _
    | with_reducible_and_instances exact Twin.lifts _
    | ((with_reducible_and_instances refine Twin.sets ?_); exact rfl)
    | ((with_reducible_and_instances refine Twin.edits fun _ => ?_); exact rfl)
    | ((with_reducible_and_instances refine Twin.reads fun b => ?_); (try dsimp only [told_key, told_mark, told_echo, told_runKey, told_sum, told_truth, told_mock, told_mended, told_pad, told_known, told_owed]))
    | with_reducible_and_instances refine Twin.map _ ?_
    | with_reducible_and_instances refine Twin.bind ?_ fun _ => ?_
    | ((with_reducible_and_instances refine Twin.cond ?_ ?_ ?_); exact rfl)
    | with_reducible_and_instances refine Twin.all _ fun _ => ?_
    | with_reducible_and_instances refine Twin.loop _ (fun _ _ => ?_) _
    | with_reducible_and_instances refine Twin.opt ?_ fun _ => ?_
    | dsimp only
    | split
theorem twin_opening (l v s j κ m) : Twin (W := W) L (opening l v s j κ m) (opening l v s j κ m) := by
  unfold opening
  repeat' first
    | with_reducible_and_instances exact Twin.ret _
    | with_reducible_and_instances exact Twin.lifts _
    | ((with_reducible_and_instances refine Twin.sets ?_); exact rfl)
    | ((with_reducible_and_instances refine Twin.edits fun _ => ?_); exact rfl)
    | ((with_reducible_and_instances refine Twin.reads fun b => ?_); (try dsimp only [told_key, told_mark, told_echo, told_runKey, told_sum, told_truth, told_mock, told_mended, told_pad, told_known, told_owed]))
    | with_reducible_and_instances refine Twin.map _ ?_
    | with_reducible_and_instances refine Twin.bind ?_ fun _ => ?_
    | ((with_reducible_and_instances refine Twin.cond ?_ ?_ ?_); exact rfl)
    | with_reducible_and_instances refine Twin.all _ fun _ => ?_
    | with_reducible_and_instances refine Twin.loop _ (fun _ _ => ?_) _
    | with_reducible_and_instances refine Twin.opt ?_ fun _ => ?_
    | dsimp only
    | split
theorem twin_repeating (j a c) : Twin (W := W) L (repeating j a c) (repeating j a c) := by
  unfold repeating
  repeat' first
    | with_reducible_and_instances exact Twin.ret _
    | with_reducible_and_instances exact Twin.lifts _
    | ((with_reducible_and_instances refine Twin.sets ?_); exact rfl)
    | ((with_reducible_and_instances refine Twin.edits fun _ => ?_); exact rfl)
    | ((with_reducible_and_instances refine Twin.reads fun b => ?_); (try dsimp only [told_key, told_mark, told_echo, told_runKey, told_sum, told_truth, told_mock, told_mended, told_pad, told_known, told_owed]))
    | with_reducible_and_instances refine Twin.map _ ?_
    | with_reducible_and_instances refine Twin.bind ?_ fun _ => ?_
    | ((with_reducible_and_instances refine Twin.cond ?_ ?_ ?_); exact rfl)
    | with_reducible_and_instances refine Twin.all _ fun _ => ?_
    | with_reducible_and_instances refine Twin.loop _ (fun _ _ => ?_) _
    | with_reducible_and_instances refine Twin.opt ?_ fun _ => ?_
    | dsimp only
    | split
theorem twin_readying (j a) : Twin (W := W) L (readying j a) (readying j a) := by
  unfold readying
  repeat' first
    | with_reducible_and_instances exact Twin.ret _
    | with_reducible_and_instances exact Twin.lifts _
    | ((with_reducible_and_instances refine Twin.sets ?_); exact rfl)
    | ((with_reducible_and_instances refine Twin.edits fun _ => ?_); exact rfl)
    | with_reducible_and_instances exact twin_setBase ..
    | ((with_reducible_and_instances refine Twin.reads fun b => ?_); (try dsimp only [told_key, told_mark, told_echo, told_runKey, told_sum, told_truth, told_mock, told_mended, told_pad, told_known, told_owed]))
    | with_reducible_and_instances refine Twin.map _ ?_
    | with_reducible_and_instances refine Twin.bind ?_ fun _ => ?_
    | ((with_reducible_and_instances refine Twin.cond ?_ ?_ ?_); exact rfl)
    | with_reducible_and_instances refine Twin.all _ fun _ => ?_
    | with_reducible_and_instances refine Twin.loop _ (fun _ _ => ?_) _
    | with_reducible_and_instances refine Twin.opt ?_ fun _ => ?_
    | dsimp only
    | split
theorem twin_keyMessage (j x) : Twin (W := W) L (keyMessage j x) (keyMessage j x) := by
  unfold keyMessage
  repeat' first
    | with_reducible_and_instances exact Twin.ret _
    | with_reducible_and_instances exact Twin.lifts _
    | ((with_reducible_and_instances refine Twin.sets ?_); exact rfl)
    | ((with_reducible_and_instances refine Twin.edits fun _ => ?_); exact rfl)
    | with_reducible_and_instances exact twin_firstReply ..
    | with_reducible_and_instances exact twin_setBase ..
    | with_reducible_and_instances exact twin_repeating ..
    | ((with_reducible_and_instances refine Twin.reads fun b => ?_); (try dsimp only [told_key, told_mark, told_echo, told_runKey, told_sum, told_truth, told_mock, told_mended, told_pad, told_known, told_owed]))
    | with_reducible_and_instances refine Twin.map _ ?_
    | with_reducible_and_instances refine Twin.bind ?_ fun _ => ?_
    | ((with_reducible_and_instances refine Twin.cond ?_ ?_ ?_); exact rfl)
    | with_reducible_and_instances refine Twin.all _ fun _ => ?_
    | with_reducible_and_instances refine Twin.loop _ (fun _ _ => ?_) _
    | with_reducible_and_instances refine Twin.opt ?_ fun _ => ?_
    | dsimp only
    | split
theorem twin_message (j x) : Twin (W := W) L (message j x) (message j x) := by
  unfold message
  repeat' first
    | with_reducible_and_instances exact Twin.ret _
    | with_reducible_and_instances exact Twin.lifts _
    | ((with_reducible_and_instances refine Twin.sets ?_); exact rfl)
    | ((with_reducible_and_instances refine Twin.edits fun _ => ?_); exact rfl)
    | with_reducible_and_instances exact twin_keyMessage ..
    | with_reducible_and_instances exact twin_setBase ..
    | with_reducible_and_instances exact twin_readying ..
    | ((with_reducible_and_instances refine Twin.reads fun b => ?_); (try dsimp only [told_key, told_mark, told_echo, told_runKey, told_sum, told_truth, told_mock, told_mended, told_pad, told_known, told_owed]))
    | with_reducible_and_instances refine Twin.map _ ?_
    | with_reducible_and_instances refine Twin.bind ?_ fun _ => ?_
    | ((with_reducible_and_instances refine Twin.cond ?_ ?_ ?_); exact rfl)
    | with_reducible_and_instances refine Twin.all _ fun _ => ?_
    | with_reducible_and_instances refine Twin.loop _ (fun _ _ => ?_) _
    | with_reducible_and_instances refine Twin.opt ?_ fun _ => ?_
    | dsimp only
    | split
theorem twin_plain (j x) : Twin (W := W) L (ChosenMoves.plain j x) (ChosenMoves.plain j x) := by
  unfold ChosenMoves.plain
  repeat' first
    | with_reducible_and_instances exact Twin.ret _
    | with_reducible_and_instances exact Twin.lifts _
    | ((with_reducible_and_instances refine Twin.sets ?_); exact rfl)
    | ((with_reducible_and_instances refine Twin.edits fun _ => ?_); exact rfl)
    | with_reducible_and_instances exact twin_message ..
    | with_reducible_and_instances exact twin_tagged ..
    | ((with_reducible_and_instances refine Twin.reads fun b => ?_); (try dsimp only [told_key, told_mark, told_echo, told_runKey, told_sum, told_truth, told_mock, told_mended, told_pad, told_known, told_owed]))
    | with_reducible_and_instances refine Twin.map _ ?_
    | with_reducible_and_instances refine Twin.bind ?_ fun _ => ?_
    | ((with_reducible_and_instances refine Twin.cond ?_ ?_ ?_); exact rfl)
    | with_reducible_and_instances refine Twin.all _ fun _ => ?_
    | with_reducible_and_instances refine Twin.loop _ (fun _ _ => ?_) _
    | with_reducible_and_instances refine Twin.opt ?_ fun _ => ?_
    | dsimp only
    | split
theorem twin_storing (a key) : Twin (W := W) L (storing a key) (storing a key) := by
  unfold storing
  repeat' first
    | with_reducible_and_instances exact Twin.ret _
    | with_reducible_and_instances exact Twin.lifts _
    | ((with_reducible_and_instances refine Twin.sets ?_); exact rfl)
    | ((with_reducible_and_instances refine Twin.edits fun _ => ?_); exact rfl)
    | ((with_reducible_and_instances refine Twin.reads fun b => ?_); (try dsimp only [told_key, told_mark, told_echo, told_runKey, told_sum, told_truth, told_mock, told_mended, told_pad, told_known, told_owed]))
    | with_reducible_and_instances refine Twin.map _ ?_
    | with_reducible_and_instances refine Twin.bind ?_ fun _ => ?_
    | ((with_reducible_and_instances refine Twin.cond ?_ ?_ ?_); exact rfl)
    | with_reducible_and_instances refine Twin.all _ fun _ => ?_
    | with_reducible_and_instances refine Twin.loop _ (fun _ _ => ?_) _
    | with_reducible_and_instances refine Twin.opt ?_ fun _ => ?_
    | dsimp only
    | split
theorem twin_sealing (i x) : Twin (W := W) L (sealing i x) (sealing i x) := by
  unfold sealing
  repeat' first
    | with_reducible_and_instances exact Twin.ret _
    | with_reducible_and_instances exact Twin.lifts _
    | ((with_reducible_and_instances refine Twin.sets ?_); exact rfl)
    | ((with_reducible_and_instances refine Twin.edits fun _ => ?_); exact rfl)
    | with_reducible_and_instances exact twin_marking ..
    | with_reducible_and_instances exact twin_opening ..
    | with_reducible_and_instances exact twin_plain ..
    | ((with_reducible_and_instances refine Twin.reads fun b => ?_); (try dsimp only [told_key, told_mark, told_echo, told_runKey, told_sum, told_truth, told_mock, told_mended, told_pad, told_known, told_owed]))
    | with_reducible_and_instances refine Twin.map _ ?_
    | with_reducible_and_instances refine Twin.bind ?_ fun _ => ?_
    | ((with_reducible_and_instances refine Twin.cond ?_ ?_ ?_); exact rfl)
    | with_reducible_and_instances refine Twin.all _ fun _ => ?_
    | with_reducible_and_instances refine Twin.loop _ (fun _ _ => ?_) _
    | with_reducible_and_instances refine Twin.opt ?_ fun _ => ?_
    | dsimp only
    | split
theorem twin_shownBy (j x) : Twin (W := W) L (shownBy j x) (shownBy j x) := by
  unfold shownBy
  repeat' first
    | with_reducible_and_instances exact Twin.ret _
    | with_reducible_and_instances exact Twin.lifts _
    | ((with_reducible_and_instances refine Twin.sets ?_); exact rfl)
    | ((with_reducible_and_instances refine Twin.edits fun _ => ?_); exact rfl)
    | ((with_reducible_and_instances refine Twin.reads fun b => ?_); (try dsimp only [told_key, told_mark, told_echo, told_runKey, told_sum, told_truth, told_mock, told_mended, told_pad, told_known, told_owed]))
    | with_reducible_and_instances refine Twin.map _ ?_
    | with_reducible_and_instances refine Twin.bind ?_ fun _ => ?_
    | ((with_reducible_and_instances refine Twin.cond ?_ ?_ ?_); exact rfl)
    | with_reducible_and_instances refine Twin.all _ fun _ => ?_
    | with_reducible_and_instances refine Twin.loop _ (fun _ _ => ?_) _
    | with_reducible_and_instances refine Twin.opt ?_ fun _ => ?_
    | dsimp only
    | split
theorem twin_ending (rid j) : Twin (W := W) L (ending rid j) (ending rid j) := by
  unfold ending
  repeat' first
    | with_reducible_and_instances exact Twin.ret _
    | with_reducible_and_instances exact Twin.lifts _
    | ((with_reducible_and_instances refine Twin.sets ?_); exact rfl)
    | ((with_reducible_and_instances refine Twin.edits fun _ => ?_); exact rfl)
    | ((with_reducible_and_instances refine Twin.reads fun b => ?_); (try dsimp only [told_key, told_mark, told_echo, told_runKey, told_sum, told_truth, told_mock, told_mended, told_pad, told_known, told_owed]))
    | with_reducible_and_instances refine Twin.map _ ?_
    | with_reducible_and_instances refine Twin.bind ?_ fun _ => ?_
    | ((with_reducible_and_instances refine Twin.cond ?_ ?_ ?_); exact rfl)
    | with_reducible_and_instances refine Twin.all _ fun _ => ?_
    | with_reducible_and_instances refine Twin.loop _ (fun _ _ => ?_) _
    | with_reducible_and_instances refine Twin.opt ?_ fun _ => ?_
    | dsimp only
    | split
theorem twin_stopping (i x) : Twin (W := W) L (stopping i x) (stopping i x) := by
  unfold stopping
  repeat' first
    | with_reducible_and_instances exact Twin.ret _
    | with_reducible_and_instances exact Twin.lifts _
    | ((with_reducible_and_instances refine Twin.sets ?_); exact rfl)
    | ((with_reducible_and_instances refine Twin.edits fun _ => ?_); exact rfl)
    | with_reducible_and_instances exact twin_marking ..
    | with_reducible_and_instances exact twin_ending ..
    | with_reducible_and_instances exact twin_opening ..
    | with_reducible_and_instances exact twin_shownBy ..
    | ((with_reducible_and_instances refine Twin.reads fun b => ?_); (try dsimp only [told_key, told_mark, told_echo, told_runKey, told_sum, told_truth, told_mock, told_mended, told_pad, told_known, told_owed]))
    | with_reducible_and_instances refine Twin.map _ ?_
    | with_reducible_and_instances refine Twin.bind ?_ fun _ => ?_
    | ((with_reducible_and_instances refine Twin.cond ?_ ?_ ?_); exact rfl)
    | with_reducible_and_instances refine Twin.all _ fun _ => ?_
    | with_reducible_and_instances refine Twin.loop _ (fun _ _ => ?_) _
    | with_reducible_and_instances refine Twin.opt ?_ fun _ => ?_
    | dsimp only
    | split
theorem twin_beginning (a v r) : Twin (W := W) L (beginning a v r) (beginning a v r) := by
  unfold beginning
  repeat' first
    | with_reducible_and_instances exact Twin.ret _
    | with_reducible_and_instances exact Twin.lifts _
    | ((with_reducible_and_instances refine Twin.sets ?_); exact rfl)
    | ((with_reducible_and_instances refine Twin.edits fun _ => ?_); exact rfl)
    | with_reducible_and_instances exact twin_setBase ..
    | with_reducible_and_instances exact twin_readying ..
    | ((with_reducible_and_instances refine Twin.reads fun b => ?_); (try dsimp only [told_key, told_mark, told_echo, told_runKey, told_sum, told_truth, told_mock, told_mended, told_pad, told_known, told_owed]))
    | with_reducible_and_instances refine Twin.map _ ?_
    | with_reducible_and_instances refine Twin.bind ?_ fun _ => ?_
    | ((with_reducible_and_instances refine Twin.cond ?_ ?_ ?_); exact rfl)
    | with_reducible_and_instances refine Twin.all _ fun _ => ?_
    | with_reducible_and_instances refine Twin.loop _ (fun _ _ => ?_) _
    | with_reducible_and_instances refine Twin.opt ?_ fun _ => ?_
    | dsimp only
    | split
theorem twin_speaking (i x k y) : Twin (W := W) L (speaking i x k y) (speaking i x k y) := by
  unfold speaking
  repeat' first
    | with_reducible_and_instances exact Twin.ret _
    | with_reducible_and_instances exact Twin.lifts _
    | ((with_reducible_and_instances refine Twin.sets ?_); exact rfl)
    | ((with_reducible_and_instances refine Twin.edits fun _ => ?_); exact rfl)
    | with_reducible_and_instances exact twin_beginning ..
    | with_reducible_and_instances exact twin_tagged ..
    | ((with_reducible_and_instances refine Twin.reads fun b => ?_); (try dsimp only [told_key, told_mark, told_echo, told_runKey, told_sum, told_truth, told_mock, told_mended, told_pad, told_known, told_owed]))
    | with_reducible_and_instances refine Twin.map _ ?_
    | with_reducible_and_instances refine Twin.bind ?_ fun _ => ?_
    | ((with_reducible_and_instances refine Twin.cond ?_ ?_ ?_); exact rfl)
    | with_reducible_and_instances refine Twin.all _ fun _ => ?_
    | with_reducible_and_instances refine Twin.loop _ (fun _ _ => ?_) _
    | with_reducible_and_instances refine Twin.opt ?_ fun _ => ?_
    | dsimp only
    | split
theorem twin_feeding (j x k prev) : Twin (W := W) L (feeding j x k prev) (feeding j x k prev) := by
  unfold feeding
  repeat' first
    | with_reducible_and_instances exact Twin.ret _
    | with_reducible_and_instances exact Twin.lifts _
    | ((with_reducible_and_instances refine Twin.sets ?_); exact rfl)
    | ((with_reducible_and_instances refine Twin.edits fun _ => ?_); exact rfl)
    | with_reducible_and_instances exact twin_readying ..
    | ((with_reducible_and_instances refine Twin.reads fun b => ?_); (try dsimp only [told_key, told_mark, told_echo, told_runKey, told_sum, told_truth, told_mock, told_mended, told_pad, told_known, told_owed]))
    | with_reducible_and_instances refine Twin.map _ ?_
    | with_reducible_and_instances refine Twin.bind ?_ fun _ => ?_
    | ((with_reducible_and_instances refine Twin.cond ?_ ?_ ?_); exact rfl)
    | with_reducible_and_instances refine Twin.all _ fun _ => ?_
    | with_reducible_and_instances refine Twin.loop _ (fun _ _ => ?_) _
    | with_reducible_and_instances refine Twin.opt ?_ fun _ => ?_
    | dsimp only
    | split
theorem twin_summing (i x k prev) : Twin (W := W) L (summing i x k prev) (summing i x k prev) := by
  unfold summing
  repeat' first
    | with_reducible_and_instances exact Twin.ret _
    | with_reducible_and_instances exact Twin.lifts _
    | ((with_reducible_and_instances refine Twin.sets ?_); exact rfl)
    | ((with_reducible_and_instances refine Twin.edits fun _ => ?_); exact rfl)
    | with_reducible_and_instances exact twin_feeding ..
    | ((with_reducible_and_instances refine Twin.reads fun b => ?_); (try dsimp only [told_key, told_mark, told_echo, told_runKey, told_sum, told_truth, told_mock, told_mended, told_pad, told_known, told_owed]))
    | with_reducible_and_instances refine Twin.map _ ?_
    | with_reducible_and_instances refine Twin.bind ?_ fun _ => ?_
    | ((with_reducible_and_instances refine Twin.cond ?_ ?_ ?_); exact rfl)
    | with_reducible_and_instances refine Twin.all _ fun _ => ?_
    | with_reducible_and_instances refine Twin.loop _ (fun _ _ => ?_) _
    | with_reducible_and_instances refine Twin.opt ?_ fun _ => ?_
    | dsimp only
    | split
theorem twin_truly (i a a' key x w) : Twin (W := W) L (truly i a a' key x w) (truly i a a' key x w) := by
  unfold truly
  repeat' first
    | with_reducible_and_instances exact Twin.ret _
    | with_reducible_and_instances exact Twin.lifts _
    | ((with_reducible_and_instances refine Twin.sets ?_); exact rfl)
    | ((with_reducible_and_instances refine Twin.edits fun _ => ?_); exact rfl)
    | with_reducible_and_instances exact twin_greeting ..
    | with_reducible_and_instances exact twin_dealing ..
    | with_reducible_and_instances exact twin_storing ..
    | with_reducible_and_instances exact twin_sealing ..
    | with_reducible_and_instances exact twin_stopping ..
    | with_reducible_and_instances exact twin_tagged ..
    | with_reducible_and_instances exact twin_speaking ..
    | with_reducible_and_instances exact twin_summing ..
    | ((with_reducible_and_instances refine Twin.reads fun b => ?_); (try dsimp only [told_key, told_mark, told_echo, told_runKey, told_sum, told_truth, told_mock, told_mended, told_pad, told_known, told_owed]))
    | with_reducible_and_instances refine Twin.map _ ?_
    | with_reducible_and_instances refine Twin.bind ?_ fun _ => ?_
    | ((with_reducible_and_instances refine Twin.cond ?_ ?_ ?_); exact rfl)
    | with_reducible_and_instances refine Twin.all _ fun _ => ?_
    | with_reducible_and_instances refine Twin.loop _ (fun _ _ => ?_) _
    | with_reducible_and_instances refine Twin.opt ?_ fun _ => ?_
    | dsimp only
    | split
theorem twin_giving (i x) : Twin (W := W) L (giving i x) (giving i x) := by
  unfold giving
  repeat' first
    | with_reducible_and_instances exact Twin.ret _
    | with_reducible_and_instances exact Twin.lifts _
    | ((with_reducible_and_instances refine Twin.sets ?_); exact rfl)
    | ((with_reducible_and_instances refine Twin.edits fun _ => ?_); exact rfl)
    | with_reducible_and_instances exact twin_truly ..
    | ((with_reducible_and_instances refine Twin.reads fun b => ?_); (try dsimp only [told_key, told_mark, told_echo, told_runKey, told_sum, told_truth, told_mock, told_mended, told_pad]))
    | with_reducible_and_instances refine Twin.map _ ?_
    | with_reducible_and_instances refine Twin.bind ?_ fun _ => ?_
    | ((with_reducible_and_instances refine Twin.cond ?_ ?_ ?_); exact rfl)
    | with_reducible_and_instances refine Twin.all _ fun _ => ?_
    | with_reducible_and_instances refine Twin.loop _ (fun _ _ => ?_) _
    | with_reducible_and_instances refine Twin.opt ?_ fun _ => ?_
    | dsimp only
    | split
theorem twin_stepping (i x) : Twin (W := W) L (stepping i x) (stepping i x) := by
  unfold stepping
  repeat' first
    | with_reducible_and_instances exact Twin.ret _
    | with_reducible_and_instances exact Twin.lifts _
    | ((with_reducible_and_instances refine Twin.sets ?_); exact rfl)
    | ((with_reducible_and_instances refine Twin.edits fun _ => ?_); exact rfl)
    | with_reducible_and_instances exact twin_giving ..
    | ((with_reducible_and_instances refine Twin.reads fun b => ?_); (try dsimp only [told_key, told_mark, told_echo, told_runKey, told_sum, told_truth, told_mock, told_mended, told_pad, told_known, told_owed]))
    | with_reducible_and_instances refine Twin.map _ ?_
    | with_reducible_and_instances refine Twin.bind ?_ fun _ => ?_
    | ((with_reducible_and_instances refine Twin.cond ?_ ?_ ?_); exact rfl)
    | with_reducible_and_instances refine Twin.all _ fun _ => ?_
    | with_reducible_and_instances refine Twin.loop _ (fun _ _ => ?_) _
    | with_reducible_and_instances refine Twin.opt ?_ fun _ => ?_
    | dsimp only
    | refine Twin.cond rfl ?_ ?_
    | split
theorem front_told (z : Threshold.Move (layered W)) (n : ¬ (z matches .oracle (.inr (.half ..)) | .ideal ..)) (d : Dict G) :
    front z (told L b, d) = (fun r => (r.1, told L r.2.1, r.2.2)) <$> front z (b, d) := by
  have e : inFront z (told L b) = (fun r => (r.1, told L r.2)) <$> inFront z b := by
    rcases z with ((z | z) | z) | ⟨i, run, x⟩ | _ | _
    · rw [inFront, inFront, Functor.map_map]
    · rw [inFront, inFront, Functor.map_map]; rfl
    · cases z with
      | half => exact absurd rfl n
      | _ => rfl
    · rw [inFront, inFront]
      split_ifs
      · rw [show (stepping i x).run (told L b) = _ from twin_stepping i x b, Functor.map_map, Functor.map_map]; rfl
      · rfl
    · rfl
    · exact absurd rfl n
  rw [front, front, e, Threshold.serve_map', Functor.map_map, Functor.map_map]
end MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem.Unread
