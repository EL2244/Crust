import Gyre.Party.Many.Statement.Translator
import Gyre.Party.Many.Proof.LinksTyped
/-! # A move on bytes makes only typed moves that add a key or a process, or none of them -/
noncomputable section
namespace Gyre.Party.Many
open Common Classical
open Gyre.Engine (Setup)
open Gyre.Keyed (Path)
open Gyre.Records.Typed.Linking (Adds)
variable {p : Setup} {κ : Fixed} {K : ℕ} {wide : Bool} {α β : Type} {ok : TMove p (primitives p κ K) → Prop}

variable (ok) in
/-- Each typed move of the code meets `ok`. -/
structure Ol (c : Tr p κ K α) : Prop where
  out : ∀ d, Path (fun x => ∀ mv, x = .inl (.inr mv) → ok mv) (fun _ _ => True) (fun _ => True) (c d)
namespace Ol
theorem pure (a : α) : Ol ok (Pure.pure a : Tr p κ K α) := ⟨fun _ => trivial⟩
theorem bind {c : Tr p κ K α} {f : α → Tr p κ K β} (h : Ol ok c) (hf : ∀ a, Ol ok (f a)) : Ol ok (c >>= f) :=
  ⟨fun d => (h.out d).bind fun r _ => (hf r.1).out r.2⟩
theorem map {c : Tr p κ K α} {f : α → β} (h : Ol ok c) : Ol ok (f <$> c) := by rw [← bind_pure_comp]; exact h.bind fun _ => pure _
theorem mapM {f : β → Tr p κ K α} {l : List β} (h : ∀ i, Ol ok (f i)) : Ol ok (l.mapM f) := by
  induction l with
  | nil => exact pure _
  | cons a l ih => rw [List.mapM_cons]; exact (h a).bind fun _ => ih.bind fun _ => pure _
theorem forIn {f : β → α → Tr p κ K (ForInStep α)} {l : List β} {a} (h : ∀ i a, Ol ok (f i a)) : Ol ok (forIn l a f) := by
  induction l generalizing a with
  | nil => exact pure _
  | cons b l ih => rw [List.forIn_cons]; exact (h ..).bind fun r => by cases r; exacts [pure _, ih]
theorem elim {c : Tr p κ K β} {f : α → Tr p κ K β} (x : Option α) (h : Ol ok c) (hf : ∀ a, Ol ok (f a)) : Ol ok (x.elim c f) := by
  cases x; exact h; exact hf _
theorem get : Ol ok (MonadState.get : Tr p κ K _) := ⟨fun _ => trivial⟩
theorem change (f : Desk p → Desk p) : Ol ok (modify f : Tr p κ K _) := ⟨fun _ => trivial⟩
theorem askT (x) : Ol ok (askT κ K x) := ⟨fun _ => ⟨fun _ e => (by cases e), fun _ _ => trivial⟩⟩
theorem moveT {mv} (h : ok mv) : Ol ok (moveT κ K mv) := ⟨fun _ => ⟨fun _ e => (by cases e; exact h), fun _ _ => trivial⟩⟩
theorem drawT [Fintype α] [Nonempty α] : Ol ok (drawT κ K : Tr p κ K α) := ⟨fun _ _ => trivial⟩
theorem hashB (x) : Ol ok (hashB κ K wide x) := by
  refine bind (by unfold fresh; split; exacts [⟨fun _ => ⟨fun _ e => (by cases e), fun _ _ => trivial⟩⟩, pure _]) fun _ => bind get fun _ => ?_
  split; · exact pure _
  split; exacts [map (askT _), pure _]
theorem dig (k b) : Ol ok (dig κ K wide k b) := map (hashB _)
theorem noteSig (k b) : Ol ok (noteSig κ K wide k b) := (dig ..).bind fun _ => (change _).bind fun _ => pure _
theorem noteKept (k b) : Ol ok (noteKept κ K wide k b) := (dig ..).bind fun _ => (change _).bind fun _ => pure _
theorem purposeT (c) : Ol ok (purposeT κ K wide c) := noteKept ..
theorem recordT (c) : Ol ok (recordT κ K wide c) := (purposeT _).bind fun _ => noteKept ..
theorem keyNameT (r t) : Ol ok (keyNameT κ K wide r t) := by unfold Many.keyNameT; first | exact dig .. | exact noteKept ..
theorem taskNameT (x) : Ol ok (taskNameT κ K wide x) := by
  unfold Many.taskNameT
  repeat' with_reducible first
    | exact pure _ | exact dig .. | exact noteKept .. | exact keyNameT .. | exact recordT _ | apply bind | apply map | apply elim | intro _
theorem validT (c) : Ol ok (validT κ K wide c) := (purposeT _).bind fun _ => bind (mapM fun _ => dig ..) fun _ => pure _
theorem taskT (x) : Ol ok (taskT κ K wide x) := (validT _).bind fun _ =>
  bind (elim _ (pure _) fun _ => (validT _).bind fun _ => (recordT _).bind fun _ => pure _) fun _ => pure _
theorem objectionsT (c w b i) : Ol ok (objectionsT κ K wide c w b i) := bind (mapM fun _ => dig ..) fun _ => pure _
theorem fitsT (B i l h q) : Ol ok (fitsT κ K wide B i l h q) := (dig ..).bind fun _ => pure _
theorem setShade (x) : Ol ok (setShade κ K x) := change _
theorem statementT (x r k b) : Ol ok (statementT κ K wide x r k b) := dig ..
theorem wellFormedT (x h b) : Ol ok (wellFormedT κ K wide x h b) := by
  unfold Many.wellFormedT
  repeat' first
    | with_reducible first | exact pure _ | exact dig .. | exact fitsT .. | apply bind | apply mapM | intro _
    | split | dsimp only
theorem tagsT (x r y τ) : Ol ok (tagsT κ K wide x r y τ) := by
  unfold Many.tagsT
  repeat' first
    | with_reducible first | exact pure _ | exact hashB _ | apply bind | apply map | apply mapM | intro _
    | split | dsimp only
theorem refresh (x r) : Ol (¬ Adds ·) (refresh (p := p) κ K x r) := (moveT id).bind fun _ => pure _
variable {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop}
theorem enterT (x last req n r) : Ol (¬ Adds ·) (enterT (p := p) κ K wide H E Ends x last req n r) := by
  induction n generalizing r with
  | zero => unfold Many.enterT; exact pure _
  | succ n ih =>
    unfold Many.enterT
    repeat' first
      | with_reducible first
        | exact pure _ | exact ih _ | exact dig .. | exact refresh .. | exact setShade _ | exact statementT ..
        | exact tagsT .. | exact keyNameT .. | exact noteSig .. | exact noteKept .. | apply bind | intro _
      | exact moveT id | split | dsimp only
theorem answerT (x b) : Ol (¬ Adds ·) (answerT (p := p) κ K wide x b) := by
  unfold Many.answerT
  repeat' first
    | with_reducible first | exact pure _ | exact get | exact objectionsT .. | apply bind | apply mapM | intro _
    | exact moveT id | split | dsimp only
theorem runT (x last r kind b) : Ol (¬ Adds ·) (runT (p := p) κ K wide H E Ends x last r kind b) := by
  unfold Many.runT
  repeat' first
    | with_reducible first
      | exact pure _ | exact answerT .. | exact dig .. | exact refresh .. | exact setShade _ | exact statementT ..
      | exact tagsT .. | exact enterT .. | exact noteSig .. | exact noteKept .. | exact get | apply bind | apply map | apply mapM | intro _
    | exact moveT id | split | dsimp only
theorem afterTest (x last t D req o) : Ol (¬ Adds ·) (afterTest (p := p) κ K wide H E Ends x last t D req o) := by
  unfold Many.afterTest
  repeat' first
    | with_reducible first
      | exact pure _ | exact get | exact setShade _ | exact noteSig .. | exact enterT .. | apply bind | apply map | apply mapM | intro _
    | split | dsimp only
theorem handleT (x last kind b) : Ol (¬ Adds ·) (handleT (p := p) κ K wide H E Ends x last kind b) := by
  unfold Many.handleT Many.batchT
  repeat' first
    | with_reducible first
      | exact pure _ | exact get | exact drawT | exact setShade _ | exact noteSig .. | exact change _ | exact objectionsT .. | exact taskNameT _
      | exact noteKept .. | exact dig .. | apply mapM | exact wellFormedT .. | exact afterTest .. | exact answerT .. | exact runT .. | apply bind | intro _
    | exact moveT id | split | dsimp only
theorem framesT (fuel n last b) : Ol (¬ Adds ·) (framesT (p := p) κ K wide H E Ends fuel n last b) := by
  induction fuel generalizing last b with
  | zero => unfold Many.framesT; exact pure _
  | succ fuel ih =>
    cases b with
    | nil => unfold Many.framesT; exact pure _
    | cons a b =>
      unfold Many.framesT attestT
      repeat' first
        | with_reducible first
          | exact pure _ | exact get | exact ih .. | exact handleT .. | exact change _ | exact noteSig .. | apply bind | intro _
        | exact moveT id | split | dsimp only
theorem answerB (keys x) : Ol (¬ Adds ·) (answerB (p := p) κ K wide H E Ends keys x) ∨ Ol Adds (answerB (p := p) κ K wide H E Ends keys x) := by
  cases x
  case' link => right
  case' join => right
  case' hash => left
  case' deliver => left
  case' approve => left
  case' endorse => left
  case' receive => left
  case' erase => left
  all_goals simp only [Many.answerB, deliverT]
  all_goals repeat' first
    | with_reducible first
      | exact pure _ | exact get | exact hashB _ | exact dig .. | exact framesT .. | exact drawT | exact noteSig .. | exact change _
      | exact setShade _ | exact purposeT _ | exact recordT _ | exact validT _ | exact taskNameT _ | exact taskT _ | exact keyNameT .. | apply bind
      | exact noteKept .. | apply elim | apply forIn | apply map | apply mapM | intro _
    | exact moveT id | exact moveT trivial | split | dsimp only
theorem answerM (keys x) : Ol (¬ Adds ·) (answerM (p := p) κ K wide H E Ends keys x) ∨ Ol Adds (answerM (p := p) κ K wide H E Ends keys x) :=
  (answerB keys x).imp (fun h => get.bind fun _ => (change _).bind fun _ => h.bind fun _ => (change _).bind fun _ => pure _)
    fun h => get.bind fun _ => (change _).bind fun _ => h.bind fun _ => (change _).bind fun _ => pure _
end Ol
end Gyre.Party.Many
