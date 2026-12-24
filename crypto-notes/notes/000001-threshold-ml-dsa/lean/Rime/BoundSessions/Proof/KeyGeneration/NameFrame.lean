import Rime.BoundSessions.Proof.KeyGeneration.Box
import Rime.Proof.KeyGeneration.NameTool
open Common.Hop
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Box' leaves_fmap leaves_mono)
end Rime.BoundSessions.Keygen
noncomputable section
namespace Rime.BoundSessions.Keygen.NP
open Classical Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {α β : Type}
def Ends' (P : α → Prop) (p : Act T α) : Prop := Leaves (fun o => ∀ y ∈ o, P y) p.run
theorem ends_bind {P : β → Prop} {p : Act T α} {f : α → Act T β} (h : ∀ a, Ends' P (f a)) : Ends' P (p >>= f) :=
  leaves_bind (leaves_true p.run) fun o _ => by
    cases o with
    | none => exact fun _ h => nomatch h
    | some a => exact h a
theorem ends_pure {P : α → Prop} {a : α} (h : P a) : Ends' P (pure a : Act T α) := fun _ e => by cases e; exact h
theorem ends_map {P : β → Prop} {p : Act T α} {f : α → β} (h : ∀ a, P (f a)) : Ends' P (f <$> p) := by
  rw [← bind_pure_comp]; exact ends_bind fun a => ends_pure (h a)
theorem ends_fail {P : α → Prop} : Ends' P (failure : Act T α) := fun _ h => nomatch h
theorem ends_fail_bind {P : β → Prop} {f : α → Act T β} : Ends' P (failure >>= f) := fun _ h => nomatch h
variable (C' : PieceSet G) (ld : Party G) (lv : ℕ) (s : Box' T)
theorem act_toss (x : Op T) (h : ∀ V c d, x ≠ .toss V c d) : Ends' (fun y => y.2.toss = s.toss) (act C' ld lv s x) := by
  cases x with
  | toss V c d => exact (h _ _ _ rfl).elim
  | _ =>
    (try simp only [act, LawfulMonad.bind_assoc, pure_bind, bind_map_left]); repeat' (first
      | exact ends_fail | exact ends_fail_bind | (apply ends_pure; exact rfl) | (apply ends_map; exact fun _ => rfl)
      | (apply ends_map; intro _; dsimp only; split <;> rfl) | (apply ends_bind; intro _) | split)
theorem act_sent (x : Op T) (h : ∀ a j V r, x ≠ .send a j V r) : Ends' (fun y => y.2.sent = s.sent) (act C' ld lv s x) := by
  cases x with
  | send a j V r => exact (h _ _ _ _ rfl).elim
  | _ =>
    (try simp only [act, LawfulMonad.bind_assoc, pure_bind, bind_map_left]); repeat' (first
      | exact ends_fail | exact ends_fail_bind | (apply ends_pure; exact rfl) | (apply ends_map; exact fun _ => rfl)
      | (apply ends_map; intro _; dsimp only; split <;> rfl) | (apply ends_bind; intro _) | split)
theorem answer_pub (z : Ora T) : answer C' ld lv (.pub z) s = (·, s) <$> ask C' ld lv s z := rfl
def wrapOp : (x : Op T) → x.isOra = false → Option x.Value → x.Reply
  | .pub _, h => nomatch h
  | .own .., _ | .make .., _ | .watch _, _ | .draw .., _ | .deal .., _ | .dealt .., _ | .ek .., _ | .dec .., _ | .coinDig, _
  | .star _, _ | .toss .., _ | .seen _, _ | .send .., _ | .take .., _ | .kid _, _ | .ids .., _ | .vs _, _ | .guessKid .., _
  | .tries, _ | .image .., _ | .guessSi _, _ | .showSi _, _ | .opened _, _ | .load .., _ | .close .., _ | .name .., _
  | .request .., _ | .quit, _ | .lock .., _ => id
theorem answer_refuse (x : Op T) (h : x.isOra = false) :
    answer C' ld lv x s = (fun r => (wrapOp x h r.1, r.2)) <$> refuse C' ld lv s x := by
  cases x with
  | pub z => exact nomatch h
  | _ => exact (id_map _).symm
theorem answer_leaves {P : Box' T → Prop} (x : Op T) (h : Ends' (fun y => P y.2) (act C' ld lv s x)) (h₀ : P s)
    (h₁ : P { s with lost := true }) : Leaves (fun r => P r.2) (answer C' ld lv x s) := by
  cases e : x.isOra
  · rw [answer_refuse _ _ _ _ _ e]; refine leaves_fmap ?_; unfold refuse; split
    · exact h₀
    · exact leaves_fmap (leaves_mono h fun o ho => by cases o with | none => exact h₁ | some y => exact ho y rfl)
  · cases x with
    | pub z => exact leaves_map _ fun _ => h₀
    | _ => exact nomatch e
end Rime.BoundSessions.Keygen.NP
