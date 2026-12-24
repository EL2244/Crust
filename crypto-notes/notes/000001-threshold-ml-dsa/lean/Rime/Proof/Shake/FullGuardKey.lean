import Rime.Proof.Shake.FullGuardBase
open Rime.Model
noncomputable section
namespace Rime.Shake.Guarding
open Classical Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {α β ι : Type} {D : Bytes → Prop} {hd : Bytes}
def goodO (D : Bytes → Prop) : Ora T → Prop | .f y => ¬ D y | _ => True
def rareO (hd : Bytes) : (z : Ora T) → z.Ans → Prop | .f _, o => take 64 o = hd | _, _ => False
abbrev Good (D : Bytes → Prop) (hd : Bytes) (P : α → Prop) (p : X T α) : Prop := Fine (goodO D) (rareO hd) P p
def Quiet (D : Bytes → Prop) (hd : Bytes) (p : Y T α) : Prop := Good D hd (fun _ => True) p.run
theorem Quiet.pure (a : α) : Quiet D hd (Pure.pure a : Y T α) := trivial
theorem Quiet.fail : Quiet D hd (failure : Y T α) := trivial
theorem Quiet.bind {p : Y T α} {f : α → Y T β} (h : Quiet D hd p) (h' : ∀ a, Quiet D hd (f a)) : Quiet D hd (p >>= f) :=
  Fine.bind (p := p.run) h fun | some a, _ => h' a | none, _ => trivial
theorem Quiet.ite {b : Prop} {d : Decidable b} {p q : Y T α} (h : Quiet D hd p) (h' : Quiet D hd q) : Quiet D hd (@_root_.ite _ b d p q) := by
  split_ifs; exacts [h, h']
theorem Quiet.elim {o : Option β} {p : Y T α} {f : β → Y T α} (h : Quiet D hd p) (h' : ∀ a, Quiet D hd (f a)) :
    Quiet D hd (o.elim p f) := by cases o; exacts [h, h' _]
theorem Quiet.mapM {l : List ι} {f : ι → Y T α} (h : ∀ i, Quiet D hd (f i)) : Quiet D hd (l.mapM f) := by
  induction l with
  | nil => exact .pure _
  | cons i l ih => rw [List.mapM_cons]; exact (h i).bind fun _ => ih.bind fun _ => .pure _
theorem Quiet.all {l : List ι} {f : ι → Y T Unit} (h : ∀ i, Quiet D hd (f i)) : Quiet D hd (_root_.Rime.all l f) := by
  induction l with
  | nil => exact .pure _
  | cons i l ih => exact (h i).bind fun _ => ih
theorem Quiet.map {p : Y T α} {f : α → β} (h : Quiet D hd p) : Quiet D hd (f <$> p) := Quiet.bind h fun _ => trivial
theorem Quiet.discard {p : Y T α} (h : Quiet D hd p) : Quiet D hd (Functor.discard p) := Quiet.bind h fun _ => trivial
theorem quiet_H (x : Point G) : Quiet D hd (H (T := T) x) := And.intro trivial fun _ => .inr trivial
theorem quiet_expand (x : Key) : Quiet D hd (expandA (T := T) x) := And.intro trivial fun _ => .inr trivial
theorem quiet_sample (q : PMF α) : Quiet D hd (OptionT.lift (sample q) : Y T α) := fun _ => trivial
theorem quiet_test (p : Prop) : Quiet D hd (test (T := T) p) := by unfold test; split_ifs <;> trivial
theorem quiet_need (o : Option α) : Quiet D hd (need (T := T) o) := trivial
theorem quiet_tries (key sid) (C : PieceSet G) (l) : Quiet D hd (pieceTries (T := T) key sid C l) := by
  induction l with
  | nil => exact .fail
  | cons r l ih =>
    unfold pieceTries
    with_reducible refine Quiet.bind (quiet_H _) fun _ => Quiet.bind (quiet_need _) fun _ => Quiet.ite (Quiet.pure _) ih
theorem quiet_piece (seed sid) (C : PieceSet G) : Quiet D hd (piece (T := T) seed sid C) := Quiet.bind (quiet_H _) fun _ => quiet_tries ..
theorem quiet_keyId (K sid) (i j : Party G) : Quiet D hd (keyId (T := T) K sid i j) := Quiet.bind (quiet_H _) fun _ => .pure _
theorem quiet_payload (rs) (i j : Party G) : Quiet D hd (dealSeeds (T := T) rs i j) := Quiet.mapM fun _ => quiet_H _
theorem quiet_view (V k) (es : Party G → Entry G) : Quiet D hd (view (T := T) V k es) :=
  Quiet.bind (Quiet.mapM fun _ => quiet_H _) fun _ => quiet_H _
theorem quiet_load (P : Public G) (i x) : Quiet D hd (load (T := T) P i x) := by
  unfold load
  repeat' first
    | with_reducible first
      | exact Quiet.pure _ | exact Quiet.fail | exact quiet_H _ | exact quiet_expand _ | exact quiet_test _ | exact quiet_need _
      | exact quiet_piece .. | exact quiet_keyId .. | exact quiet_payload .. | exact quiet_view .. | exact quiet_sample _
      | apply Quiet.bind | apply Quiet.ite | apply Quiet.mapM | apply Quiet.all | apply Quiet.discard | apply Quiet.map | apply Quiet.elim
      | intro _
    | split | dsimp only
theorem quiet_check (p : Description G) (r) : Quiet D hd (check (T := T) p r) := by
  unfold check
  repeat' first
    | with_reducible first
      | exact Quiet.pure _ | exact Quiet.fail | exact quiet_H _ | exact quiet_expand _ | exact quiet_test _ | exact quiet_need _
      | exact quiet_piece .. | exact quiet_keyId .. | exact quiet_payload .. | exact quiet_view .. | exact quiet_sample _
      | apply Quiet.bind | apply Quiet.ite | apply Quiet.mapM | apply Quiet.all | apply Quiet.discard | apply Quiet.map | apply Quiet.elim
      | intro _
    | split | dsimp only
theorem quiet_unbox (seed gid i b) : Quiet D hd (unbox (T := T) seed gid i b) :=
  Quiet.bind (quiet_H _) fun _ => .bind (quiet_H _) fun _ => .bind (quiet_test _) fun _ => .pure _
theorem quiet_recover (p : Description G) (seed i r) : Quiet D hd (recover (T := T) p seed i r) :=
  Quiet.bind (quiet_check ..) fun _ => .bind (quiet_unbox ..) fun _ => .bind (quiet_load ..) fun _ => .pure _
variable {ρ : Row} {W : World ρ.n} (x : Tests) (p : Description (setting ρ W)) (seed : Key) (i : Party (setting ρ W))
theorem quiet_sign (c m rnd) : Quiet D hd (Model.identitySign (W := W) seed c m rnd) := Quiet.bind (quiet_H _) fun _ => quiet_need _
theorem quiet_round1 : Quiet D hd (round1 p seed i) := by
  unfold round1
  repeat' first
    | with_reducible first
      | exact Quiet.pure _ | exact Quiet.fail | exact quiet_H _ | exact quiet_expand _ | exact quiet_test _ | exact quiet_need _
      | exact quiet_piece .. | exact quiet_keyId .. | exact quiet_payload .. | exact quiet_view .. | exact quiet_sample _
      | exact quiet_sign .. | exact quiet_load .. | exact quiet_unbox ..
      | apply Quiet.bind | apply Quiet.ite | apply Quiet.mapM | apply Quiet.all | apply Quiet.discard | apply Quiet.map | apply Quiet.elim
      | intro _
    | split | dsimp only
theorem quiet_round (a r) : Quiet D hd (Model.round x p seed i a r) := by
  cases a <;> cases r <;> (try exact Quiet.fail) <;> simp only [Model.round]
  repeat' first
    | with_reducible first
      | exact Quiet.pure _ | exact Quiet.fail | exact quiet_H _ | exact quiet_expand _ | exact quiet_test _ | exact quiet_need _
      | exact quiet_piece .. | exact quiet_keyId .. | exact quiet_payload .. | exact quiet_view .. | exact quiet_sample _
      | exact quiet_sign .. | exact quiet_load .. | exact quiet_unbox ..
      | apply Quiet.bind | apply Quiet.ite | apply Quiet.mapM | apply Quiet.all | apply Quiet.discard | apply Quiet.map | apply Quiet.elim
      | intro _
    | split | dsimp only
end Rime.Shake.Guarding
