import Common.Hops.Proof.Eval
import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Common.Tools.Prog
import Rime.Model.Protocol
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
import Rime.Proof.Oracle.Lifted.Base
import Shared.Circuit.Base1
import Shared.Shell.Base
import Shared.Shell.Base.Via
open Common
noncomputable section
namespace Rime.Shake
open Classical Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {Z α β ι : Type} {V : Z → Type}
abbrev Free : Point G → Prop | .description _ => False | .other _ => False | _ => True
variable (r r' : (z : Ora T) → Prog Z V z.Ans)
structure Agree : Prop where
  (h : ∀ x, Free x → r (.h x) = r' (.h x)) (a : ∀ x, r (.a x) = r' (.a x)) (s : ∀ x, r (.s x) = r' (.s x)) (f : ∀ x, r (.f x) = r' (.f x))
structure Twins (p q : Description G) : Prop extends Agree r r' where
  params : r (.h (.description p)) = r' (.h (.description q))
  verify : ∀ j, G.W.identity.verify (p.keys j) = G.W.identity.verify (q.keys j)
def Tw (u u' : Y T α) : Prop := u.run.via r = u'.run.via r'
variable {r r'}
theorem Tw.pure (a : α) : Tw r r' (Pure.pure a) (Pure.pure a) := rfl
theorem Tw.fail : Tw r r' (failure : Y T α) failure := rfl
theorem Tw.bind {u u' : Y T α} {f f' : α → Y T β} (h : Tw r r' u u') (h' : ∀ a, Tw r r' (f a) (f' a)) :
    Tw r r' (u >>= f) (u' >>= f') := by
  refine (via_bind r u.run _).trans (Eq.trans ?_ (via_bind r' u'.run _).symm)
  rw [show u.run.via r = u'.run.via r' from h]
  exact congrArg _ (funext fun | some a => h' a | none => rfl)
theorem Tw.ite {c : Prop} {d : Decidable c} {u u' v v' : Y T α} (h : Tw r r' u u') (h' : Tw r r' v v') :
    Tw r r' (@_root_.ite _ c d u v) (@_root_.ite _ c d u' v') := by split_ifs; exacts [h, h']
theorem Tw.elim {o : Option β} {u u' : Y T α} {f f' : β → Y T α} (h : Tw r r' u u') (h' : ∀ a, Tw r r' (f a) (f' a)) :
    Tw r r' (o.elim u f) (o.elim u' f') := by cases o; exacts [h, h' _]
theorem Tw.mapM {l : List ι} {f f' : ι → Y T α} (h : ∀ i, Tw r r' (f i) (f' i)) : Tw r r' (l.mapM f) (l.mapM f') := by
  induction l with
  | nil => exact .pure _
  | cons i l ih => rw [List.mapM_cons, List.mapM_cons]; exact (h i).bind fun _ => ih.bind fun _ => .pure _
theorem Tw.all {l : List ι} {f f' : ι → Y T Unit} (h : ∀ i, Tw r r' (f i) (f' i)) : Tw r r' (Rime.all l f) (Rime.all l f') := by
  unfold Rime.all
  induction l with
  | nil => exact .pure _
  | cons i l ih => exact (h i).bind fun _ => ih
theorem Tw.map {u u' : Y T α} {f : α → β} (h : Tw r r' u u') : Tw r r' (f <$> u) (f <$> u') := h.bind fun _ => .pure _
theorem Tw.discard {u u' : Y T α} (h : Tw r r' u u') : Tw r r' (Functor.discard u) (Functor.discard u') := h.bind fun _ => .pure _
theorem Tw.lift {u u' : X T α} (h : u.via r = u'.via r') : Tw r r' (OptionT.lift u) (OptionT.lift u') :=
  (via_bind r u _).trans (Eq.trans (by rw [h]; rfl) (via_bind r' u' _).symm)
theorem Tw.sample (q : PMF α) : Tw r r' (OptionT.lift (Common.sample q)) (OptionT.lift (Common.sample q)) := .lift rfl
theorem Tw.test (c : Prop) : Tw r r' (Rime.test c) (Rime.test c) := by unfold Rime.test; exact .ite (.pure _) .fail
theorem Tw.need (o : Option α) : Tw r r' (Rime.need o) (Rime.need o) := rfl
theorem Twins.pid {p q : Description G} (h : Twins r r' p q) : Tw r r' (H (.description p)) (H (.description q)) :=
  .lift ((via_call ..).trans (h.params.trans (via_call ..).symm))
namespace Agree
variable (h : Agree r r')
include h
theorem H (x : Point G) (e : Free x) : Tw r r' (Rime.H x) (Rime.H x) := .lift ((via_call ..).trans ((h.h x e).trans (via_call ..).symm))
theorem expand (x : Key) : Tw r r' (expandA x) (expandA x) := .lift ((via_call ..).trans ((h.a x).trans (via_call ..).symm))
theorem tries (key sid) (C : PieceSet G) (l) : Tw r r' (pieceTries key sid C l) (pieceTries key sid C l) := by
  induction l with
  | nil => exact .fail
  | cons x l ih => unfold pieceTries; exact (h.H _ trivial).bind fun _ => .bind (.need _) fun _ => .ite (.pure _) ih
theorem piece (seed sid) (C : PieceSet G) : Tw r r' (Rime.piece seed sid C) (Rime.piece seed sid C) := (h.H _ trivial).bind fun _ => h.tries ..
theorem keyId (K sid) (i j : Party G) : Tw r r' (Rime.keyId K sid i j) (Rime.keyId K sid i j) := (h.H _ trivial).bind fun _ => .pure _
theorem payload (rs) (i j : Party G) : Tw r r' (dealSeeds rs i j) (dealSeeds rs i j) := .mapM fun _ => h.H _ trivial
theorem view (v k) (es : Party G → Entry G) : Tw r r' (Rime.view v k es) (Rime.view v k es) :=
  .bind (.mapM fun _ => h.H _ trivial) fun _ => h.H _ trivial
theorem unbox (seed gid i b) : Tw r r' (Rime.unbox seed gid i b) (Rime.unbox seed gid i b) :=
  (h.H _ trivial).bind fun _ => (h.H _ trivial).bind fun _ => .bind (.test _) fun _ => .pure _
theorem load (P : Public G) (i x) : Tw r r' (Rime.load P i x) (Rime.load P i x) := by
  unfold Rime.load
  repeat' first
    | with_reducible first
      | exact .pure _ | exact .fail | exact h.H _ trivial | exact h.expand _ | exact .test _ | exact .need _ | exact .sample _
      | exact h.piece .. | exact h.keyId .. | exact h.payload .. | exact h.view ..
      | apply Tw.bind | apply Tw.ite | apply Tw.mapM | apply Tw.all | apply Tw.discard | apply Tw.map | apply Tw.elim | intro _
    | split | dsimp only
theorem held (a : Held G) (x : Ask G T.P) : (a.answer x).via r = (a.answer x).via r' := by
  cases x
  exacts [(via_call ..).trans ((h.s _).trans (via_call ..).symm), (via_call ..).trans ((h.f _).trans (via_call ..).symm), rfl, rfl]
theorem under (a : Held G) (u : Prog (Ask G T.P) (Ask.Reply T.A) α) : (u.via a.answer).via r = (u.via a.answer).via r' := by
  rw [via_via, via_via, funext (h.held a)]
theorem pointOf (k msg y) : (Rime.pointOf (fun y => call (Ora.f y)) k msg y).via r = (Rime.pointOf (fun y => call (Ora.f y)) k msg y).via r' := by
  unfold Rime.pointOf
  cases Strong.sigDecode y with
  | none => rfl
  | some s => simp only [Option.elim, verify, recompute, digest, via_bind, via_pure, via_call, h.f]
end Agree
namespace Twins
variable {p q : Description G} (h : Twins r r' p q)
include h
theorem check (x) : Tw r r' (Rime.check p x) (Rime.check q x) := by
  simp only [Rime.check, h.verify]
  repeat' first
    | with_reducible first
      | exact .pure _ | exact .fail | exact h.pid | exact h.H _ trivial | exact h.expand _ | exact .test _ | exact .need _ | exact .sample _
      | exact h.piece .. | exact h.keyId .. | exact h.payload .. | exact h.view .. | exact h.load .. | exact h.unbox ..
      | apply Tw.bind | apply Tw.ite | apply Tw.mapM | apply Tw.all | apply Tw.discard | apply Tw.map | apply Tw.elim | intro _
    | split | dsimp only
theorem recover (seed i x) : Tw r r' (Rime.recover p seed i x) (Rime.recover q seed i x) :=
  (h.check x).bind fun _ => (h.unbox ..).bind fun _ => (h.load ..).bind fun _ => .pure _
theorem unboxed (seed i x) : Tw r r' (Rime.unboxed p seed i x) (Rime.unboxed q seed i x) := (h.check x).bind fun _ => h.unbox ..
end Twins
end Rime.Shake
