import Common.Hops.Proof.LawVia
import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Rime.Mldsa87.Proof.Game.Down
import Rime.Proof.Oracle.Lifted.Base
import Shared.Circuit.Base1
import Shared.Shell.Base
import Shared.Shell.Base.Via
open Common.Hop Rime.Mldsa87.MaskedForm.Masked
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Model.Moves
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {ρ : Row} {W : World ρ.n} {α β : Type} (h : Fin ρ.n)

def mvParams (p : Description (setting ρ W)) : Description (setting ρ (counting W h)) := ⟨p.name, p.keys⟩
def mvSecond (e : SecondEntry (setting ρ W)) : SecondEntry (setting ρ (counting W h)) := ⟨e.ek, e.coin⟩
def mvEntry : Entry (setting ρ W) → Entry (setting ρ (counting W h))
  | .one e => .one e | .two e => .two (mvSecond h e) | .three e => .three (moveThird h e) | .four s => .four s
def mvPublic (P : Public (setting ρ W)) : Public (setting ρ (counting W h)) := ⟨P.rho, P.sid, P.ids, P.img⟩
def mvName : DrawName (setting ρ W) → DrawName (setting ρ (counting W h))
  | .nonce => .nonce | .role => .role | .kem => .kem | .sig => .sig | .m j ek => .m j ek
def mvDeal : Deal (setting ρ W) → Deal (setting ρ (counting W h))
  | .coin => .coin | .root => .root | .seed C => .seed C | .opening V => .opening V
def mvPt : Point (setting ρ W) → Point (setting ρ (counting W h))
  | .identity s => .identity s | .description p => .description (mvParams h p) | .other x => .other x | .run s V r => .run s V r
  | .draw s V x => .draw s V (mvName h x) | .entry e => .entry (mvEntry h e) | .round V k j e => .round V k j e
  | .view V k es c => .view V k es c | .pair k V i j c => .pair k V i j c | .pad p => .pad p | .tag p x => .tag p x
  | .give p => .give p | .group a b c => .group a b c | .publicValues P => .publicValues (mvPublic h P) | .mac s g i y => .mac s g i y
  | .box s m => .box s m | .certify g j b => .certify g j b | .id s => .id s | .piece s C r => .piece s C r
  | .pieceKey s d C => .pieceKey s d C | .dealDraw r x => .dealDraw r (mvDeal h x) | .rootKey r => .rootKey r
  | .coin p i c => .coin p i c | .dealDigest p i j y => .dealDigest p i j y | .rho V c => .rho V c | .pairKey p => .pairKey p
  | .image V i s => .image V i s
def mvTag : Masked.Point ρ W → Masked.Point ρ (counting W h)
  | .handle r => .handle r | .token g i u s => .token g i u s | .nonce t k => .nonce t k | .coin t x k => .coin t x k
  | .mask x k => .mask x k | .commit g i s => .commit g i s | .session g m S c s => .session g m S c s | .challenges c d => .challenges c d
def mvOra : Ora (signer ρ W) → Ora (signer ρ (counting W h))
  | .h x => .h (mvPt h x) | .a r => .a r | .s x => .s (mvTag h x) | .f y => .f y
def backPt : (x : Point (setting ρ W)) → (mvPt h x).Ans → x.Ans
  | .draw _ _ .nonce, a | .draw _ _ .role, a | .draw _ _ .kem, a | .draw _ _ .sig, a | .draw _ _ (.m ..), a
  | .dealDraw _ .coin, a | .dealDraw _ .root, a | .dealDraw _ (.seed _), a | .dealDraw _ (.opening _), a
  | .identity _, a | .pieceKey .., a | .pairKey _, a | .box .., a | .description _, a | .other _, a | .run .., a | .entry _, a
  | .round .., a | .view .., a | .pair .., a | .tag .., a | .give _, a | .group .., a | .publicValues _, a | .mac .., a
  | .certify .., a | .id _, a | .piece .., a | .coin .., a | .dealDigest .., a | .pad _, a | .rootKey _, a | .rho .., a
  | .image .., a => a
def backTag : (x : Masked.Point ρ W) → (mvTag h x).Ans → x.Ans
  | .handle _, a | .token .., a | .nonce .., a | .coin .., a | .mask .., a | .commit .., a | .session .., a | .challenges .., a => a
def backOra : (z : Ora (signer ρ W)) → (mvOra h z).Ans → z.Ans
  | .h x, a => backPt h x a | .a _, a => a | .s x, a => backTag h x a | .f _, a => a
def ren (z : Ora (signer ρ W)) : X (signer ρ (counting W h)) z.Ans := .ask (mvOra h z) fun a => .ret (backOra h z a)

def mvSent : Message ρ W → Message ρ (counting W h)
  | .one e => .one e | .two e => .two (mvSecond h e.1, e.2) | .three e l => .three (moveThird h e) l | .four op => .four op
  | .certification vw pub s => .certification vw (mvPublic h pub) s
theorem back_mvSent (m : Message ρ W) : backSent h (mvSent h m) = m := by cases m <;> rfl
def mvInst : Run (setting ρ W) → Run (setting ρ (counting W h))
  | .one a b m => .one a b m
  | .two a b c e m => .two a b c e (mvSecond h m.1, m.2)
  | .three a b c d e r s p m => .three a b c d e r s p (moveThird h m)
  | .four a b c d r s e p g m => .four a b c d r s (fun j => moveThird h (e j)) p g m
def mvGroup (g : Group (setting ρ W)) : Group (setting ρ (counting W h)) := ⟨g.gid, g.rho, g.A, g.img, g.vs⟩
def mvShare (a : Share (setting ρ W)) : Share (setting ρ (counting W h)) := ⟨a.i, a.ks, a.E⟩
def mvHeld (a : Held (setting ρ W)) : Held (setting ρ (counting W h)) := ⟨mvShare h a.toShare, a.rootKey, a.pairKeys⟩
def mvNote : Note (setting ρ W) → Note (setting ρ (counting W h))
  | .offer => .offer | .commit => .commit | .bind S c m => .bind S c m | .answer c p => .answer c p
def mvContent (c : Session ρ W) : Session ρ (counting W h) := ⟨c.S, c.mu, c.ssid, c.commits, c.sum⟩
def mvStore (s : Store ρ W) : Store ρ (counting W h) :=
  ⟨s.offered, s.committed, fun u => (s.revealed u).map fun y => (y.1, mvContent h y.2)⟩
def mvLog (l : Log ρ W) : Log ρ (counting W h) := l.map fun y => (y.1, y.2.1, mvNote h y.2.2)
def mvState (s : State ρ W) : State ρ (counting W h) :=
  ⟨s.seed, s.vk, s.description.map (mvParams h), s.runs.map fun y => (y.1, y.2.map (mvInst h)),
    s.processes.map fun y => (mvGroup h y.1, mvHeld h y.2), fun m => mvStore h (s.kept m), mvLog h s.log⟩
def mvOut (f : Output ρ W) : Output ρ (counting W h) := ⟨moveRec h f.recoveryData, f.ctx, f.msg, f.sig⟩

def core (weak : Bool) (f : Output ρ W) (s : State ρ W) : X (signer ρ W) Prop :=
  s.description.elim (pure False) fun p => do
    (← (check p f.recoveryData).run).elim (pure False) fun g => do
      let l := under (G := setting ρ W) s.log g.gid; let msg := format f.ctx f.msg
      let a ← pointOf (fun y => call (Ora.f y)) g.pk msg f.sig
      pure (f.ctx.length < 256 ∧ ∃ y ∈ a, if weak then ∀ j S con, (j, .bind S con msg) ∉ l else ¬ Released l y)
def Agrees (W : World ρ.n) (h : Fin ρ.n) : Prop :=
  (setup (W := counting W h) = (fun r => (r.1, mvState h r.2)) <$> (setup (W := W)).via (ren h)) ∧
  (∀ x (y : Move ρ W) s, (fun r => (backReply h y r.1, r.2)) <$> answer x (moveMove h y) (mvState h s) =
    (fun r => (r.1, mvState h r.2)) <$> (answer x y s).via (ren h)) ∧
  ∀ weak (f : Output ρ W) s, core weak (mvOut h f) (mvState h s) = (core weak f s).via (ren h)

section
variable {Q Q' Q'' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} (g : (x : Q) → Prog Q' R' (R x))
theorem via_via (p : Prog Q R β) (g' : (z : Q') → Prog Q'' R'' (R' z)) : (p.via g).via g' = p.via fun z => (g z).via g' := by
  induction p with
  | ret b => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask z k ih => exact (Hop.via_bind g' (g z) _).trans (congrArg _ (funext ih))
theorem via_each {n : ℕ} (p : Fin n → Prog Q R β) : (each n p).via g = each n fun i => (p i).via g := by
  induction n with
  | zero => rfl
  | succ n ih => exact (Hop.via_bind ..).trans (congrArg _ (funext fun _ => (Hop.via_bind ..).trans (congrArg (· >>= _) (ih _))))
theorem via_sample (p : PMF β) : (sample p : Prog Q R β).via g = sample p := rfl
theorem via_ite (c : Prop) [Decidable c] (p q : Prog Q R β) : (if c then p else q).via g = if c then p.via g else q.via g := by
  split <;> rfl
theorem via_elim (o : Option α) (p : Prog Q R β) (f : α → Prog Q R β) :
    (o.elim p f).via g = o.elim (p.via g) fun a => (f a).via g := by cases o <;> rfl
end
end Rime.Mldsa87.MaskedForm.Model.Moves
