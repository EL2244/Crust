import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Rime.Estimates.Repair.Proof.Forgery.Down
import Rime.Proof.Oracle.Lifted.Base
import Shared.Circuit.Base1
import Shared.Shell.Base
import Shared.Shell.Base.Via
open Rime.Estimates.Masked
noncomputable section
namespace Rime.Estimates.Repair.Model.Shift
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {ρ : Row} {W : World ρ.n} (h : Fin ρ.n)

def mvParams (p : Description (setting ρ W)) : Description (setting ρ (counting W h)) := ⟨p.name, p.keys⟩
def mvSecond (e : SecondEntry (setting ρ W)) : SecondEntry (setting ρ (counting W h)) := ⟨e.ek, e.coin⟩
def mvEntry : Entry (setting ρ W) → Entry (setting ρ (counting W h))
  | .one e => .one e | .two e => .two (mvSecond h e) | .third e => .third (moveThird h e) | .four s => .four s
theorem mvEntry_three (e : ThirdEntry (setting ρ W)) : mvEntry h (Entry.three e) = Entry.three (moveThird h e) := by
  unfold Entry.three
  by_cases a : e.images = none ∧ e.pairIds = [] ∧ e.tags = []
  · rw [if_pos a, if_pos (show (moveThird h e).images = none ∧ (moveThird h e).pairIds = [] ∧ (moveThird h e).tags = [] from a)]; rfl
  rw [if_neg a, if_neg (show ¬ ((moveThird h e).images = none ∧ (moveThird h e).pairIds = [] ∧ (moveThird h e).tags = []) from a)]
  by_cases b : e.images = none ∧ e.pairIds = [] ∧ 2 ≤ e.tags.length
  · rw [if_pos b, if_pos (show (moveThird h e).images = none ∧ (moveThird h e).pairIds = [] ∧ 2 ≤ (moveThird h e).tags.length from b)]; rfl
  rw [if_neg b, if_neg (show ¬ ((moveThird h e).images = none ∧ (moveThird h e).pairIds = [] ∧ 2 ≤ (moveThird h e).tags.length) from b)]
  rfl
def mvPublic (P : Public (setting ρ W)) : Public (setting ρ (counting W h)) := ⟨P.rho, P.sid, P.ids, P.img⟩
def mvName : DrawName (setting ρ W) → DrawName (setting ρ (counting W h))
  | .nonce => .nonce | .role => .role | .kem => .kem | .sig => .sig | .m j ek => .m j ek
def mvDeal : Deal (setting ρ W) → Deal (setting ρ (counting W h))
  | .coin => .coin | .root => .root | .seed C => .seed C | .opening V => .opening V
def mvMend : Mend (setting ρ W) → Mend (setting ρ (counting W h)) | .kem p => .kem p | .coin i p ek => .coin i p ek
def mvPt : Point (setting ρ W) → Point (setting ρ (counting W h))
  | .identity s => .identity s | .description p => .description (mvParams h p) | .other x => .other x | .run s V r => .run s V r
  | .draw s V x => .draw s V (mvName h x) | .entry e => .entry (mvEntry h e) | .round V k j e => .round V k j e
  | .view V k es c => .view V k es c | .pair k V i j c => .pair k V i j c | .pad p => .pad p | .tag p x => .tag p x
  | .give p => .give p | .group a b c => .group a b c | .publicValues P => .publicValues (mvPublic h P) | .mac s g i y => .mac s g i y
  | .box s m => .box s m | .certify g j b => .certify g j b | .piece s C r => .piece s C r
  | .pieceKey s d C => .pieceKey s d C | .dealDraw r x => .dealDraw r (mvDeal h x)
  | .coin p i c => .coin p i c | .dealDigest p i j y => .dealDigest p i j y | .rho V c => .rho V c
  | .image V i s => .image V i s | .partyKey s P l => .partyKey s P l | .mend s g x => .mend s g (mvMend h x)
  | .wrap k g i p c => .wrap k g i p c
def mvTag : Masked.Point ρ W → Masked.Point ρ (counting W h)
  | .handle r => .handle r | .token g i u s => .token g i u s | .nonce t k => .nonce t k | .coin t x k => .coin t x k
  | .mask x k => .mask x k | .commit g i s => .commit g i s | .session g m S c s => .session g m S c s | .challenges c d => .challenges c d | .estimate g => .estimate g
def mvOra : Ora (signer ρ W) → Ora (signer ρ (counting W h))
  | .h x => .h (mvPt h x) | .a r => .a r | .s x => .s (mvTag h x) | .f y => .f y
def backPt : (x : Point (setting ρ W)) → (mvPt h x).Ans → x.Ans
  | .draw _ _ .nonce, a | .draw _ _ .role, a | .draw _ _ .kem, a | .draw _ _ .sig, a | .draw _ _ (.m ..), a
  | .dealDraw _ .coin, a | .dealDraw _ .root, a | .dealDraw _ (.seed _), a | .dealDraw _ (.opening _), a
  | .mend _ _ (.kem _), a | .mend _ _ (.coin ..), a
  | .identity _, a | .pieceKey .., a | .partyKey .., a | .box .., a | .description _, a | .other _, a | .run .., a | .entry _, a
  | .round .., a | .view .., a | .pair .., a | .tag .., a | .give _, a | .group .., a | .publicValues _, a | .mac .., a
  | .certify .., a | .piece .., a | .coin .., a | .dealDigest .., a | .pad _, a | .rho .., a | .wrap .., a
  | .image .., a => a
def backTag : (x : Masked.Point ρ W) → (mvTag h x).Ans → x.Ans
  | .handle _, a | .token .., a | .nonce .., a | .coin .., a | .mask .., a | .commit .., a | .session .., a | .challenges .., a | .estimate _, a => a
def backOra : (z : Ora (signer ρ W)) → (mvOra h z).Ans → z.Ans
  | .h x, a => backPt h x a | .a _, a => a | .s x, a => backTag h x a | .f _, a => a
def ren (z : Ora (signer ρ W)) : X (signer ρ (counting W h)) z.Ans := .ask (mvOra h z) fun a => .ret (backOra h z a)

def mvMessage : Message (setting ρ W) → Message (setting ρ (counting W h))
  | .one e => .one e | .two e => .two (mvSecond h e.1, e.2) | .three e l t => .three (moveThird h e) l t | .four op => .four op
  | .certification vw pub s => .certification vw (mvPublic h pub) s | .failed a b c => .failed a b c
theorem back_seen (m : Message (setting ρ W)) : (seen (mvMessage h m)).map (backSent h) = seen m := by cases m <;> rfl
def mvInst : Run (setting ρ W) → Run (setting ρ (counting W h))
  | .one a b m => .one a b m
  | .two a b c e m => .two a b c e (mvSecond h m.1, m.2)
  | .three a b c d e r s p m => .three a b c d e r s p (moveThird h m)
  | .four a b c d r s e p g m => .four a b c d r s (fun j => moveThird h (e j)) p g m
def mvBase (g : Rime.Group (setting ρ W)) : Rime.Group (setting ρ (counting W h)) := ⟨g.gid, g.rho, g.A, g.img, g.vs⟩
def mvGroup (g : Group (setting ρ W)) : Group (setting ρ (counting W h)) := ⟨mvBase h g.toGroup, g.sid⟩
def mvShare (a : Share (setting ρ W)) : Share (setting ρ (counting W h)) := ⟨a.i, a.ks, a.E⟩
def mvHeld (a : Held (setting ρ W)) : Held (setting ρ (counting W h)) := ⟨mvShare h a.toShare, a.rootKey, a.pairKeys, a.seed⟩
def mvNote : Note (setting ρ W) → Note (setting ρ (counting W h))
  | .offer => .offer | .commit => .commit | .bind S c m => .bind S c m | .answer c p => .answer c p
def mvContent (c : Session ρ W) : Session ρ (counting W h) := ⟨c.S, c.mu, c.ssid, c.commits, c.sum⟩
def mvFlagged (f : Masked.Flagged ρ W) : Masked.Flagged ρ (counting W h) := ⟨f.S, f.X, f.c⟩
def mvStore (s : Store ρ W) : Store ρ (counting W h) :=
  ⟨s.offered, s.committed, fun u => (s.revealed u).map fun y => (y.1, mvContent h y.2),
    fun u => (s.flagged u).map fun y => (y.1, mvFlagged h y.2)⟩
def mvLog (l : Log ρ W) : Log ρ (counting W h) := l.map fun y => (y.1, y.2.1, mvNote h y.2.2)
def mvState (s : State ρ W) : State ρ (counting W h) :=
  ⟨s.seed, s.vk, s.description.map (mvParams h), s.runs.map fun y => (y.1, y.2.map (mvInst h)),
    s.processes.map fun y => (mvGroup h y.1, mvHeld h y.2), fun m => mvStore h (s.kept m), mvLog h s.log, s.devices, s.homes, s.keys,
    s.shown, s.helped, s.restores⟩

def core (c : Win) (f : Forgery (setting ρ W)) (s : State ρ W) : X (signer ρ W) Prop :=
  s.description.elim (pure False) fun p => do
    (← (check p f.recoveryData).run).elim (pure False) fun g => do
      let msg := format f.ctx f.msg
      let a ← pointOf (fun y => call (Ora.f y)) g.pk msg f.first; let b ← pointOf (fun y => call (Ora.f y)) g.pk msg f.second
      pure (f.ctx.length < 256 ∧ ∃ y ∈ a, Wins (under (G := setting ρ W) s.log g.gid) msg y (f.first ≠ f.second ∧ b = some y) c)
def Agrees (W : World ρ.n) (h : Fin ρ.n) : Prop :=
  (∀ d, setup (W := counting W h) d = (fun r => (r.1, mvState h r.2)) <$> (setup (W := W) d).via (ren h)) ∧
  (∀ d (y : Move ρ W) s, (fun r => (backReply h y r.1, r.2)) <$> answer d (moveMove h y) (mvState h s) =
    (fun r => (r.1, mvState h r.2)) <$> (answer d y s).via (ren h)) ∧
  ∀ c (f : Forgery (setting ρ W)) s, core c (moveOut h f) (mvState h s) = (core c f s).via (ren h)
end Rime.Estimates.Repair.Model.Shift
