import Rime.Mldsa87.Model.AdaptiveGame
open Rime.Mldsa87.MaskedForm.Masked
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Model.Adaptive.Moves
open Classical Finset Function Shared.Games Common
variable {ρ : Row} {W : World ρ.n} (cs : Finset (Fin ρ.n) × Fin ρ.n)

def moveThird (e : ThirdEntry (setting ρ W)) : ThirdEntry (setting ρ (recast W cs)) := ⟨e.tags, e.rootId, e.pairIds, e.sessionKey, e.images⟩
def moveReply : Reply (setting ρ W) → Reply (setting ρ (recast W cs))
  | .one e => .one e | .two e => .two fun j => (⟨(e j).1.ek, (e j).1.coin⟩, (e j).2)
  | .three e l => .three (fun j => moveThird cs (e j)) l | .four e => .four e
def moveRec (r : RecoveryData (setting ρ W)) : RecoveryData (setting ρ (recast W cs)) := ⟨r.view, ⟨r.publicValues.rho, r.publicValues.sid, r.publicValues.ids, r.publicValues.img⟩, r.certifications⟩
def moveReq : Masked.Req ρ W → Masked.Req ρ (recast W cs)
  | .offer => .offer | .commit u salt => .commit u salt | .reveal u S cms sum ctx msg => .reveal u S cms sum ctx msg
  | .sign u sd => .sign u sd
def backSent : Message ρ (recast W cs) → Message ρ W
  | .one e => .one e | .two e => .two (⟨e.1.ek, e.1.coin⟩, e.2)
  | .three e l => .three ⟨e.tags, e.rootId, e.pairIds, e.sessionKey, e.images⟩ l | .four op => .four op
  | .certification vw pub s => .certification vw ⟨pub.rho, pub.sid, pub.ids, pub.img⟩ s
def moveMove : Move ρ W → Move ρ (recast W cs)
  | .name p => .name ⟨p.name, p.keys⟩ | .start i => .start i | .deliver m r => .deliver m (moveReply cs r)
  | .recover i r => .recover i (moveRec cs r) | .ack i gid => .ack i gid | .request m y => .request m (moveReq cs y)
def backReply : (y : Move ρ W) → (moveMove cs y).Reply → y.Reply
  | .name _, r | .recover .., r | .ack .., r => r
  | .start _, r | .deliver .., r => Option.map (backSent cs) r
  | .request _ .offer, r | .request _ (.commit ..), r | .request _ (.reveal ..), r | .request _ (.sign ..), r => r

def mvParams (p : Description (setting ρ W)) : Description (setting ρ (recast W cs)) := ⟨p.name, p.keys⟩
def mvSecond (e : SecondEntry (setting ρ W)) : SecondEntry (setting ρ (recast W cs)) := ⟨e.ek, e.coin⟩
def mvEntry : Entry (setting ρ W) → Entry (setting ρ (recast W cs))
  | .one e => .one e | .two e => .two (mvSecond cs e) | .three e => .three (moveThird cs e) | .four s => .four s
def mvPublic (P : Public (setting ρ W)) : Public (setting ρ (recast W cs)) := ⟨P.rho, P.sid, P.ids, P.img⟩
def mvName : DrawName (setting ρ W) → DrawName (setting ρ (recast W cs))
  | .nonce => .nonce | .role => .role | .kem => .kem | .sig => .sig | .m j ek => .m j ek
def mvDeal : Deal (setting ρ W) → Deal (setting ρ (recast W cs))
  | .coin => .coin | .root => .root | .seed C => .seed C | .opening V => .opening V
def mvPt : Point (setting ρ W) → Point (setting ρ (recast W cs))
  | .identity s => .identity s | .description p => .description (mvParams cs p) | .other x => .other x | .run s V r => .run s V r
  | .draw s V x => .draw s V (mvName cs x) | .entry e => .entry (mvEntry cs e) | .round V k j e => .round V k j e
  | .view V k es c => .view V k es c | .pair k V i j c => .pair k V i j c | .pad p => .pad p | .tag p x => .tag p x
  | .give p => .give p | .group a b c => .group a b c | .publicValues P => .publicValues (mvPublic cs P) | .mac s g i y => .mac s g i y
  | .box s m => .box s m | .certify g j b => .certify g j b | .id s => .id s | .piece s C r => .piece s C r
  | .pieceKey s d C => .pieceKey s d C | .dealDraw r x => .dealDraw r (mvDeal cs x) | .rootKey r => .rootKey r
  | .coin p i c => .coin p i c | .dealDigest p i j y => .dealDigest p i j y | .rho V c => .rho V c | .pairKey p => .pairKey p
  | .image V i s => .image V i s
def mvTag : Masked.Point ρ W → Masked.Point ρ (recast W cs)
  | .handle r => .handle r | .token g i u s => .token g i u s | .nonce t k => .nonce t k | .coin t x k => .coin t x k
  | .mask x k => .mask x k | .commit g i s => .commit g i s | .session g m S c s => .session g m S c s | .challenges c d => .challenges c d
def mvOra : Ora (signer ρ W) → Ora (signer ρ (recast W cs))
  | .h x => .h (mvPt cs x) | .a r => .a r | .s x => .s (mvTag cs x) | .f y => .f y
def backPt : (x : Point (setting ρ W)) → (mvPt cs x).Ans → x.Ans
  | .draw _ _ .nonce, a | .draw _ _ .role, a | .draw _ _ .kem, a | .draw _ _ .sig, a | .draw _ _ (.m ..), a
  | .dealDraw _ .coin, a | .dealDraw _ .root, a | .dealDraw _ (.seed _), a | .dealDraw _ (.opening _), a
  | .identity _, a | .pieceKey .., a | .pairKey _, a | .box .., a | .description _, a | .other _, a | .run .., a | .entry _, a
  | .round .., a | .view .., a | .pair .., a | .tag .., a | .give _, a | .group .., a | .publicValues _, a | .mac .., a
  | .certify .., a | .id _, a | .piece .., a | .coin .., a | .dealDigest .., a | .pad _, a | .rootKey _, a | .rho .., a
  | .image .., a => a
def backTag : (x : Masked.Point ρ W) → (mvTag cs x).Ans → x.Ans
  | .handle _, a | .token .., a | .nonce .., a | .coin .., a | .mask .., a | .commit .., a | .session .., a | .challenges .., a => a
def backOra : (z : Ora (signer ρ W)) → (mvOra cs z).Ans → z.Ans
  | .h x, a => backPt cs x a | .a _, a => a | .s x, a => backTag cs x a | .f _, a => a
def ren (z : Ora (signer ρ W)) : X (signer ρ (recast W cs)) z.Ans := .ask (mvOra cs z) fun a => .ret (backOra cs z a)

def mvSent : Message ρ W → Message ρ (recast W cs)
  | .one e => .one e | .two e => .two (mvSecond cs e.1, e.2) | .three e l => .three (moveThird cs e) l | .four op => .four op
  | .certification vw pub s => .certification vw (mvPublic cs pub) s
def mvInst : Run (setting ρ W) → Run (setting ρ (recast W cs))
  | .one a b m => .one a b m
  | .two a b c e m => .two a b c e (mvSecond cs m.1, m.2)
  | .three a b c d e r s p m => .three a b c d e r s p (moveThird cs m)
  | .four a b c d r s e p g m => .four a b c d r s (fun j => moveThird cs (e j)) p g m
def mvGroup (g : Group (setting ρ W)) : Group (setting ρ (recast W cs)) := ⟨g.gid, g.rho, g.A, g.img, g.vs⟩
def mvShare (a : Share (setting ρ W)) : Share (setting ρ (recast W cs)) := ⟨a.i, a.ks, a.E⟩
def mvHeld (a : Held (setting ρ W)) : Held (setting ρ (recast W cs)) := ⟨mvShare cs a.toShare, a.rootKey, a.pairKeys⟩
def mvNote : Note (setting ρ W) → Note (setting ρ (recast W cs))
  | .offer => .offer | .commit => .commit | .bind S c m => .bind S c m | .answer c p => .answer c p
def mvContent (c : Session ρ W) : Session ρ (recast W cs) := ⟨c.S, c.mu, c.ssid, c.commits, c.sum⟩
def mvStore (s : Store ρ W) : Store ρ (recast W cs) :=
  ⟨s.offered, s.committed, fun u => (s.revealed u).map fun y => (y.1, mvContent cs y.2)⟩
def mvLog (l : Log ρ W) : Log ρ (recast W cs) := l.map fun y => (y.1, y.2.1, mvNote cs y.2.2)
def mvState (s : Model.State ρ W) : Model.State ρ (recast W cs) :=
  ⟨s.seed, s.vk, s.description.map (mvParams cs), s.runs.map fun y => (y.1, y.2.map (mvInst cs)),
    s.processes.map fun y => (mvGroup cs y.1, mvHeld cs y.2), fun m => mvStore cs (s.kept m), mvLog cs s.log⟩
def mvOut (f : Output ρ W) : Output ρ (recast W cs) := ⟨moveRec cs f.recoveryData, f.ctx, f.msg, f.sig⟩
end Rime.Mldsa87.MaskedForm.Model.Adaptive.Moves
