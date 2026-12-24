import Common.Hops.Proof.LawVia
import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Rime.BoundSessions.Proof.Game.Sessions.Down
import Rime.BoundSessions.Statement.Loose
import Rime.Proof.Oracle.Lifted.Base
import Shared.Circuit.Base1
import Shared.Shell.Base
import Shared.Shell.Base.Via
open Common.Hop Rime.BoundSessions.Masked
noncomputable section
namespace Rime.BoundSessions.Model.Moves
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {ρ : Row} {W : World ρ.n} {α β : Type} (h : Fin ρ.n)

def mvParams (p : Description (setting ρ W)) : Description (setting ρ (counting W h)) := ⟨p.name, p.keys⟩
def mvSecond (e : SecondEntry (setting ρ W)) : SecondEntry (setting ρ (counting W h)) := ⟨e.ek, e.coin⟩
def mvPublic (P : Public (setting ρ W)) : Public (setting ρ (counting W h)) := ⟨P.rho, P.sid, P.ids, P.img⟩
def mvName : DrawName (setting ρ W) → DrawName (setting ρ (counting W h))
  | .nonce => .nonce | .role => .role | .kem => .kem | .sig => .sig | .m j ek => .m j ek
def mvDeal : Deal (setting ρ W) → Deal (setting ρ (counting W h))
  | .coin => .coin | .root => .root | .seed C => .seed C | .opening V => .opening V
def mvTag : Masked.Point ρ W → Masked.Point ρ (counting W h)
  | .handle r => .handle r | .token g i u s => .token g i u (⟨s.1.salt, s.1.S, s.1.hds⟩, s.2) | .nonce t k => .nonce t k
  | .coin t x k => .coin t x k | .mask x k => .mask x k | .commit g i s => .commit g i s | .session g m S c s d => .session g m S c s d
  | .challenges c d => .challenges c d
def backTag : (x : Masked.Point ρ W) → (mvTag h x).Ans → x.Ans
  | .handle _, a | .token .., a | .nonce .., a | .coin .., a | .mask .., a | .commit .., a | .session .., a | .challenges .., a => a

def mvGroup (g : Group (setting ρ W)) : Group (setting ρ (counting W h)) := ⟨g.gid, g.rho, g.A, g.img, g.vs⟩
def mvShare (a : Share (setting ρ W)) : Share (setting ρ (counting W h)) := ⟨a.i, a.ks, a.E⟩
def mvNote : Note (setting ρ W) → Note (setting ρ (counting W h))
  | .offer => .offer | .commit => .commit | .bind S c m => .bind S c m | .answer c p => .answer c p
def mvContent (c : Session ρ W) : Session ρ (counting W h) := ⟨c.S, c.mu, c.ssid, c.commits, c.sum, c.hds⟩
def mvStore (s : Store ρ W) : Store ρ (counting W h) :=
  ⟨s.offered, s.committed, fun u => (s.revealed u).map fun y => (y.1, mvContent h y.2)⟩
def mvLog (l : Log ρ W) : Log ρ (counting W h) := l.map fun y => (y.1, y.2.1, mvNote h y.2.2)
def mvOut (f : Output ρ W) : Output ρ (counting W h) := ⟨moveRec h f.recoveryData, f.ctx, f.msg, f.sig⟩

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
end Rime.BoundSessions.Model.Moves
