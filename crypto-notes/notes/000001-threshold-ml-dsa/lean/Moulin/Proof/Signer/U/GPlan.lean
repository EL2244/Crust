import Moulin.Proof.Signer.U.GSpec
import MoulinUnaided.Proof.Box.Plan
open Moulin.Proof.Box
noncomputable section
namespace Moulin.Proof.FirmUp
open Classical Finset Function Shared.Games Common MoulinUnaided.Box
open Moulin.Proof.Box (Ora X)
open Common (Gains Sends)
open scoped ENNReal
variable {G : Setup}

abbrev Logs := ℕ → Firm.Log
def boxL (G : Setup) : (x : Box.Call) → List KeyState × Logs → X (x.Reply × List KeyState × Logs) :=
  Firm.listing (Box.answer G.caps (step G.caps)) fun x v _ => Firm.logged x v
abbrev Trio (G : Setup) := Duo G × Book × Logs
def Trio.init : Trio G := (Duo.init, [], fun _ => [])
def lifted {x : MoulinUnaided.Box.Call G} (t : Trio G) (p : Boxed (x.Reply × Sim G)) : X (x.Reply × Trio G) :=
  (fun r => (r.1.1, ((r.1.2, r.2.1), adds x r.1.1 t.1.1.s r.1.2.s t.2.1, r.2.2))) <$> p.serve (boxL G) (t.1.2, t.2.2)
def bothU (x : MoulinUnaided.Box.Call G) (t : Trio G) : X (x.Reply × Trio G) := lifted t (Sim.judged t.1.Valid x t.1.1)
def bothSimU (x : MoulinUnaided.Box.Call G) (t : Trio G) : X (x.Reply × Trio G) := lifted t (Sim.answer x t.1.1)

def Marginal : Prop := ∀ (G : Setup) (O : Table) (t : Trio G) x,
  (fixed O (bothU x t)).map (fun r => (r.1, r.2.1)) = fixed O (both x t.1) ∧
  (fixed O (bothSimU x t)).map (fun r => (r.1, r.2.1)) = fixed O (bothSim x t.1)
def Plain : Prop := ∀ (G : Setup) (O : Table) (D D' : Duo G) n n' (x : MoulinUnaided.Box.Call G) y l,
  adds x y (D.plus O n) (D'.plus O n') l = adds x y D.1.s D'.1.s l
def UntilU : Prop := ∀ (G : Setup) (O : Table) (D : Duo G) x, G.Ok → D.Facts O →
  D.Found ∨ Sim.judged D.Valid x D.1 = Sim.answer x D.1
def Steps : Prop := ∃ Inv : (G : Setup) → Table → Trio G → Prop, (∀ G O, Inv G O Trio.init) ∧
  (∀ (G : Setup) O (t : Trio G) x, G.Ok → t.1.Facts O → Inv G O t → ∀ r ∈ (fixed O (bothU x t)).support, Inv G O r.2) ∧
  ∀ (G : Setup) O (t : Trio G) o n, G.Ok → t.1.Facts O → Inv G O t →
    fixed O (verdict false o (t.1.plus O n) t.2.1) true ≤ fixed O (Firm.verdict (lastU o t.1.1) t.1.2 t.2.2) true
def FoundWins : Prop := ∀ (G : Setup) O (t : Trio G) o, t.1.Found →
  fixed O (Firm.verdict (lastU o t.1.1) t.1.2 t.2.2) true = 1
def Simulated : Prop := ∀ (G : Setup) (A : Attacker G Plea), G.Ok →
  (game false).chance A ≤ (Firm.firm G.caps).chance ((sim G).run A) + checks G
def Joined : Prop := CouplesPlain → CouplesMake → CouplesBatch → CouplesHand → CouplesNet → CouplesWave → KeepsGate →
  KeepsNet → KeepsWave → StaysFound → Pays → Marginal → Plain → UntilU → Steps → FoundWins → Simulated
def Clash : Prop := ∀ (G : Setup) (A : Attacker G Plea) (v : Gains) M, v.Bounds MoulinUnaided.Box.Call.isOra A → Sends MoulinUnaided.Box.Call.isOra A M →
  (game true).chance A ≤ (game false).chance A + v.collide 1 (1024 * (M + 2)) (1 / 2 ^ 512)
end Moulin.Proof.FirmUp
