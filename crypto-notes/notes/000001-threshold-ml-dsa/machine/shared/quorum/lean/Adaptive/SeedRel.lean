import Adaptive.SeedDef
import Adaptive.TTop
import Model.AN.Game
/-! The games over the oracle on Pt that reveal the coins. -/
namespace Threshold.Moulin
open Skel E2E E2E.RO E2E.AK E2E.AX E2E.AC E2E.AN Fields MM Spec Classical Orc
noncomputable section

def coinsAt (Ω : Pt → Big) (p : Party) : Bytes := bytesOf (Ω (.key p)).y ++ bytesOf (Ω (.hedge p)).y
def askCoins (p : Party) : PP Bytes := .ask (.key p) fun a => .ask (.hedge p) fun b => .ret (bytesOf a.y ++ bytesOf b.y)
def boxPS (cd : Codec) (nk cm : Nat) (s : BK) : BQA K → PP (BAA K × BK)
  | .corruption p => (boxPA cd nk cm s (.corruption p)).bind fun r => (askCoins p).map fun c =>
      (match r.1 with | .opened e d y => .opened e d (c ++ y) | a => a, r.2)
  | q => boxPA cd nk cm s q
/-- late over Pt; the corruption of a party with a key reveals its coins. -/
def Over.lateS {C σ τ : Type} (G : Over C σ τ) (st : (Num → Com) → World σ → Cmd XQ → PP (Threshold.Ans × World σ)) (s : State σ τ) :
    Adaptive C → PP ((Threshold.Ans ⊕ Loot σ) × State σ τ)
  | .corrupt p => (if Corruptible s.1 p ∧ s.2.1.ek p ≠ none then askCoins (party p) else .ret []).bind fun c =>
      (G.adaptive st s (.corrupt p)).map fun r => (r.1.map id fun l => { l with secret := c ++ l.secret }, r.2)
  | c => G.adaptive st s c
def gamePS {C τ α : Type} (G : Over C Lang.Store τ) (code : Entry → Lang.Proc) (W : Num → Com) (t : τ) (E : Env) (pad : Orc.Pad) (A : AdvA C α)
    (fin : α → State Lang.Store τ → Orc Bool) : PP Bool :=
  (A.via (G.lateS fun W => stepP code W E pad) (W, start _, t)).bind fun r => onto (askE E pad) (fin r.1 r.2)
/-- make passes as it is. -/
def Over.Makes {C σ τ : Type} (G : Over C σ τ) : Prop := ∀ w t c p, G.cmd c = some (.make p) ↔ G.inn w t c = some (.make p)
/-- The adversaries that read the coins from Ω. -/
def patch {C α : Type} (Ω : Pt → Big) : AdvA C α → AdvA C α
  | .ret x => .ret x
  | .ask q k => .ask q fun a => patch Ω (k (match q with | .corrupt p => a.map id (Loot.pre (coinsAt Ω (party p))) | _ => a))
  | .coin d k => .coin d fun b => patch Ω (k b)
def withCoins (Ω : Pt → Big) (p : Party) : RAnsA K → RAnsA K
  | .opened (some y) => .opened (some (y.1, y.2.1, coinsAt Ω p ++ y.2.2))
  | a => a
def unS {α : Type} (Ω : Pt → Big) : RCA α → RCA α
  | .ret x => .ret x
  | .ask q k => .ask q fun a => unS Ω (k (match q with | .corrupt p => withCoins Ω p a | _ => a))
  | .coin d k => .coin d fun b => unS Ω (k b)
end
end Threshold.Moulin
