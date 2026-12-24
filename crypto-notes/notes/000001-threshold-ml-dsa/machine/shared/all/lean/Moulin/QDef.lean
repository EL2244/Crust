import Moulin.QStmt
import Moulin.JSim
import Model.S2.Game
/-! The adversary on other registers: with the points of Env built in, and with two oracles for the model. -/
namespace Threshold.Moulin
open Skel Skel.Q E2E E2E.RO Fields MM Spec Classical
noncomputable section

/-- The same algorithm on registers with the same states. -/
def recast {X X' Z Z' Q A α : Type} {R : Reg X Z} (y0 : Z') (pt : R.B → X') (act : Z' → R.B → R.B) (h1 : ∀ y b, act y (act y b) = b)
    (h2 : ∀ y b, pt (act y b) = pt b) : QP R Q A α → QP ⟨R.B, R.uB, R.nodup, R.all, R.b0, y0, pt, act, h1, h2⟩ Q A α
  | .ret x => .ret x
  | .ask q k => .ask q fun a => recast y0 pt act h1 h2 (k a)
  | .coin d k => .coin d fun b => recast y0 pt act h1 h2 (k b)
  | .meas I k => .meas ⟨I.l, I.M, I.le⟩ fun o => recast y0 pt act h1 h2 (k o)
  | .qry _ k => .qry [] (recast y0 pt act h1 h2 k)
def big0 : Big := (fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0)

variable (code : Entry → Lang.Proc) (room : Setup → E2E.Head → Nat → Nat → Prop) (W : Num → Com) (U : Setup) (E : Env) (pad : Orc.Pad)
  {G : Reg XQ Y}
/-- The game with the strict verifier, where E and pad answer their points. -/
def gameE (A : QAdv G) :=
  ((recast G.y0 G.pt (fun y b => G.act ((Orc.known E pad (G.pt b)).getD y) b) (fun y b => by rw [G.pt_act, G.act_act])
    (fun _ _ => G.pt_act ..) A).via (fun w c => Orc.tr (Orc.answer id E pad) (step (codeMachine code) W w c)) (fun _ => []) (start _)).bind
    fun r => .ofProg (Orc.tr (Orc.answer id E pad) (won (codeMachine code) W r.2 Orc.strict r.1))
/-- The model on the meaning of A. The table that A sees in superposition is read beside the store. -/
def modelQ (L : Lim) (A : QAdv G) : PP (Bool × BK) := (onto (askE E pad) (readAll G.y0 G.pts)).bind fun h =>
  (model code room W U L (A.born h G.v0) E pad).via (boxP codec L.k L.r) ({}, {})

def Known (p : XQ) : Prop := ∃ E pad, (Orc.known E pad p).isSome
def IsH (p : XQ) : Prop := ∃ x, (route p).1 = .h x
/-- Registers with H and the oracle of the model. -/
def reg2 (G : Reg XQ Y) : S2.Reg' K where
  B := G.B
  uB := G.uB
  nodup := G.nodup
  all := G.all
  b0 := G.b0
  y0 := G.y0
  pt b := match (route (G.pt b)).1 with | .h x => x | _ => []
  act y b := if IsH (G.pt b) ∧ ¬ Known (G.pt b) then G.act y b else b
  act_act y b := by
    by_cases h : IsH (G.pt b) ∧ ¬ Known (G.pt b)
    · rw [if_pos h, G.pt_act, if_pos h, G.act_act]
    · rw [if_neg h, if_neg h]
  pt_act y b := by
    by_cases h : IsH (G.pt b) ∧ ¬ Known (G.pt b)
    · rw [if_pos h, G.pt_act]
    · rw [if_neg h]
  y0' := big0
  pt' b := match (route (G.pt b)).1 with | .ro c => c | _ => junk (G.pt b)
  act' y b := if ¬ IsH (G.pt b) ∧ ¬ Known (G.pt b) then G.act ((route (G.pt b)).2 y) b else b
  act_act' y b := by
    by_cases h : ¬ IsH (G.pt b) ∧ ¬ Known (G.pt b)
    · rw [if_pos h, G.pt_act, if_pos h, G.act_act]
    · rw [if_neg h, if_neg h]
  pt_act' y b := by
    by_cases h : ¬ IsH (G.pt b) ∧ ¬ Known (G.pt b)
    · rw [if_pos h, G.pt_act]
    · rw [if_neg h]
/-- The points of E and pad, as a permutation of the states. -/
def envIns (G : Reg XQ Y) : Ins (reg2 G).toReg Unit :=
  let I := Reg.perm ⟨G.B, G.uB, G.nodup, G.all, G.b0, none, G.pt, fun (y : Option Y) b => y.elim b (G.act · b),
    fun y b => by cases y <;> simp [G.act_act], fun y b => by cases y <;> simp [G.pt_act]⟩ (Orc.known E pad)
  ⟨I.l, I.M, I.le⟩
def before {R : S2.Reg' K} {Q A α β : Type} : Prog Q A α → (α → QP2 R Q A β) → QP2 R Q A β
  | .ret x, f => f x
  | .ask q k, f => .ask q fun a => before (k a) f
  | .coin d k, f => .coin d fun b => before (k b) f
/-- The reduction red around a quantum adversary. A call in superposition takes three steps. -/
def redQ : QAdv G → Shadow → QP2 (reg2 G) (RCmd K) (RAns K) (Key × Bytes × Bytes)
  | .ret o, s => .ret (forgery o s)
  | .ask c k, s => before (red code room W U E pad s c) fun r => redQ (k r.1) r.2
  | .coin d k, s => .coin d fun b => redQ (k b) s
  | .meas I k, s => .meas ⟨I.l, I.M, I.le⟩ fun o => redQ (k o) s
  | .qry _ k, s => .meas (envIns E pad G) fun _ => .qry [] (.qry' [] (redQ k s))
def advQ (A : QAdv G) : S2.Adv2 (reg2 G) (Key × Bytes × Bytes) := fun E => .coin Orc.padLaw fun pad => redQ code room W U E pad A .init
/-- As S2.qsucc, with a payoff φ on the result and on the calls that the store has noted. -/
def twoVal (L : Lim) (A : QAdv G) (φ : Bool × Table RCall Big → Rat) : Rat :=
  S2.around (reg2 G) fun E h τ => (((S2.shut (kemSys K.toKem L.k 0 true).step
    (((S2.gameT (Borne U) U L.cap ⟨L.n, L.k, L.r⟩ false (advQ code room W U A) (rforged (RSigned U)) E h).via
      (S2.realE (fun _ => True) codec L.r) (fun s => s.ro) { τ := τ }).map fun r => (r.1, r.2.ro)) {}).den id).run (lazy (univ Big)) []).E
    fun r => φ r.1
end
end Threshold.Moulin
