import Adaptive.JDef
import Moulin.JSim
import Moulin.TCoins
import Moulin.UDef
/-! The games over the oracle on Pt, and the relation under adaptive corruption. -/
namespace Threshold.Moulin
open Skel E2E E2E.RO E2E.AK E2E.AX Fields MM Spec Classical
noncomputable section

def boxPA (cd : Codec) (nk cm : Nat) (s : BK) : BQA K → PP (BAA K × BK)
  | .q x => (boxP cd nk cm s x).map fun r => (.a r.1, r.2)
  | .adv c => roP s c fun t b => .ret (.adv b s.1.vals.length, { t.1 with vals := t.1.vals ++ [[]] }, t.2)
  | .corruption p => keyP nk s p fun s x => .ask (.hedge p) fun b =>
      .ret (.opened x.1 x.2 (bytesOf b.y), { s.1 with hedges := keep s.1.hedges p b.y }, s.2)
def playA (Z : Size) (E : Env) {α : Type} (T : RCA α) (z : ZA K) (b : BK) : PP ((α × ZA K) × BK) :=
  (T.via (rctrlA Z.cap E Z.n false) z).via (boxPA codec Z.k Z.r) b
/-- A game over step: the command that reaches the world, and what is kept beside it. -/
structure Over (C σ τ : Type) where
  cmd : C → Option (Cmd XQ)
  inn : World σ → τ → C → Option (Cmd XQ)
  post : World σ → τ → C → Threshold.Ans × World σ → τ
  /-- the inner command has the actor and the costs of the outer one -/
  alike : ∀ w t c q, inn w t c = some q → ∃ q', cmd c = some q' ∧ w.actor q' = w.actor q ∧ q'.isXof = q.isXof ∧ q'.isCall = q.isCall ∧
    q'.isMake = q.isMake ∧ q'.isKeyRun = q.isKeyRun ∧ q'.isKeygen = q.isKeygen ∧ q'.isFirst = q.isFirst
def Over.step {C σ τ X A : Type} (G : Over C σ τ) (st : World σ → Cmd XQ → Prog X A (Threshold.Ans × World σ)) (s : World σ × τ) (c : C) :
    Prog X A (Threshold.Ans × World σ × τ) :=
  match G.inn s.1 s.2 c with
  | none => .ret (.seen [], s.1, G.post s.1 s.2 c (.seen [], s.1))
  | some q => (st s.1 q).map fun r => (r.1, r.2, G.post s.1 s.2 c r)
/-- late, over any oracle. -/
def Over.adaptive {C σ τ X A : Type} (G : Over C σ τ) (st : (Num → Com) → World σ → Cmd XQ → Prog X A (Threshold.Ans × World σ)) (s : State σ τ) :
    Adaptive C → Prog X A ((Threshold.Ans ⊕ Loot σ) × State σ τ)
  | .base c => if ∀ p ∈ (G.cmd c).bind s.2.1.actor, Honest s.1 p then (G.step (st s.1) s.2 c).map fun r => (.inl r.1, s.1, r.2)
      else .ret (.inl (.seen []), s)
  | .corrupt p => .ret (if Corruptible s.1 p then (.inr (s.2.1.loot p), corruption s.1 p, s.2.1.shed p, s.2.2) else (.inl (.seen []), s))
def over1 {σ τ : Type} (f : World σ → τ → Cmd XQ → Threshold.Ans × World σ → τ) : Over (Cmd XQ) σ τ :=
  ⟨some, fun _ _ c => some c, f, fun _ _ c _ e => by cases e; exact ⟨c, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
theorem stepA_eq {σ : Type} (m : Machine XQ σ) : stepA m = (over1 fun _ _ _ _ => ()).adaptive (step m) := by funext s c; cases c <;> rfl
theorem stepLA_eq {σ : Type} (m : Machine XQ σ) : stepLA m = (over1 fun w t c r => note w c r ++ t).adaptive (step m) := by funext s c; cases c <;> rfl
def Over.cost {C σ τ : Type} (G : Over C σ τ) (f : Cmd XQ → Nat) (a : Nat) (c : Adaptive C) : Nat := c.cost (fun c => ((G.cmd c).map f).getD 0) a
def gamePA {C τ α : Type} (G : Over C Lang.Store τ) (code : Entry → Lang.Proc) (W : Num → Com) (t : τ) (E : Env) (pad : Orc.Pad) (A : AdvA C α)
    (fin : α → State Lang.Store τ → Orc Bool) : PP Bool :=
  (A.via (G.adaptive fun W => stepP code W E pad) (W, start _, t)).bind fun r => onto (askE E pad) (fin r.1 r.2)

def rebad (W : Num → Com) (β : Num → List Nat) (d : Num) : Com := { W d with bad := β d }
/-- Rep reads no corrupt set. -/
def Blind (Rep : (Num → Com) → Setup → Ops → Option SP → Lang.Store → Prop) : Prop := ∀ W β U U' o, Rep (rebad W β) U' o = Rep W U o
def slim {σ : Type} (P : Proc σ) : Id × σ := (P.who, P.store)
/-- The replay of l gives the stored shares and stores of p. -/
def Again {X σ : Type} (m : Machine X σ) (O : X → Y) (p : Id) (w : World σ) (l : List Act) : Prop :=
  ∃ v, Gives O (redoAll m p (w.secret p) l) v ∧ v.files = w.files.filter (·.1 = p) ∧ v.procs.map slim = (w.procs.filter (·.who = p)).map slim
/-- On the side of the code: the two families, parties without keys, and replays. -/
structure Kept (code : Entry → Lang.Proc) (O : Lang.Oracle) (w : World Lang.Store) (x : Shade) : Prop where
  fit : ∀ d, (x.W d).Fit
  like : x.W = rebad x.W0 fun d => (x.W d).bad
  sub : ∀ p, Honest x.W p → Honest x.W0 p
  back : ∀ p, Honest x.W0 p → w.ek p = none → Honest x.W p
  bare : ∀ p, w.ek p = none → w.secret p = [] ∧ (∀ y ∈ w.files, y.1 ≠ p) ∧ ∀ P ∈ w.procs, P.who ≠ p
  again : ∀ p, Honest x.W p → Again (codeMachine code) O p w (actsOf x.acts p)
  len : ∀ d, (x.W0 d).bad.length ≤ (x.W d).bad.length
/-- On the side of the model: both setups, made keys, and v replies to round 1 so far. -/
structure PartySlots (x : Shade) (h0 : ∀ d, (x.W0 d).Fit) (z : ZA K) (v : Nat) : Prop where
  typ : ∃ c h, z.U = (setup x.W0 h0).recor c h
  cor : ∀ (d : Num) (i : Fin 128), (z.U.com d.val).cor i = decide (i.val ∈ (x.W d).bad)
  cor0 : ∀ (d : Num) (i : Fin 128), ((z.U.less z.gone).com d.val).cor i = decide (i.val ∈ (x.W0 d).bad)
  met : ∀ p, Honest x.W0 p → (party p ∈ z.met ↔ x.s.w.ek p ≠ none)
  rids : z.s.rids.length ≤ v
  gone : ∀ q ∈ z.gone, Cor z.U q
variable (code : Entry → Lang.Proc) (Rep : (Num → Com) → Setup → Ops → Option SP → Lang.Store → Prop) (E : Env) (pad : Orc.Pad)
  (Ω : Pt → Big)
structure RelA (w : World Lang.Store) (x : Shade) (h0 : ∀ d, (x.W0 d).Fit) (z : ZA K) (b : BK) (gs : List (Option SP)) (fs : List (Id × File))
    (u : Lim) (v : Nat) : Prop where
  rel : Rel (setup x.W0 h0) E x.W0 Ω (Rep x.W0 (setup x.W0 h0) (opsOf Ω E)) w x.s z.s b gs fs u
  kept : Kept code (oracleOf Ω E pad) w x
  partySlots : PartySlots x h0 z v
  onto : ∀ j < x.s.cnt, ∃ f, some (j, f) ∈ x.s.ix
end
end Threshold.Moulin
