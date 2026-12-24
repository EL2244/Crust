import MoulinMajority.Proof.RealYCount
import MoulinMajority.Proof.RealYSplit
open Common.Hop
noncomputable section
namespace MoulinMajority.ByteMove
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority
open Common (Layer Game Nothing Gains Sends onBelow)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α : Type}

def marks (w : Wires G) : List (ℕ × ℕ) :=
  ((w.stored ×ˢ w.stored).filter fun p => SameKey p.1 p.2).map fun p => (p.1.2.2.2 p.2.1, p.2.2.2.2 p.1.1)
def probeMark (w : Wires G) : Prog (Vault G ⊕ Empty) (Two Vault.Reply Nothing) Bool :=
  if marks w = [] then pure false else (fun _ => true) <$> askSec (.hedge [] (Encodable.encode (marks w))) rfl
def wireMark (k : Kit G) (α : Type) :
    Layer (Party G → Bytes) (Reply (G := G)) α (Party G → Bytes) (Vault.Reply (G := G)) Bool :=
  { wire k α with last := fun _ s => probeMark s }
def aboveMark (k : Kit G) (α : Type) :=
  (wireMark k α).comp ((vault false (Party G → Bytes) Bool).comp (core lastB))

def keysOf (s : Safe G) : Option (Bytes × Bytes) :=
  ((((Encodable.decode (α := List (ℕ × ℕ)) s.hedge.2).getD []).map fun p => (s.pairs.getD p.1 [], s.pairs.getD p.2 [])).find?
    fun q => decide (q.1 ≠ q.2))
def ptOf (K u : Bytes) : Fun := .prf K (label "echo") (encode [text "keyed", u])
def Agree (K K' : Bytes) (v v' : Stream) : Bool := decide (K ≠ K' ∧ v.read 0 32 = v'.read 0 32)
def endReal (s : Safe G) : Sf G Bool := match keysOf s with
  | none => pure false
  | some (K, K') => do
    let u ← fresh 64
    let v ← (.ask (.inr (ptOf K u)) .ret : Sf G Stream)
    let v' ← (.ask (.inr (ptOf K' u)) .ret : Sf G Stream)
    pure (Agree K K' v v')
def safeEnd (k : Kit G) : Layer (Party G → Bytes) (SecretCall.Reply (G := G)) Bool (Party G → Bytes) (KemCall.Reply (G := G)) Bool :=
  { safe k true with last := fun b s => if b then endReal s else pure false }

abbrev BoxCall := Redraw.Call Fun Bytes
abbrev BoxReply := Redraw.Call.Reply (X := Fun) (S := Bytes) Stream
abbrev Bp := Prog (BoxCall ⊕ Bytes) (Two BoxReply fun _ : Bytes => Dig)
def funBox : (f : Fun) → Bp f.Ans
  | .hash y => .ask (.inr y) .ret
  | .g w y => .ask (.inl (.ask (.g w y))) .ret
  | .prf a w y => .ask (.inl (.ask (.prf a w y))) .ret
def botLow (k : Kit G) : (y : KemCall G ⊕ Fun) → KemState G → Bp (Two KemCall.Reply Fun.Ans y × KemState G)
  | .inl r, t => KemCall.answer k false (fun _ => true) r t
  | .inr f, t => (·, t) <$> funBox f
def setLaw (K K' : Bytes) : PMF (List Fun × Bytes) :=
  (unif (Fin 64 → Fin 256)).map fun u => ([ptOf K (List.ofFn u), ptOf K' (List.ofFn u)], List.ofFn u)
def botEnd (s : Safe G) : Bp Bool := match keysOf s with
  | none => pure false
  | some (K, K') => .ask (.inl (.set (setLaw K K'))) fun z => match z with
    | none => pure false
    | some (_, u) => .ask (.inl (.ask (ptOf K u))) fun v => .ask (.inl (.ask (ptOf K' u))) fun v' => pure (Agree K K' v v')
def bot (k : Kit G) : Layer (Party G → Bytes) (SecretCall.Reply (G := G)) Bool Unit BoxReply Bool where
  σ := Safe G × KemState G
  Z := Bytes
  V _ := Dig
  ν _ := unif _
  first _ := (fun r => (r.1, ({ pk := r.1 } : Safe G), r.2)) <$> KemState.first k
  host x s := (fun r => (r.1.1, r.1.2, r.2)) <$> (s.1.answer k true x).serve (botLow k) s.2
  last b s := if b then botEnd s.1 else pure false

def MarkEq : Prop := ∀ (G : Setup) (k : Kit G) (α : Type) (A : ByteAdversary G α),
  (pass k α).chance A ≤ Game.chance ((safeEnd k).comp (kemGame k)) ((aboveMark k α).run A)
def BoxEq : Prop := ∀ (G : Setup) (k : Kit G) (C : Linking.Caller G),
  Game.chance ((safeEnd k).comp (kemGame k)) C ≤ (Redraw.game Stream false 1 (1 / 2 ^ 512)).chance ((bot k).run C)
def BoxNew : Prop := ∀ (G : Setup) (k : Kit G) (C : Linking.Caller G),
  (Redraw.game Stream true 1 (1 / 2 ^ 512)).chance ((bot k).run C) ≤ 1 / 2 ^ 256
def MarkCounts : Prop := ∀ (G : Setup) (k : Kit G) (α : Type), k.Ok → ∀ (A : ByteAdversary G α) (v : Gains) (M : ℕ),
  v.Bounds isOra A → Sends isOra A M →
  (((v.under (2 * ·) (2 ^ 3 * (M + 2))).under id 0).under (max · 1) 0).Bounds Linking.Sec.isOra ((aboveMark k α).run A) ∧
  Sends Linking.Sec.isOra ((aboveMark k α).run A) (2 ^ 30 * (M + 2))
def BotSteps : Prop := ∀ (G : Setup) (k : Kit G), k.Ok →
  (bot k).Profile Linking.Sec.isOra (· matches .ask _) (max · 1) ∧
  (bot k).Steps Linking.Sec.isOra (onBelow (· matches .ask _)) (fun _ => True) (2 ^ 7)

end MoulinMajority.ByteMove
