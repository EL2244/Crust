import Refine.MoulinMajorityFull.Proof.ClaimStopsBound
open Common Common.ReprogramMany MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Moulin.Proof Common
open scoped ENNReal
variable {G : Setup} {α β γ : Type}

abbrev FCall := Call Bytes (Fin 3 → Sixty)
abbrev FReply := Call.Reply (X := Bytes) (S := Fin 3 → Sixty) MoulinMajority.Stream
abbrev FAll := FCall ⊕ Point
abbrev FAns := Two FReply Point.Ans

def srcInput : Point → Option Bytes
  | .inr (.g l y) => if l = label "source" then some y else none
  | _ => none

def readF : Prog Point Point.Ans β → Prog FAll FAns β
  | .ret b => .ret b
  | .draw p f => .draw p fun c => readF (f c)
  | .ask (.inr (.g l y)) f => if l = label "source" then .ask (.inl (.ask y)) fun v => readF (f v)
      else .ask (.inr (.inr (.g l y))) fun v => readF (f v)
  | .ask z f => .ask (.inr z) fun v => readF (f v)
def readFlag : Prog Point Point.Ans β → Prog FAll FAns (β × Bool)
  | .ret b => .ret (b, false)
  | .draw p f => .draw p fun c => readFlag (f c)
  | .ask (.inr (.g l y)) f => if l = label "source" then
        .ask (.inl (.ask y)) fun v => (fun r => (r.1, decide (Blank v) || r.2)) <$> readFlag (f v)
      else .ask (.inr (.inr (.g l y))) fun v => readFlag (f v)
  | .ask z f => .ask (.inr z) fun v => readFlag (f v)

def setDist {P : ProgFed G α} (src : Move G → P.σ → (Fin 3 → Sixty) → List Point) (x : Move G) (t : P.σ) :
    PMF (List Bytes × (Fin 3 → Sixty)) :=
  (PMF.uniformOfFintype (Fin 3 → Sixty)).map fun u => ((src x t u).filterMap srcInput, u)

def idleF : (x : Move G) → Prog FAll FAns x.Reply
  | .ora z => readF (call (Q := Point) (R := Point.Ans) (.inl z))
  | .fn f => readF (call (Q := Point) (R := Point.Ans) (.inr f))
  | .committee .. => pure false
  | .spawn .. => pure false
  | .ask .. => pure (.word false)

def toFresh (k : Kit G) (P : ProgFed G α) (src : Move G → P.σ → (Fin 3 → Sixty) → List Point) :
    Common.Relay (Frame.Reply (Move.Reply (G := G)) (Party G → Bytes) (α := α)) FReply where
  σ := Option P.σ × Bool
  Z := Point
  V := Point.Ans
  ν := Point.dist
  start := (none, false)
  answer
    | .start, st => .draw (PMF.uniformOfFintype (Party G → Dig)) fun s =>
        (fun t => (fun j => (k.K.gen (s j)).1, (some t, st.2))) <$> readF (P.first s)
    | .call x, (some t, b) => if x.isOra then (fun r => (r.1, (some r.2, b))) <$> readF (P.step x 0 t)
        else .ask (.inl (.set (setDist src x t))) fun z =>
          (fun r => (r.1.1, (some r.1.2, b || r.2))) <$> readFlag (P.step x z.2 t)
    | .call x, (none, b) => (·, (none, b)) <$> idleF x
    | .finish _, st => pure (st.2, st)
end Refine.MoulinMajorityFull
