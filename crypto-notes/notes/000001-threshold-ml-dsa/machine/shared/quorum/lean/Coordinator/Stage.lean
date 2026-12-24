import Moulin.Stmt
/-! A coordinator that follows its code, on ideal links: each honest party takes the calls for it in order, on one store. The adversary sees
all, answers for the corrupt parties, and decides when an answer comes. -/
namespace Threshold.Moulin.Out
open Skel hiding upd
open Classical
open E2E (Y upd)

/-- The entries of a coordinator: the start, an answer, a wave, and the call for one position. -/
structure Coordinator where
  («open» take next call : Lang.Proc)
/-- The store of the coordinator, the state of the parties, the calls on their way, the good parties, whether a call has faulted, the last
report, and the numbers of waves at which no call for a good party was on its way and of waves after a deadline. -/
structure Stage (τ : Type) where
  phaseCoord : Lang.Store
  side : τ
  queue : Nat → List Bytes
  good : List Nat
  flag : Bool
  told : Bytes := []
  (full lates : Nat := 0)
inductive Move where
  | xof (p : XQ)
  /-- a corrupt party answers; an honest one takes its next call, declines it with an empty answer, or is slow from then on -/
  | hand (k : Nat) (a : Octets)
  | take (k : Nat)
  | skip (k : Nat)
  | drop (k : Nat)
  /-- a wave; the first byte is 1 if the deadline has passed, and byte k + 1 goes with the call for position k -/
  | next (hint : Octets)
def Move.isXof : Move → Nat | .xof _ => 1 | _ => 0
def Move.isCall : Move → Nat | .xof _ => 0 | _ => 1
def wrong {σ : Type} (l : List (Ev σ)) : Prop := l.any (·.isFault) ∨ ¬ orderly l
def heard {σ : Type} (l : List (Ev σ)) : Bytes := ((replies l).headD ([], [])).1

/-- How the entries of the coordinator run: by their text, unless a statement names another way. -/
abbrev Runner := Lang.Proc → List Bytes → Orc (List (Ev Lang.Store))
variable {τ : Type} (R : Coordinator) (serve : τ → Nat → Bytes → Orc (Bytes × τ × Bool)) (w : Nat) (hon : Nat → Prop) (s : Stage τ)
noncomputable def Stage.run (p : Lang.Proc) (a b : Bytes) (c d : Bytes := []) (x : Runner := Lang.Proc.events) : Orc (Bytes × Stage τ) :=
  (x p [s.phaseCoord.1, s.phaseCoord.2, a, b, c, d]).map fun l => (heard l, { s with phaseCoord := (stored l).getD s.phaseCoord, flag := s.flag || wrong l })
/-- A party is good until it declines a call, gives no bytes on a request (entry 7), or has a call on its way at a deadline. serve
gives the answer, the new state, and whether the call has faulted. A request that the coordinator adds counts as a fault. -/
noncomputable def move (m : Move) (x : Runner := Lang.Proc.events) : Orc ((Option Y × Stage τ) × Stage τ) :=
  let hand := fun (s : Stage τ) k a => (s.run R.take a [k % 256] [] [] x).map (·.2)
  let rest := fun k => upd s.queue k (s.queue k).tail
  let T : Orc (Stage τ) := match m with
    | .hand k a => if k < w ∧ ¬ hon k then hand s k a.nat else .ret s
    | .take k => match (s.queue k).head? with
      | some c => if hon k then (serve s.side k c).bind fun r => hand { s with
          side := r.2.1, queue := rest k, flag := s.flag || r.2.2, good := s.good.filter fun u => ¬ (u = k ∧ c.head? = some 7 ∧ r.1 = []) } k r.1
        else .ret s
      | none => .ret s
    | .skip k => if s.queue k ≠ [] then hand { s with queue := rest k, good := s.good.filter (· ≠ k) } k [] else .ret s
    | .drop k => .ret { s with good := s.good.filter (· ≠ k) }
    | .next h => let late := h.nat.headD 0 = 1; let good := s.good.filter fun k => late → s.queue k = []
      (s.run R.next [h.nat.headD 0] [] [] [] x).bind fun r => (List.range w).foldlM
        (fun s k => (s.run R.call [k, h.nat.getD (k + 1) 0] [] [] [] x).map fun c =>
          { c.2 with queue := upd s.queue k (s.queue k ++ [c.1].filter (· ≠ [])), flag := c.2.flag || c.1.head? = some 7 })
        { r.2 with told := r.1, good := good, full := s.full + if ∀ k ∈ good, s.queue k = [] then 1 else 0, lates := s.lates + if late then 1 else 0 }
    | .xof _ => .ret s
  match m with
  | .xof p => .ask p fun y => .ret ((some y, s), s)
  | _ => T.map fun s => ((none, s), s)
/-- The adversary of the stage ends with some numbers. -/
abbrev Player (τ : Type) := Prog Move (Option Y × Stage τ) (List Nat)
/-- The report names the party at position k, counts it as late, or says that it was sent its key. -/
def Stage.Names (k : Nat) : Prop := s.told.getD (4 + k) 0 ≠ 0
def Stage.Late (k : Nat) : Prop := s.told.getD (132 + k) 0 ≠ 0
def Stage.Keyed (k : Nat) : Prop := s.told.getD (388 + k) 0 ≠ 0

/-- The play A ends with a value a. Then B a, which gets the whole world with all secrets, plays the stage, and lost tells the loss. A and
B ask q queries each and make n other moves each. The chance of a loss is at most the terms of Sure and of answers that start alike. -/
def Bounded {α : Type} (code : Entry → Lang.Proc) (red : (Num → Com) → Prog (Cmd XQ) Ans α → (n k r g : Nat) → KemAdv)
    (lost : (Num → Com) → α → World Lang.Store → Player τ → Orc Bool) : Prop :=
  ∀ (W : Num → Com) (A : Prog (Cmd XQ) Ans α) (B : α → World Lang.Store → Player τ) (q n k r g : Nat) (γ : Rat), (∀ d, (W d).Fit) → Spread γ →
    q ≤ 2 ^ 251 → n ≤ 2 ^ 58 → A.Budget Cmd.isXof q → A.Budget Cmd.isCall n → A.Budget Cmd.isMake k → A.Budget Cmd.isKeyRun r →
    A.Budget Cmd.isKeygen g → (∀ a w, (B a w).Budget Move.isXof q ∧ (B a w).Budget Move.isCall n) → let all := 2 * q + 2 ^ 34 * (n + 129)
    (((A.via (step (codeMachine code) W) (start _)).bind fun s => lost W s.1 s.2 (B s.1 s.2)).run (lazy (MM.univ Y)) []).Pr (·.1) ≤
      21 / 20 * (g * tieLoss all + advKem k r (red W A n k r g) + delta γ all (n + 128) (k * r) + ((all : Rat) / 2 ^ 256 + (all : Rat) ^ 2 / 2 ^ 512)) ∧
    Prog.Budget (fun | .ek _ => 0 | _ => 1) (red W A n k r g) (2 ^ 9 * n)
end Threshold.Moulin.Out
