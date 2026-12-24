import Sponge.Mid
import Sponge.FiveStmt
/-! Definitions for the proof: walks, histories, the simulator that stops at a collision, and the completed distinguisher. -/
namespace Threshold.Sponge.Five
open Skel Classical
open E2E (Y bytesOf unifT)

variable (next : Rule) (New : Test) (fit : XQ → Prop)
/-- The bytes of the oracles that a node reveals. -/
def shows (n : St × List Bytes) : List (XQ × Fin 256) := match parse n.2 with
  | some (d, M, i) => (List.range (rate d M)).map fun k => ((d, M, rate d M * i + k), n.1 (.ofNat 200 k))
  | none => []
def _root_.Threshold.Sponge.Sim.asked5 (s : Sim) : List (XQ × Fin 256) := s.nodes.flatMap shows
/-- The history can come from the simulator that stops, under the oracle O. -/
def Fits (T : List (St × St)) (O : XQ → Y) : His → Prop
  | [] => True
  | (.inl p, .inl y) :: h => O p = y ∧ Fits T O h
  | (.inr p, .inr a) :: h => (∀ b, (replay next T h).known p = some b → a = b) ∧ (replay next T h).Fresh New p a ∧
      (∀ c ∈ ((replay next T h).add next p a).asked5, byteAt O c.1 = c.2) ∧ Fits T O h
  | _ => False
def Complete (h : His) : Prop :=
  ∀ d M j a, (.inl (d, M, j), a) ∈ h → fit (d, M, j) ∧ Chain h zero (path (d, M, (64 * j + 63) / rate d M))
/-- What the count of weights asks of a rule and its test. -/
structure Sound (T : List (St × St)) : Prop where
  start : (Sim.start T).asked5 = []
  table : ∀ O h, Fits next New T O h → ((replay next T h).pairs.map (·.1)).Nodup ∧ ((replay next T h).pairs.map (·.2)).Nodup ∧
    T <:+ (replay next T h).pairs ∧ ((replay next T h).asked5.map (·.1)).Nodup
  real : ∀ O h π, Fits next New T O h → Complete fit h → Holds (replay next T h).pairs π → ∀ e ∈ h, world π e.1 = e.2

/-- The simulator stops at a collision. -/
noncomputable def both' (s : Sim) : XQ ⊕ PQ → Orc ((Y ⊕ St) × Sim)
  | .inl p => .ask p fun y => .ret (.inl y, s)
  | .inr p => (s.step5 next p).bind fun r => if s.Fresh New p r.1 then .ret (.inr r.1, r.2) else Prog.fail
noncomputable def sysR (T : List (St × St)) : Sys (XQ ⊕ PQ) (Y ⊕ St) := ⟨St → St, perms T, fun π q => .pure (world π q, π)⟩
noncomputable def sysI (T : List (St × St)) : Sys (XQ ⊕ PQ) (Y ⊕ St) :=
  ⟨Sim × Table XQ Y, .pure (.start T, []), Prog.wrap (both next) (lazy (MM.univ Y))⟩
noncomputable def sysJ (T : List (St × St)) : Sys (XQ ⊕ PQ) (Y ⊕ St) :=
  ⟨Sim × Table XQ Y, .pure (.start T, []), Prog.wrap (both' next New) (lazy (MM.univ Y))⟩

/-- All queries to the functions fit, and N calls give their chunks and those of l. -/
def Reach (N : Nat) : Dis → List XQ → Prop
  | .ret _, _ => True
  | .ask (.inl p) k, l => fit p ∧ Covered (p :: l) N ∧ ∀ a, Reach N (k a) (p :: l)
  | .ask (.inr _) k, l => ∀ a, Reach N (k a) l
  | .coin _ k, l => ∀ b, Reach N (k b) l
/-- What stopping costs. -/
def Stops (term : Nat → Nat → Rat) : Prop := ∀ T (D : Dis) N, Start T → D.Budget isPerm N → Reach fit N D [] →
  Close (term T.length N) (D.out (sysI next T)) (D.out (sysJ next New T))
def finish (b : Bool) : List XQ → Dis
  | [] => .ret b
  | c :: C => chain (finish b C) zero (path (c.1, c.2.1, (64 * c.2.2 + 63) / rate c.1 c.2.1))
noncomputable def close (b : Bool) (l : List XQ) (n : Nat) : Dis := if h : Covered l n then finish b h.choose else .ret false
/-- D, cut where it would pass its means, and with the calls for all its chunks before it ends. -/
noncomputable def prime : Dis → List XQ → Nat → Dis
  | .ret b, l, n => close b l n
  | .ask (.inl p) k, l, n =>
    if fit p ∧ Covered (p :: l) n then .ask (.inl p) fun a => prime (k a) (p :: l) n else close false l n
  | .ask (.inr p) k, l, n => if 1 ≤ n ∧ Covered l (n - 1) then .ask (.inr p) fun a => prime (k a) l (n - 1) else close false l n
  | .coin d k, l, n => .coin (whole d) fun | some b => prime (k b) l n | none => close false l n
end Threshold.Sponge.Five
