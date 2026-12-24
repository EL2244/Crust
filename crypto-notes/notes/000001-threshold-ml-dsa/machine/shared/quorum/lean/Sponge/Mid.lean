import Sponge.Stmt
import Oracle.Under
import Model.Skel.Conc
/-! Definitions for the proof: walks, histories, the simulator that stops at a collision, and the completed distinguisher. -/
namespace Threshold.Sponge
open Skel Classical
open E2E (Y bytesOf unifT)

def zero : St := fun _ => 0
def walk (π : St → St) (s : St) (p : List Bytes) : St := p.foldl (fun s b => π (mix s b)) s
/-- Byte p of the output of d on M. -/
def byteAt (O : XQ → Y) : XQ → Fin 256 := fun (d, M, p) => O (d, M, p / 64) (.ofNat 64 (p % 64))
/-- π is a permutation that holds the pairs L. -/
def Holds (L : List (St × St)) (π : St → St) : Prop := (∀ x y, π x = π y → x = y) ∧ ∀ e ∈ L, π e.1 = e.2

abbrev His := Hist (XQ ⊕ PQ) (Y ⊕ St)
/-- The call is in the table. -/
noncomputable def Sim.known (s : Sim) : PQ → Option St
  | (true, x) => (s.pairs.find? (·.1 = x)).map (·.2)
  | (false, y) => (s.pairs.find? (·.2 = y)).map (·.1)
/-- New s p a: the answer a to the new call p meets nothing that it must not meet. -/
abbrev Test := Sim → PQ → St → Prop
variable (next : Rule) (New : Test) (fit : XQ → Prop)
def Sim.Fresh (s : Sim) (p : PQ) (a : St) : Prop := (s.known p).isSome ∨ New s p a
/-- The state after the answer a. -/
noncomputable def Sim.add (s : Sim) (p : PQ) (a : St) : Sim :=
  if (s.known p).isSome then s else match p with
  | (true, x) => match next s x with
    | none => { s with pairs := (x, a) :: s.pairs }
    | some q => ⟨(x, a) :: s.pairs, (a, q) :: s.nodes⟩
  | (false, y) => { s with pairs := (a, y) :: s.pairs }
/-- The bytes of the oracles that a node reveals. -/
def shows (n : St × List Bytes) : List (XQ × Fin 256) := match parse n.2 with
  | some (d, M, i) => (List.range (rate d)).map fun k => ((d, M, rate d * i + k), n.1 (.ofNat 200 k))
  | none => []
def Sim.asked (s : Sim) : List (XQ × Fin 256) := s.nodes.flatMap shows
noncomputable def replay (T : List (St × St)) : His → Sim
  | [] => .start T
  | (.inr p, .inr a) :: h => (replay T h).add next p a
  | _ :: h => replay T h
/-- The history can come from the simulator that stops, under the oracle O. -/
def Fits (T : List (St × St)) (O : XQ → Y) : His → Prop
  | [] => True
  | (.inl p, .inl y) :: h => O p = y ∧ Fits T O h
  | (.inr p, .inr a) :: h => (∀ b, (replay next T h).known p = some b → a = b) ∧ (replay next T h).Fresh New p a ∧
      (∀ c ∈ ((replay next T h).add next p a).asked, byteAt O c.1 = c.2) ∧ Fits T O h
  | _ => False
/-- The calls along the blocks p from s on are in the history. -/
def Chain (h : His) : St → List Bytes → Prop
  | _, [] => True
  | s, b :: p => ∃ y, (.inr (true, mix s b), .inr y) ∈ h ∧ Chain h y p
def Complete (h : His) : Prop :=
  ∀ d M j a, (.inl (d, M, j), a) ∈ h → fit (d, M, j) ∧ Chain h zero (path (d, M, (64 * j + 63) / rate d))
/-- An answer of the wrong kind. -/
def Wrong (h : His) : Prop := ∃ p y, (.inr p, .inl y) ∈ h
/-- What the count of weights asks of a rule and its test. -/
structure Sound (T : List (St × St)) : Prop where
  start : (Sim.start T).asked = []
  table : ∀ O h, Fits next New T O h → ((replay next T h).pairs.map (·.1)).Nodup ∧ ((replay next T h).pairs.map (·.2)).Nodup ∧
    T <:+ (replay next T h).pairs ∧ ((replay next T h).asked.map (·.1)).Nodup
  real : ∀ O h π, Fits next New T O h → Complete fit h → Holds (replay next T h).pairs π → ∀ e ∈ h, world π e.1 = e.2

/-- The simulator stops at a collision. -/
noncomputable def both' (s : Sim) : XQ ⊕ PQ → Orc ((Y ⊕ St) × Sim)
  | .inl p => .ask p fun y => .ret (.inl y, s)
  | .inr p => (s.step next p).bind fun r => if s.Fresh New p r.1 then .ret (.inr r.1, r.2) else Prog.fail
noncomputable def sysR (T : List (St × St)) : Sys (XQ ⊕ PQ) (Y ⊕ St) := ⟨St → St, perms T, fun π q => .pure (world π q, π)⟩
noncomputable def sysI (T : List (St × St)) : Sys (XQ ⊕ PQ) (Y ⊕ St) :=
  ⟨Sim × Table XQ Y, .pure (.start T, []), Prog.wrap (both next) (lazy (MM.univ Y))⟩
noncomputable def sysJ (T : List (St × St)) : Sys (XQ ⊕ PQ) (Y ⊕ St) :=
  ⟨Sim × Table XQ Y, .pure (.start T, []), Prog.wrap (both' next New) (lazy (MM.univ Y))⟩

/-- All histories at which T ends, after h, have the property P. -/
def Leaves {Q A α : Type} (P : Hist Q A → Prop) : Prog Q A α → Hist Q A → Prop
  | .ret _, h => P h
  | .ask q k, h => ∀ a, Leaves P (k a) ((q, a) :: h)
  | .coin _ k, h => ∀ b, Leaves P (k b) h
/-- No path is lost. -/
def Total {Q A α : Type} : Prog Q A α → Prop
  | .ret _ => True
  | .ask _ k => ∀ a, Total (k a)
  | .coin d k => d.mass = 1 ∧ ∀ b, Total (k b)
/-- All queries to the functions fit, and N calls give their chunks and those of l. -/
def Reach (N : Nat) : Dis → List XQ → Prop
  | .ret _, _ => True
  | .ask (.inl p) k, l => fit p ∧ Covered (p :: l) N ∧ ∀ a, Reach N (k a) (p :: l)
  | .ask (.inr _) k, l => ∀ a, Reach N (k a) l
  | .coin _ k, l => ∀ b, Reach N (k b) l
/-- What stopping costs. -/
def Stops (term : Nat → Nat → Rat) : Prop := ∀ T (D : Dis) N, Start T → D.Budget isPerm N → Reach fit N D [] →
  Close (term T.length N) (D.out (sysI next T)) (D.out (sysJ next New T))
/-- The calls along the blocks p from s on, then k. -/
def chain (k : Dis) : St → List Bytes → Dis
  | _, [] => k
  | s, b :: p => .ask (.inr (true, mix s b)) fun | .inr y => chain k y p | .inl _ => .ret false
def finish (b : Bool) : List XQ → Dis
  | [] => .ret b
  | c :: C => chain (finish b C) zero (path (c.1, c.2.1, (64 * c.2.2 + 63) / rate c.1))
/-- The law d, with none for the mass that it lacks. -/
def whole {β : Type} (d : Dist β) : Dist (Option β) where
  atoms := (none, 1 - d.mass) :: d.atoms.map fun a => (some a.1, a.2)
  nn := List.forall_mem_cons.2 ⟨by have := d.mass_le_one; show 0 ≤ 1 - d.mass; grind, fun p hp => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hp; exact d.nn a ha⟩
  le1 := by
    have : d.mass = lsum d.atoms (·.2) := lsum_congr fun _ _ => Rat.mul_one _
    rw [lsum_cons, lsum_map, this]; show 1 - _ + lsum d.atoms (·.2) ≤ 1; grind
noncomputable def close (b : Bool) (l : List XQ) (n : Nat) : Dis := if h : Covered l n then finish b h.choose else .ret false
/-- D, cut where it would pass its means, and with the calls for all its chunks before it ends. -/
noncomputable def prime : Dis → List XQ → Nat → Dis
  | .ret b, l, n => close b l n
  | .ask (.inl p) k, l, n =>
    if fit p ∧ Covered (p :: l) n then .ask (.inl p) fun a => prime (k a) (p :: l) n else close false l n
  | .ask (.inr p) k, l, n => if 1 ≤ n ∧ Covered l (n - 1) then .ask (.inr p) fun a => prime (k a) l (n - 1) else close false l n
  | .coin d k, l, n => .coin (whole d) fun | some b => prime (k b) l n | none => close false l n
end Threshold.Sponge
