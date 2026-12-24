import Aggregate.Outer.Proof.Decoder.Top
import Aggregate.Outer.Proof.Reader.Caps
import Aggregate.Outer.Statement.Reader

namespace Aggregate.Reader.Mod
open Classical Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.Mod.Scheme
open Aggregate.Iop.CompileOuter (Words)
open Aggregate.Iop.Mod.Compiled (own kindOf pinOf)

theorem costs_all : ∀ x ∈ own, classCost 1 x.1.ly x.2 ≤ cc ∧ classCost 0 x.1.ly x.2 ≤ 241 := by
  decide +kernel

theorem costs_ok (b : Cls) (kd : Kind) (h : kindOf own b = some kd) :
    classCost 1 (pinOf own b).ly kd ≤ cc ∧ classCost 0 (pinOf own b).ly kd ≤ 241 := by
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
  have e : pinOf own b = x.1 := by rw [pinOf, hx]; rfl
  rw [e]
  exact costs_all x (List.mem_of_find?_eq_some hx)

theorem parse_costs (F : Fixed Nw) (b k : ℕ)
    (hk : ∀ (c : Cls) (kd : Kind), kindOf own c = some kd → classCost b (pinOf own c).ly kd ≤ k) (id : Val)
    (o : Given Nw) : (parse F id o).Costs (wt b) (fun _ => True) k := by
  have hb : b ≤ k := by
    obtain ⟨kd, e⟩ : ∃ kd, kindOf own 16 = some kd := ⟨_, rfl⟩
    exact (Nat.le_add_right _ _).trans (hk 16 kd e)
  refine ⟨hb, fun u => ?_⟩
  dsimp only
  split
  · cases e : kindOf own (o.bytes.headD 0) with
    | none => trivial
    | some kd =>
      have := hk _ kd e
      rw [Option.elim_some]
      refine Calls.Costs.last (fun _ => trivial) (Calls.Costs.mono (P := fun _ => True) ?_
        (Nat.le_sub_of_add_le ((Nat.add_comm _ _).le.trans this)) fun _ x => x)
      unfold outerCheck
      dsimp only
      split
      · exact Calls.Costs.last (fun _ => trivial) (spends_afterStatement b _ kd _ _)
      · trivial
  · trivial

theorem parse_calls (F : Fixed Nw) (id : Val) (o : Given Nw) :
    (parse F id o).Costs (wt 1) (fun _ => True) cc :=
  parse_costs F 1 cc (fun c kd h => (costs_ok c kd h).1) id o

end Aggregate.Reader.Mod
