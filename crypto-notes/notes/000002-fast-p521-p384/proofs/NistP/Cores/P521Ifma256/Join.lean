import NistP.Cores.Glue.Sound
import NistP.Arith.CertSound
/-! # The relations of a list of stages: one stage of indices, then stages that run programs -/
namespace NistP.Cores
open Isa NistP.Arith NistP.Arith.Glue

/-- Stage 0 has the relation `D`; stage `i + 1` runs program `i`. -/
def stageRel {m : Nat} (D : List (ZMod m) → List (ZMod m) → Prop) (progs : List Slp) :
    Nat → List (ZMod m) → List (ZMod m) → Prop
  | 0 => D
  | i + 1 => fun a b => b = (progs.getD i default).eval a

def Runs (F : Calls) (m : Nat) (e : Stage × Slp) : Prop :=
  Meets m e.1.i e.1.o (e.1.src.fn F) fun a b => b = e.2.eval a

theorem stages_meet {F : Calls} {m : Nat} {d : Stage} {D} {l : List (Stage × Slp)}
    (hd : Meets m d.i d.o (d.src.fn F) D) (hl : ∀ e ∈ l, Runs F m e) (id : Nat) (g : Stage)
    (h : (d :: l.map (·.1))[id]? = some g) : Meets m g.i g.o (g.src.fn F) (stageRel D (l.map (·.2)) id) := by
  cases id with
  | zero => cases h; exact hd
  | succ i =>
    simp only [List.getElem?_cons_succ, List.getElem?_map, Option.map_eq_some_iff] at h
    obtain ⟨e, he, rfl⟩ := h
    have := hl e (List.mem_of_getElem? he)
    simpa [stageRel, he, Runs] using this

theorem runs_call {F : Calls} {s : Spec} {f g : Fn} {id : Nat} (h : s.Holds (f.eval F) (f.Pre F)) (e : Exact F id g)
    (same : g = f) : Runs F s.m (⟨s.inp, s.out, .call id⟩, s.prog) :=
  (h.exact (same ▸ e)).refines.meets

theorem runs_part {F : Calls} {s : Spec} {f : Fn} {c : List Arith.Cmd × Final} (h : check s [] f c.1 c.2 = true) :
    Runs F s.m (⟨s.inp, s.out, .part f⟩, s.prog) :=
  (check_sound F s [] f c.1 c.2 calls_nil h).refines.meets

theorem all_nil {F m} : ∀ e ∈ ([] : List (Stage × Slp)), Runs F m e := fun _ h => nomatch h
theorem all_cons {F m e l} (h : Runs F m e) (t : ∀ x ∈ l, Runs F m x) : ∀ x ∈ e :: l, Runs F m x :=
  List.forall_mem_cons.2 ⟨h, t⟩

end NistP.Cores
