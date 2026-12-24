import NistP.GoSmall.Asm.Pieces
import NistP.GoSmall.Asm.PlanesCode
import NistP.GoSmall.Check.PlanesTurns
import NistP.Kernel.All
/-! # The functions that the loops of the field planes call -/
namespace NistP.GoSmall.Asm.Planes
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word Isa.Word

def quiet : Calls := ⟨fun _ _ => [], fun _ _ => True⟩
noncomputable def given : Calls := ⟨fun i => (((table cuts).get i).getD default).eval quiet, fun _ _ => True⟩

theorem given_fn {i g} (h : (table cuts).get i = some g) : given.fn i = g.eval quiet := by simp only [given, h, Option.getD_some]

theorem inlines (h : cuts.all (·.all noAsserts) = true) : Inlines given (table cuts) := fun i g e x => by
  rw [given_fn e]
  refine noAsserts_eval ?_ _ _ x
  rw [table, Trie.get_set] at e
  split at e
  · cases e; rfl
  · rw [Trie.get_ofList] at e
    obtain ⟨o, m, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? e)
    have := List.all_eq_true.1 h o m
    cases o <;> first | rfl | exact this

theorem fence_valid {env p i} (hl : Loaded env p) (h : fenceOk p i) : (fence i).Valid env p given := by
  simp only [fenceOk, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at h
  have e : given.fn 1000 = fun _ => [] := given_fn (g := ⟨2, [], []⟩) (by rw [table, Trie.get_set, if_pos rfl])
  refine Valid.cases (fun y => decide ((fenceFn true).nodes quiet.fn y 7 = 0)) fun b => ?_
  have same (x : List W) : (fenceFn true).nodes quiet.fn ((fence i).c.pub.map (x.getD · 0)) = (fenceFn true).nodes quiet.fn x := rfl
  cases b
  · refine (check_sound (F := quiet) hl h.1 nofun).mono (fun x hx s hs => ?_) fun x _ => congrFun e _
    simp only [fenceFn, if_true, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | trivial | exact of_decide_eq_false (same x ▸ hx.2)
  · refine (check_sound (F := quiet) hl h.2 nofun).mono (fun x hx s hs => ?_) fun x _ => congrFun e _
    have z : (fenceFn true).nodes quiet.fn x 7 = 0 := of_decide_eq_true (same x ▸ hx.2)
    simp only [fenceFn, Bool.false_eq_true, if_false, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try trivial
    show Op.eval .eqz ((fenceFn true).nodes quiet.fn x 7) 0 0 ≠ 0
    rw [z]; decide

theorem relates {p T S d o k} (h : cuts.all (·.all noAsserts) = true) (ok : cutOk p T (table cuts) S d o k) : T.Relates p given S (Part given o T.state.length d) := by
  simp only [cutOk, Bool.and_eq_true] at ok
  refine ⟨_, _, ok.2, fun f q x => ?_⟩
  rw [Bool.and_eq_true] at q
  refine ⟨fun s hs => ?_, part_of (inlines h) q.2 ok.1 x⟩
  have := List.all_eq_true.1 q.1 s hs
  cases s
  exacts [trivial, trivial, trivial, trivial, nomatch this]

/-- The elements at the places have the classes and the values. -/
def Els {α : Type} (In : ℕ → List W → α → Prop) (L : ℕ) (z : List W) (l : List (ℕ × ℕ)) (vs : List α) : Prop := List.Forall₂ (fun e v => In e.2 (pick z (group L e.1)) v) l vs

end NistP.GoSmall.Asm.Planes
