import NistP.Cores.P521Avx2.TowerSound
import NistP.Cores.Glue.Find
/-! # Specified functions as stages of the gluing checker -/
namespace NistP.Halves
open Isa NistP.Arith NistP.Arith.Glue

def stagesOf (l : List Item) : List Stage := l.map fun x => ⟨x.spec.inp, x.spec.out, .call x.g⟩

def progsOf (k : Nat) (l : List Item) : List (Nat × Slp) := (l.zipIdx k).map fun e => (e.2, e.1.spec.prog)

/-- Stages below `k` have the relations `S`; the others run the programs of the items. -/
def relOf {m : Nat} (k : Nat) (S : Nat → List (ZMod m) → List (ZMod m) → Prop) (l : List Item) (id : Nat)
    (a b : List (ZMod m)) : Prop :=
  if id < k then S id a b else b = (l.getD (id - k) default).spec.prog.eval a

theorem meets_all {m : Nat} {F : Calls} {S} {first : List Stage} {l : List Item}
    (h1 : ∀ id g, first[id]? = some g → Meets m g.i g.o (g.src.fn F) (S id))
    (h2 : ∀ x ∈ l, x.spec.Holds (F.fn x.g) (F.pre x.g)) (hm : l.all (·.spec.m == m) = true) :
    ∀ id g, (first ++ stagesOf l)[id]? = some g → Meets m g.i g.o (g.src.fn F) (relOf first.length S l id) := by
  intro id g e
  by_cases c : id < first.length
  · rw [List.getElem?_append_left c] at e
    exact (h1 id g e).mono fun a b _ _ h => by rw [relOf, ite_eq_left c]; exact h
  · rw [List.getElem?_append_right (by omega), stagesOf, List.getElem?_map] at e
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 e
    have mem := List.mem_of_getElem? hx
    have : x.spec.m = m := by simpa using List.all_eq_true.1 hm x mem
    subst this
    exact (h2 x mem).refines.meets.mono fun a b _ _ h => by
      rw [relOf, ite_eq_right c, List.getD, hx]; exact h

theorem progs_sound {m k : Nat} {S} {l : List Item} (hl : k + l.length ≤ 2 ^ 20) :
    ∀ e ∈ progsOf k l, ∀ a b : List (ZMod m), Glue.withPick (relOf k S l) e.1 a b → e.2.eval a = b := by
  intro e he a b h
  obtain ⟨⟨x, i⟩, hx, rfl⟩ := List.mem_map.1 he
  obtain ⟨h1, h2, h3⟩ := List.mem_zipIdx hx
  rw [Glue.withPick, ite_eq_left (by omega), relOf, ite_eq_right (by omega), List.getD, List.getElem?_eq_getElem (by omega), ← h3] at h
  exact h.symm

end NistP.Halves
