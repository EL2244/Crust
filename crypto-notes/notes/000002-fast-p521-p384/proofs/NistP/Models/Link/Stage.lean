import NistP.Models.Link.Sound
import NistP.Models.Link.Flatten
/-! # A rule for one stage that runs a program -/
namespace NistP.Link
open NistP.Arith.Net

/-- One step of stage 0 on all inputs, and its results. -/
def alone (nIn nOut : Nat) : List FStep := [⟨0, (List.range nIn).map Lin.var, nIn, nOut⟩]

def results (nIn nOut : Nat) : List Lin := (List.range nOut).map fun i => Lin.var (nIn + i)

/-- The rule holds of the program; `acts` follow the equations of its lines, `first` precede them. -/
def Spec.checkProg (sp : Spec) (c : Cfg) (p : Slp) (acts : List Act) (first : List Act := []) : Bool :=
  sp.check { c with progs := [(0, p)] } (fun _ _ => [.inline :: acts]) first [] (alone sp.nArg sp.nOut)
    (results sp.nArg sp.nOut)

/-- A product that is only formed, so that its factors are known. -/
def product : Rule := .virt ⟨2, [.mul (.var 0) (.var 1)], [2]⟩ { nArg := 2, nOut := 1, post := [] }

variable {m : Nat} [Fact m.Prime] {A : Type} [AddCommGroup A] {I : Interp A (ZMod m)} {x : Nat}

theorem Spec.Sound.imp {sp : Spec} {R S : List (ZMod m) → List (ZMod m) → Prop} (h : sp.Sound I x R)
    (i : ∀ a b, a.length = sp.nArg → b.length = sp.nOut → S a b → R a b) : sp.Sound I x S :=
  fun a g b P y h1 h2 h3 h4 h5 h6 => h a g b P y h1 h2 h3 h4 h5 (i a b h1 h3 h6)

theorem product_sound {R} : product.Sound I x R := fun _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨[], rfl, fun _ h => by cases h⟩

omit [Fact m.Prime] in
theorem rel_alone {R : Nat → List (ZMod m) → List (ZMod m) → Prop} {a b : List (ZMod m)} (h : R 0 a b) :
    Rel R (alone a.length b.length) (results a.length b.length) a b := by
  have ha : a = (List.range a.length).map fun i => (a ++ b).getD i 0 := by
    apply List.ext_getElem (by simp)
    intro i h1 _
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h1, h1]
  have hb : b = (List.range b.length).map fun i => (a ++ b).getD (a.length + i) 0 := by
    apply List.ext_getElem (by simp)
    intro i h1 _
    simp [List.getD_eq_getElem?_getD, h1]
  refine ⟨fun i => (a ++ b).getD i 0, ha, fun f hf => ?_, ?_⟩
  · obtain rfl := List.mem_singleton.1 hf
    simp only [FStep.Holds, List.map_map, Function.comp_def, Lin.eval_var, List.range'_eq_map_range]
    rwa [← ha, ← hb]
  · simpa only [results, List.map_map, Function.comp_def, Lin.eval_var] using hb

/-- STATUS: If the checker accepts a rule for a program, and the laws and the rules that it uses (rules about programs, right
for all relations of stages) hold, the rule is right for every run of the program. -/
theorem Spec.checkProg_sound {sp : Spec} {c : Cfg} {p : Slp} {acts first : List Act}
    (h : sp.checkProg c p acts first = true) (L : Laws c I) (hr : ∀ y R, ∀ r ∈ c.rules, r.Sound I y R) : sp.Sound I x fun a b => p.eval a = b := by
  refine (Spec.check_sound (R := fun _ a b => p.eval a = b) h ⟨L.hm, L.eq, L.nz, L.pnz, L.fin, L.ord⟩
    fun y _ => ⟨hr y _, fun e he a b r => ?_⟩).imp fun a b ha hb r => ?_
  · obtain rfl := List.mem_singleton.1 he; exact r
  · rw [← ha, ← hb]; exact rel_alone r

end NistP.Link
