import NistP.Small.Aeneas.Portable.Ops
import NistP.Kernel.For.Small
/-! # The runs in the form of loops, for the kernel -/
namespace NistP.Small.Aeneas.Port
open NistP.SmallBase.Trace NistP.Kernel Isa.Kernel
variable {look : Atom → Option Nat} {back : Nat → Option Atom} {E : Env}

def next (E : Env) (look : Atom → Option Nat) (back : Nat → Option Atom) : List Op × Sym → Option (List Op × Sym)
  | ([], _) => none
  | (o :: r, s) => (step E look back s o).map (r, ·)

theorem iter_steps : ∀ {l s x}, iter (next E look back) l.length (l, s) = some x → steps E look back l s = some x.2
  | [], _, _, h => by cases h; rfl
  | o :: r, s, x, h => by
    simp only [List.length_cons, iter, next, steps] at h ⊢
    cases e : step E look back s o <;> rw [e] at h
    · cases h
    · exact iter_steps h

@[kernel_rule] theorem steps_rule {l s x r} (h : iter (next E look back) l.length (l, s) = some x) (k : some x.2 = r) :
    steps (m := Option) E look back l s = r := k ▸ iter_steps h

def link (E : Env) (look : Atom → Option Nat) (back : Nat → Option Atom) : List (List Nat × List Arg) × Sym × List DT → Option (List (List Nat × List Arg) × Sym × List DT)
  | ([], _) => none
  | (x :: l, s, v) => (chain look back E [x] s).map fun y => (l, y.1, y.2.reverseAux v)

theorem chain_cons (x l s) : chain look back E (x :: l) s = (chain look back E [x] s).bind fun y => (chain look back E l y.1).map fun r => (r.1, y.2 ++ r.2) := by
  simp [chain, Option.bind_assoc, Option.map_eq_bind, Function.comp_def]

theorem iter_chain : ∀ {l s v x}, iter (link E look back) l.length (l, s, v) = some x →
    ∃ w, chain look back E l s = some (x.2.1, w) ∧ x.2.2.reverse = v.reverse ++ w
  | [], _, _, _, h => by cases h; exact ⟨[], rfl, by simp⟩
  | a :: l, s, v, x, h => by
    simp only [List.length_cons, iter, link] at h
    rw [chain_cons]
    cases e : chain look back E [a] s <;> rw [e] at h
    · cases h
    · obtain ⟨w, h1, h2⟩ := iter_chain h
      exact ⟨_, by simp [h1]; rfl, by simp [h2, List.reverseAux_eq]⟩

def whole (E : Env) (look : Atom → Option Nat) (back : Nat → Option Atom) (l : List (List Nat × List Arg)) (s : Sym) : Option (Sym × List DT) :=
  (iter (link E look back) l.length (l, s, [])).map fun x => (x.2.1, x.2.2.reverse)

theorem chain_of {l s r} (h : whole E look back l s = some r) : chain look back E l s = some r := by
  obtain ⟨x, e, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨w, h1, h2⟩ := iter_chain e
  simp [h1, h2]

/-- writerOk with the chain as a loop. -/
def writerOk' (D : Dump) (i : Nat) (A : Atoms) : Bool :=
  let E := env D (writing i)
  A.ordered && ((enters E A.look A.back (writing i).small (writing i).before (start D E.p [])).bind (whole E A.look A.back (D.pieces i))).any
    fun r => fits noNeed [] (Expect.writer (sig A 4) D.consts i) (.ret r.1.needs r.2)

theorem writerOk_of {D i A} (h : writerOk' D i A) : writerOk D i A := by
  simp only [writerOk', writerOk, writerTree, Bool.and_eq_true, Option.any_eq_true, Option.bind_eq_some_iff, Option.bind_eq_bind, Option.pure_def] at h ⊢
  obtain ⟨o, r, ⟨s, e, w⟩, f⟩ := h
  exact ⟨o, _, ⟨s, e, r, chain_of w, rfl⟩, f⟩

end NistP.Small.Aeneas.Port
