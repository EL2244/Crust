import Gyre.Async.Proof.Runs.RunDef

set_option linter.unusedSectionVars false

noncomputable section
namespace Gyre.Async
namespace JoinRun

variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A]
variable {c : Ctx K A ℕ}

def nOf (i : ℕ) : List ℕ := [i % 4 + 1]

def Four (s : Sid ℕ A) : Prop := s.n = 4 ∧ s.f = 1 ∧ s.members = [1, 2, 3, 4]

section Positions

variable {s : Sid ℕ A} (h4 : Four s)
include h4

theorem four_nOk {i : ℕ} (hi : i ∈ [1, 2, 3, 4]) : nOk s i (nOf i) = true := by
  obtain ⟨hn, hf, hm⟩ := h4
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl <;> simp [nOk, memberSet, nOf, hm, hf]

end Positions

theorem getD_map_idxOf {α β : Type} [DecidableEq α] [Zero β] {l : List α} {a : α} (h : a ∈ l) (f : α → β) :
    (l.map f).getD (l.idxOf a) 0 = f a := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_idxOf h]
  simp

def hdOf (c : Ctx K A ℕ) (s : Sid ℕ A) (i : ℕ) (v : A) (sh : Share A) : Header ℕ A :=
  c.mkHeader s i [] (nOf i) (constKeys s v) sh

def itemOf (c : Ctx K A ℕ) (s : Sid ℕ A) (i : ℕ) (v : A) (sh : Share A) (l : ℕ) : List A :=
  c.mkItem s i [] (nOf i) (constKeys s v) sh l

@[simp] theorem hdOf_prev (s : Sid ℕ A) (i : ℕ) (v : A) (sh : Share A) : (hdOf c s i v sh).prev = [] := rfl
@[simp] theorem hdOf_N (s : Sid ℕ A) (i : ℕ) (v : A) (sh : Share A) : (hdOf c s i v sh).N = nOf i := rfl
@[simp] theorem hdOf_b (s : Sid ℕ A) (i : ℕ) (v : A) (sh : Share A) : (hdOf c s i v sh).b = 1 := rfl

end JoinRun
end Gyre.Async
