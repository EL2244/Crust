import Model.AM.BPass
import Model.PE.CoreMain
import Model.PP.CoreOut
namespace E2E.AD.FB
open Lean.Grind MM Fields Classical
open E2E.PE (Plain)

noncomputable def valOf {F : Type} [Field F] (pt : Id → F) (d : Nat) (H : List Id) (s : Id → F) : F :=
  if h : ∃ x, Fit pt d H s x then choose h else 0
theorem fit_valOf {F : Type} [Field F] {pt : Id → F} {d : Nat} {H : List Id} {s : Id → F} (c : Cons pt d H s) :
    Fit pt d H s (valOf pt d H s) := by
  unfold valOf; rw [dif_pos c.fit]; exact choose_spec c.fit

theorem out_cons : StmtOut := fun R ω t c0 h k s c => by
  unfold StructKB at s; unfold ConsAll at c; rw [if_neg k] at c
  by_cases p : R.pk
  · rw [if_pos p] at c
    obtain ⟨x, y⟩ := PP.out_forms h p (c0 := c0)
    refine ⟨fun n => ?_, fun n => ?_⟩
    · obtain ⟨φ, a, b⟩ := x n
      simp only [PP.outAt_eq p, b]
      exact (PP.evA_fit (s := fun j => PP.atW R ω t j) (a := fun m => valOf ptP R.f (R.hon R.S) fun j => PP.atW R ω t j m) a
        fun m hm => fit_valOf (c.1 m (by omega))).cons
    · obtain ⟨φ, a, b⟩ := y n
      simp only [PP.outAt_eq p, b]
      exact (PP.evA_fit (s := fun j => PP.atQ R ω t j) (a := fun m => valOf ptQ R.f (R.hon R.S) fun j => PP.atQ R ω t j m) a
        fun m hm => fit_valOf (c.2 m (by omega))).cons
  · rw [if_neg p] at c s
    have : Plain R := .of_ok h p
    obtain ⟨x, y⟩ := PE.out_forms h k s
    refine ⟨fun n => ?_, fun n => ?_⟩
    · obtain ⟨w, a, b⟩ := x n
      simp only [PE.core_outAt, b]
      exact (w.fit (sh := fun v j => PE.shAtP R ω t j v) (val := fun v => valOf ptP R.f (R.hon R.S) fun j => PE.shAtP R ω t j v)
        fun v hv => by obtain ⟨m, rfl, hm⟩ := a v hv; exact fit_valOf (c.1 (.inr m) hm)).cons
    · obtain ⟨w, a, b⟩ := y n
      simp only [PE.core_outAt, b]
      exact (w.fit (sh := fun v j => PE.shAtQ R ω t j v) (val := fun v => valOf ptQ R.f (R.hon R.S) fun j => PE.shAtQ R ω t j v)
        fun v hv => by obtain ⟨m, rfl, hm⟩ := a v hv; exact fit_valOf (c.2 (.inr m) hm)).cons

end E2E.AD.FB
