import NistP.Small.Text.Kernel
import NistP.Small.Check.AnyIR
/-! # Refusals for all wrong stamps, and pace as a function on words -/
namespace NistP.Small.Clang
open Isa NistP.Word Isa.Word NistP.Edge NistP.Edge.Sym NistP.Small.Text
open NistP.SmallBase.Words.Modulus (Gives)

/-- Whenever input j is not v, the call ends with these results. -/
def Refuses (P : Program) (u : Sum) (j v : ℕ) (g : Fn) : Prop :=
  SmallBase.Words.ActsOn P u (fun x => x.getD j 0 ≠ .ofNat 64 v) fun x y => y = g.eval ⟨fun _ _ => [], fun _ _ => True⟩ x

/-- STATUS: if the check on the path passes, the call is refused for all other words than v. -/
theorem refuses_all {P u j v n l} (lt : below n l = true) (c : Walks P rules [] u (differs j v l)) : Refuses P u j v ⟨n, [], l⟩ := by
  obtain ⟨ws, _, w, c⟩ := c
  simp only [differs, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, sameNodes_iff, Nat.blt_eq] at c
  obtain ⟨z, hz, ⟨⟨⟨e, jl⟩, test⟩, o⟩, b⟩ := c
  intro Y m args x ld I pw ne
  let F : Calls := ⟨fun _ _ => [], fun _ _ => True⟩
  have g := (w z hz).good (F := F) (Y := Y) (fun _ _ => trivial) rules_ok (by simp)
  have inp : z.at F x j = x.getD j 0 := Fn.nodes_in F z.fn x j jl
  obtain ⟨i, t, S⟩ : ∃ i, z.tests = [.n i] ∧ z.at F x i ≠ 0 := by
    rcases test with ⟨s, hs, t, q⟩ | ⟨rfl, t⟩
    · have S := g.sats x s hs
      rw [Isa.Sym.Stmt.eq_of_same q] at S
      simp only [Stmt.Sat, Atom.eval, Isa.Op.eval, inp] at S
      exact ⟨_, t, S ▸ fun h => ne (by simpa using h)⟩
    · exact ⟨_, t, inp ▸ ne⟩
  have k := g.tests.2 x
  simp only [e, t, List.length_singleton, List.map_cons, List.map_nil, den] at k
  refine (g.follows m args x ld I pw fun y hy => ?_).mono fun _ m' ⟨a1, a2, y, ey, r⟩ => ⟨a1, a2, y, ey.symm.trans ?_, r⟩
  · rw [e, ← List.take_append_drop 1 (z.fn.eval F x), k] at hy
    obtain rfl : y = (z.at F x i, true) := by simpa using hy
    simpa only [iff_true] using S
  · rw [e, List.length_singleton, Fn.eval, Fn.eval, ← List.map_drop, show z.fn.outs.drop 1 = l from o]
    exact List.map_congr_left fun a ha => (Atom.eval_congr (τ := (x.getD · 0)) (Fn.nodes_in F z.fn x) (List.all_eq_true.1 (below_all b) a ha)).trans
      (Atom.eval_congr (τ := (x.getD · 0)) (Fn.nodes_in F ⟨n, [], l⟩ x) (List.all_eq_true.1 (below_all lt) a ha)).symm

def withPace (T : Table) : Table := T ++ [some paceFn]

theorem gives_less {F : Calls} {T} (G : Gives F (withPace T)) : Gives F T := fun j g e => G j g (by
  have lt : j < T.length := by by_contra c; simp [List.getElem?_eq_none (Nat.le_of_not_lt c)] at e
  rwa [withPace, List.getElem?_append_left lt])

theorem pace_units {P T t} (w : wfTable 0 (withPace T) = true) (c : checkJobs (base P) (withPace T) [] (paceJobs t) = true) : Units P (withPace T) (paceJobs t) :=
  ⟨w, fun _ M Y j hj => checkJobs_sound (X := Y) ⟨rfl, rfl, rules_ok⟩ M (by simp) c j hj⟩

end NistP.Small.Clang
