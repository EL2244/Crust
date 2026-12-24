import Adaptive.ManyTest
import Adaptive.ControlsB
/-! Plays of the strong form on a small machine. -/
namespace Threshold.Moulin.Control
open Skel hiding upd
open Skel.Dist Classical
open E2E (Y)

/-- A machine that answers each call but those on the message 8, and a verifier that takes all strings of 49 bytes. -/
def loud : Machine XQ Bytes := ⟨fun _ _ => [], id, fun _ _ x => .ret [.reply (if x.msg = [8] then [] else [1]) []]⟩
def lax (_ _ s : Bytes) : Prog XQ Y (Option Bool) := .ret (some (s.length == 49))
def holder (i : Nat) : Proc Bytes := ⟨(0, i), ⟨.batch, 0, req0.task, [], [i]⟩, [], [], []⟩
def wB : World Bytes := { start Bytes with procs := [holder 0, holder 1, holder 2, ⟨(0, 0), ⟨.keygen, 0, [], [], []⟩, [], [], [5]⟩] }
def ask0 : Octets := .replicate 16 0 ++ [7]
/-- An answered request is listed; one that is refused is not, nor is help from a party that is asked to approve. -/
theorem listed_if_answered : ∀ x ∈ [(Entry.begin, 9, [((0, 1), req0, [9])]), (.begin, 8, []), (.assist, 9, [])],
    ∃ r, Surely (stepM loud (W3 []) (wB, []) (.call 1 x.1 ask0 [x.2.1])) r ∧ r.2.2 = x.2.2 := by
  have a : 1 ∈ asked ask0.nat := by decide +kernel
  have b : ask0.nat = req0.inp := by decide +kernel
  intro x m
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl <;>
  · simp only [stepM, step, wB, List.getElem?_cons_succ, List.getElem?_cons_zero, World.run, loud, Prog.map, Prog.bind]
    rw [if_pos (by decide)]
    refine ⟨_, Surely.ret, ?_⟩
    simp [begins, replies, holder, start, Proc.req, a, show Octets.nat [9] = [9] from rfl, show Octets.nat [8] = [8] from rfl]
    try (rw [b]; rfl)
def log0 : Reqs := [((0, 0), req0, [9]), ((0, 1), req0, [9]), ((0, 2), req0, [9])]
def sig (a b : Fin 256) : Octets := .replicate 48 a ++ [b]
theorem whole_wB : ¬ wB.NoGood (W3 []) ∧ wB.Born loud [] := by
  refine ⟨fun z => ?_, ⟨(0, 0), ⟨.keygen, 0, [], [], []⟩, [], [], [5]⟩, by simp [wB], rfl, rfl⟩
  have a : ∀ P ∈ wB.procs, P.said = [] ∧ P.calls = [] := by simp [wB, holder]
  obtain ⟨P, p, P', p', -, -, -, e⟩ := (needs_honest _ wB fit_none).2 (fun P p => by rw [(a P p).1]; exact List.nil_prefix) z
  exact e ((a P p).2.trans (a P' p').2.symm)
theorem end_wB {ok : Prop} {l : List Octets} {b : Bool} (h : l.Nodup) (v : ∀ x ∈ l, x.length = 49) (e : decide ok = b) :
    Surely (wonM loud lax ok ([], [9], l) (W3 [], wB, log0)) b := by
  subst e
  unfold wonM
  rw [if_neg (by simp [wB, start])]
  by_cases c : ok
  · rw [if_pos ⟨whole_wB.1, whole_wB.2, h, c⟩, decide_eq_true c]
    have : Surely (l.mapM fun x => lax [] [9] x.nat) (l.map fun _ => some true) := by
      clear h
      induction l with
      | nil => exact .ret
      | cons x l ih =>
        rw [Orc.mapM_cons', lax, show (x.nat.length == 49) = true by simp [Octets.nat, v x List.mem_cons_self]]
        exact Surely.ret.bind ((ih fun y m => v y (List.mem_cons_of_mem _ m)).map _)
    have e : ((l.map fun _ => some true).all (· != some false)) = true := List.all_eq_true.2 fun x m => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 m; rfl
    exact e ▸ this.map (·.all (· != some false))
  · rw [if_neg fun z => c z.2.2.2, decide_eq_false c]; exact .ret
/-- **After one request, one signature is excused and two win; two with one c̃ win the third game, two others do not.** -/
theorem one_request : let s : State Bytes Reqs := (W3 [], wB, log0); let o := fun l : List Octets => (([], [9], l) : Many)
    Surely (wonM loud lax (More 2 (o [sig 0 0]) s) (o [sig 0 0]) s) false ∧ Surely (wonM loud lax (More 2 (o [sig 0 0, sig 1 0]) s) (o [sig 0 0, sig 1 0]) s) true ∧
    Surely (wonM loud lax (Twin (o [sig 0 0, sig 0 1])) (o [sig 0 0, sig 0 1]) s) true ∧
    Surely (wonM loud lax (Twin (o [sig 0 0, sig 1 0])) (o [sig 0 0, sig 1 0]) s) false := by
  intro s o
  have c := covers_one wB
  refine ⟨end_wB (by decide) (by decide) ?_, end_wB (by decide) (by decide) ?_, end_wB (by decide) (by decide) ?_, end_wB (by decide) (by decide) ?_⟩
  · exact decide_eq_false fun z => z.2 c.1
  · exact decide_eq_true ⟨by decide, c.2.1⟩
  · exact decide_eq_true ⟨_, _, rfl, by decide⟩
  · exact decide_eq_false fun ⟨a, b, e, z⟩ => by cases e; exact absurd z (by decide)
end Threshold.Moulin.Control
