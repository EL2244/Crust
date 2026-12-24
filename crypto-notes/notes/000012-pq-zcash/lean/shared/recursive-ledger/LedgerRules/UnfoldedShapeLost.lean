import LedgerRules.PrivacyOrderOblivious
import LedgerRules.CountFromMatching
import LedgerRules.PrivacyPremiseExample
import LedgerRules.ChangeFoldIdeal
/-! Own layout loses note privacy against the unfolded shape: the action count tells that an output went to the change key. -/
namespace LedgerRules.Own
open LedgerRules.ChainCircuits LedgerRules.Criterion List
theorem wlen (l) (v : List (Doc Term)) : (Doc.list (v.map (·.wire l))).words.length = (v.flatMap Doc.words).length := by
  rw [TwoOrders.words_list, flatMap_map, length_flatMap, length_flatMap]; exact congrArg _ (map_congr_left fun d _ => (TwoOrders.words_wire l d).length_eq)
/-- two plays that show no word before the last answer, with equal leak and answers of different size -/
theorem lost_of {D mde A L accts roles} (o : Oblivious D) (p q : Play D accts roles) (lt : p.lt = q.lt) (g : p.good mde A = true) (g' : q.good mde A = true)
    (nd : q.good .fresh noDisk = true) (l : L roles p.x = L roles q.x) (s : p.seen 1 = q.seen 1) (z : (p.seen 1).words = [])
    (n : (p.w.view.flatMap Doc.words).length ≠ (q.w.view.flatMap Doc.words).length) : ¬ PrivOn D mde A L := fun h => by
  obtain ⟨r, a, _, _, e⟩ := (h accts roles p q g g' (l ▸ Obs.Iso.refl _)).1 (s ▸ lt ▸ oeq_refl)
  obtain ⟨_, u, od⟩ := oeq_iff.1 e
  have m := (oeq_pr e).mono (R' := C2 (Z (p.seen 0) (r.seen 0))) fun _ _ _ _ => .base
  generalize Z (p.seen 0) (r.seen 0) = S at u od m
  have k : PR (C2 S) (p.seen 1) (r.seen 1) ∧ (p.w.view.flatMap Doc.words).length = (r.w.view.flatMap Doc.words).length := by
    simp only [Play.seen, drop_zero, drop_one] at m ⊢
    cases m with | cons i m =>
    refine ⟨.cons i ?_, by rw [← wlen p.lt, ← wlen r.lt]; exact skel_len (pr_iff.1 m).1⟩
    generalize p.w.view = v at m; generalize r.w.view = v' at m
    cases v <;> cases v' <;> cases m <;> first | exact .nil | assumption
  have := (o accts roles q r nd a.symm (s ▸ (k.1.mono fun _ x => nomatch z ▸ x).eq) (s ▸ lt ▸ oeq_of u od k.1)).2
  exact n (by rw [k.2, ← wlen Term.lt, ← this, wlen])
def P1 : Par := { PlayExamples.P0 with own := true }
abbrev D := design P1 false 8
/-- a deposit that pays (1, 0) and (0, j); the change key is (0, 0) -/
def ms (j : Nat) : List (Move (D Term symOps)) :=
  [.plan 0 0 0 { ins := [], outs := [(.acct (1, 0), 4, 0), (.acct (0, j), 3, 0)], pub := -9, cap := 2, chg := .acct (0, 0), ext := { coin := 1 } } 0,
   .join 0 [] [], .press 0 [], .prove 0 0 0 1 0 [], .send 0 [.pool]]
def accts : List Acct := [(0, 0), (0, 1), (1, 0), (1, 1)]
def chk (w w' : World (D Term symOps)) : Bool :=
  [w, w'].all (fun u => fair .fresh u && !taped u && (inNotePriv u.ev.reverse && noDisk u.ev.reverse) && u.view.tail == [.nil, .nil, .nil, .nil]) &&
  shape [.pool] w.ev.reverse == shape [.pool] w'.ev.reverse && (w.view.flatMap Doc.words).length != (w'.view.flatMap Doc.words).length
theorem runs : ((run (symEnv accts [.pool]) (World.start _) (ms 0)).any fun w => (run (symEnv accts [.pool]) (World.start _) (ms 1)).any (chk w)) = true := by
  delta chk; simp only [PlayExamples.beq_sameDoc]; decide +kernel
theorem unfolded_lost : ¬ NotePriv D fun _ => true := by
  obtain ⟨w, a, h⟩ := (Option.any_eq_true ..).1 runs; obtain ⟨w', b, h⟩ := (Option.any_eq_true ..).1 h
  simp only [chk, all_cons, all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
  obtain ⟨⟨⟨x, y⟩, s⟩, n⟩ := h
  refine lost_of (D := D) (oblivious_K (P := P1) (two := false) (by constructor <;> first | (intro _; rfl) | decide) rfl nofun 8) ⟨_, PlayExamples.ord, _, w, a⟩ ⟨_, PlayExamples.ord, _, w', b⟩ rfl
    (by simp only [Play.good, Play.x, x.1, Bool.and_self, Bool.true_and, Bool.and_true]; rfl) (by simp only [Play.good, Play.x, y.1, Bool.and_self, Bool.true_and, Bool.and_true]; rfl)
    (by simp only [Play.good, Play.x, y.1, Bool.and_self, Bool.true_and, Bool.and_true]; rfl) s ?_ ?_ n <;> simp only [Play.seen, drop_one, x.2, y.2] <;> rfl
end LedgerRules.Own
#print axioms LedgerRules.Own.unfolded_lost
