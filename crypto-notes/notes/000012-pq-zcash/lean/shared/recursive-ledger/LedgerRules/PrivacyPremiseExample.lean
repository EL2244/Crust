import LedgerRules.PlainRunWords
import LedgerRules.TermOrder
import LedgerRules.CountFromMatching
/-! The premises of the privacy clauses are met by plays that differ: one deposit, two payees and two splits of its value. -/
namespace LedgerRules.Criterion.PlayExamples
open LedgerRules.ChainCircuits
def P0 : Par := { C := 2, lgE := 2, L := 0, lag := 1, dI := 3, dH := 5, room := 8, MAX := 1000, maxN := 2, own := false }
abbrev D := design P0 false 8
def accts : List Acct := [(0, 0), (1, 0), (1, 1), (0, 1)]
def ms (j v : Nat) : List (Move (D Term symOps)) :=
  [.plan 0 0 0 { ins := [], outs := [(.acct (1, j), v, 0), (.acct (0, 0), 9 - v, 0)], pub := -11, cap := 2, chg := .acct (0, 0), ext := { coin := 1 } } 0,
   .join 0 [] [], .press 0 [], .prove 0 0 0 1 0 [], .send 0 [.pool]]
theorem ord : StrictTotal Term.lt := ⟨Term.slt_irrefl, Term.slt_trans, fun a b => by
  cases h : a.slt b; cases g : b.slt a
  · exact .inl (Term.slt_total a b h g)
  · exact .inr (.inr g)
  · exact .inr (.inl h)⟩
def chk (w w' : World (D Term symOps)) : Bool := [w, w'].all (fun u => fair .fresh u && !taped u && inNotePriv u.ev.reverse && u.view.tail == [.nil, .nil, .nil, .nil]) &&
  shape [.pool] w.ev.reverse == shape [.pool] w'.ev.reverse && w.ev != w'.ev && 7 ≤ (w.view.flatMap Doc.words).length
/-- equality of leaks as a plain test, node by node -/
def sameDoc {W} (e : W → W → Bool) : Doc W → Doc W → Bool
  | .w x, .w y => e x y | .n j, .n k => j == k | .nil, .nil => true
  | .cons a b, .cons c d => sameDoc e a c && sameDoc e b d | .set a, .set b => sameDoc e a b | _, _ => false
theorem beq_sameDoc {W} [DecidableEq W] (a b : Doc W) : (a == b) = sameDoc (· == ·) a b := by
  induction a generalizing b <;> cases b <;> simp_all [sameDoc, Bool.beq_eq_decide_eq]
theorem runs : ((run (symEnv accts [.pool]) (World.start _) (ms 0 4)).any fun w => (run (symEnv accts [.pool]) (World.start _) (ms 1 7)).any (chk w)) = true := by
  delta chk; simp only [beq_sameDoc]; decide +kernel
theorem met : ∃ p q : Play D accts [.pool], p.good .fresh inNotePriv = true ∧ q.good .fresh inNotePriv = true ∧ p.x ≠ q.x ∧
    shape [.pool] p.x = shape [.pool] q.x ∧ OEq p.lt q.lt (p.seen 1) (q.seen 1) ∧ 7 ≤ (p.w.view.flatMap Doc.words).length := by
  obtain ⟨w, a, h⟩ := (Option.any_eq_true ..).1 runs; obtain ⟨w', b, h⟩ := (Option.any_eq_true ..).1 h
  simp only [chk, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨x, y⟩, s⟩, n⟩, l⟩ := h
  refine ⟨⟨_, ord, _, w, a⟩, ⟨_, ord, _, w', b⟩, by simp only [Play.good, Play.x, x.1, Bool.and_self, Bool.true_and, Bool.and_true]; rfl, by simp only [Play.good, Play.x, y.1, Bool.and_self, Bool.true_and, Bool.and_true]; rfl,
    fun e => n (List.reverse_inj.1 e), s, ?_, l⟩
  simp only [Play.seen, List.drop_one, x.2, y.2]; exact oeq_refl
end LedgerRules.Criterion.PlayExamples
#print axioms LedgerRules.Criterion.PlayExamples.met
