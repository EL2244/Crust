import LedgerRules.EmittedDocuments
import LedgerRules.GameMeaning
/-! From related documents to the games' OEq. -/
set_option linter.unusedSimpArgs false
namespace LedgerRules.Priv.PlanLayout
open LedgerRules.ChainCircuits LedgerRules.Priv
theorem DR.out {R} {d d' : Doc Term} (h : DR R d d') : d.skel = d'.skel ∧ All2 R d.words d'.words := by
  induction h with
  | w p => exact ⟨rfl, .cons p .nil⟩
  | n => exact ⟨rfl, .nil⟩
  | nil => exact ⟨rfl, .nil⟩
  | cons _ _ a b => exact ⟨by simp only [Doc.skel, a.1, b.1], all2_app a.2 b.2⟩
  | set _ a => exact ⟨by simp only [Doc.skel, a.1], a.2⟩
theorem run_rel {ι} {f g : ι → Term} {φ ψ} (h : All2 (Rel f g) φ ψ) {ok} (no : ∀ t a, ok (.h t a) = false) : ∀ r : Term,
    (Term.built ok false r = true → Rel f g (r.run φ) (r.run ψ)) ∧
    (Term.built ok true r = true → Rel f g (r.run φ) (r.run ψ)) := by
  intro r
  induction r with
  | seed i => exact ⟨fun _ => all2_getD h (rel_num 0) i, nofun⟩
  | coin => exact ⟨fun _ => rel_num 0, nofun⟩
  | adv i => exact ⟨fun _ => ⟨.adv i, rfl, rfl⟩, nofun⟩
  | num k => exact ⟨fun _ => rel_num k, nofun⟩
  | nil => exact ⟨nofun, fun _ => ⟨.nil, rfl, rfl⟩⟩
  | cons a b p q =>
    refine ⟨nofun, fun k => ?_⟩; simp only [Term.built, Bool.and_eq_true] at k
    obtain ⟨x, x1, x2⟩ := p.1 k.1; obtain ⟨y, y1, y2⟩ := q.2 k.2
    exact ⟨.cons x y, by simp [Rc.ev, Term.run, *], by simp [Rc.ev, Term.run, *]⟩
  | h t a p =>
    refine ⟨fun k => ?_, nofun⟩; simp only [Term.built, no, Bool.false_or] at k
    obtain ⟨x, x1, x2⟩ := p.2 k; exact ⟨.h t x, by simp [Rc.ev, Term.run, *], by simp [Rc.ev, Term.run, *]⟩
/-- Related documents over equivalent frames pass every test of the game, under orders that agree on related words. -/
theorem oeq_of_dr {ι} {f g : ι → Term} (E : SE f g) {lt lt' : Term → Term → Bool}
    (O : ∀ a a' b b', Rel f g a a' → Rel f g b b' → lt a b = lt' a' b') {d d'} (h : DR (Rel f g) d d') : OEq lt lt' d d' :=
  ⟨h.out.1, fun r s wr ws => by
    have a := (run_rel h.out.2 (fun _ _ => rfl) r).1 wr; have b := (run_rel h.out.2 (fun _ _ => rfl) s).1 ws
    refine ⟨?_, O _ _ _ _ a b⟩
    obtain ⟨x, x1, x2⟩ := a; obtain ⟨y, y1, y2⟩ := b; rw [← x1, ← x2, ← y1, ← y2]; exact E x y⟩
theorem oeq_K {X Y A} (h : Hy X Y A) {lt lt' : Term → Term → Bool} (O : ∀ a a' b b', RK X Y A a a' → RK X Y A b b' → lt a b = lt' a' b')
    {d d'} (k : DR (RK X Y A) d d') : OEq lt lt' d d' := oeq_of_dr (simK h) O k
#print axioms oeq_K
end LedgerRules.Priv.PlanLayout
