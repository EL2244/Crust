import LedgerRules.PassiveMatching
import LedgerRules.SlotNaturality
import LedgerRules.PaymentKeyStatements
import LedgerRules.RerunOrderFree
import LedgerRules.StaticPrivacy
/-! Parts of one matching for all orders on passive plays: the inputs and written words of two plays. -/
namespace LedgerRules.Criterion.PlanWorlds
open LedgerRules.PassiveSlot
open LedgerRules.ChainCircuits LedgerRules.Criterion.PlanWorlds.PackKeyWords
open LedgerRules.Criterion.PaymentKeys hiding OW PkO
variable {P : Par} {Hs : Hist} {Ok : OrdC} {accts : List Acct} {roles : List Role}
variable {p q : KP P Hs accts roles} {Q : Term → Term → Prop}
theorem seen_inp {i} (h : PR Q (p.seen i) (q.seen i)) : LR (PR Q) (p.ms.map Move.input) (q.ms.map Move.input) := by
  simpa using pr_list.1 (pr_cons.1 h).1
theorem ent_drop {i j} (l : j + i < p.w.view.length) : ((p.w.view.drop i).map (·.wire p.lt)).reverse[j]? = some ((ent p j).wire p.lt) := by
  rw [← List.map_reverse, List.reverse_drop]
  refine get_map _ ?_
  rw [List.getElem?_take_of_lt (by omega), ent, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega)]; rfl
theorem seen_ow {i j} (h : PR Q (p.seen i) (q.seen i)) (l : j + i < p.w.view.length) : LR Q (ow (ent p j)) (ow (ent q j)) := by
  have g := pr_list.1 (pr_cons.1 h).2
  have : j + i < q.w.view.length := by have := g.1; simp at this; omega
  rw [← ow_wire (lt := p.lt), ← ow_wire (lt := q.lt) (ent q j)]; exact pr_ow (g.rev.2 j _ _ (ent_drop l) (ent_drop this))
/-- words written in p and in q at equal places are related by any T that relates the ordered words seen -/
theorem inp_rel {i T} (k : PkO P Hs) (c : calm p.x = true) (n : noHk p.x = true) (len : p.w.view.length = p.ms.length) (i1 : i ≤ 1)
    (e : OEq p.lt q.lt (p.seen i) (q.seen i)) (t : ∀ (j : Nat) ev, p.x[j]? = some ev → ordEv ev = true →
      LR (fun a b => C2 T a b ∨ ∃ l, a = .h ChainCircuits.DomainTagNumber.an l) (ow (ent p j)) (ow (ent q j))) :
    LR (PR (C2 T)) (p.ms.map Move.input) (q.ms.map Move.input) := by
  have z := oeq_pr e; have g := seen_inp z
  refine ⟨g.1, fun j a b u v => (g.2 j a b u v).mono fun x m y _ r => ?_⟩
  have l : j < p.ms.length := by simpa using (List.getElem?_eq_some_iff.1 u).1
  have d := (((k _ _ p c n).2.2 j).2 x (by rw [inp, List.getD_eq_getElem?_getD, u]; exact m)).2
  obtain ⟨y', s⟩ := Cl.lift (S := fun a b => Z (p.seen i) (q.seen i) a b ∧ C2 T a b) (fun w ⟨j', l', ev, h1, h2, h3, h4⟩ => by
    obtain ⟨i', h3⟩ := List.mem_iff_getElem?.1 h3
    obtain ⟨w', h5, h6⟩ := (seen_ow z (by omega)).get h3
    exact ⟨w', .base ⟨h6, ((t j' ev h1 h2).2 i' _ _ h3 h5).resolve_right fun ⟨l, e⟩ => h4 l e⟩⟩) d
  cases ((oeq_iff.1 e).2.1 _ _ _ _ (.base r) (s.mono fun _ _ h => .base h.1)).1 rfl
  exact s.mono fun _ _ h => h.2
end LedgerRules.Criterion.PlanWorlds
