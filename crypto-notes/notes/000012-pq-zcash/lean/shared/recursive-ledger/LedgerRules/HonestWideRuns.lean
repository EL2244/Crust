import LedgerRules.TakenFitsAccept
import LedgerRules.FourPrivacyNotions
import LedgerRules.PassivePrivacy
/-! The notions on taken and fits, honest runs: the core accepts (by agrees), so the theorems on wide runs apply. -/
namespace LedgerRules.Criterion
open LedgerRules.ChainCircuits LedgerRules.AllowedLeakage LedgerRules.Priv.TallyMatch LedgerRules.Priv.DeliverySim
variable {g : CoreLeakView.Dial} {dc : Decl}
def Lin (s : CoreLeakView.S) : Prop := s.t.nodes ≠ [] ∧ (∀ n ∈ s.t.nodes.tail, n.sig.1 + 1 < s.t.nodes.length) ∧ (s.t.node (s.t.nodes.length - 1)).cls = s.t.nodes.length - 1 ∧ noTwin s = true
theorem fit_cls : ∀ {l}, fAll g dc l = true → (∀ b p e v f, .block b p e v f true true ∈ l → b = p + 1) → pasv l = true ∧ onces g l = true ∧ Lin (CoreLeakView.run g l.reverse)
  | [], _, _ => ⟨rfl, rfl, nofun, nofun, rfl, rfl⟩
  | e :: l, f, o => by
    have an := @Bool.and_eq_true_iff
    obtain ⟨f, f'⟩ := an.1 f; obtain ⟨a, b, c⟩ := fit_cls f' fun _ _ _ _ _ m => o _ _ _ _ _ (.tail _ m)
    rw [show CoreLeakView.run g (e :: l).reverse = CoreLeakView.lowerEv g (CoreLeakView.run g l.reverse) e by simp [CoreLeakView.run]]
    cases e with
    | part | pressX | offer | deliver | job | agg | ask | absorb => cases f
    | plan => cases of_decide_eq_true (an.1 (an.1 f).2).1; exact ⟨a, b, c⟩
    | nop | join | prove => exact ⟨a, b, c⟩
    | send | press | credit => refine ⟨a, b, ?_⟩; simp only [CoreLeakView.lowerEv, CoreLeakView.put?]; split <;> exact c
    | reveal x => cases x with
      | pk => exact ⟨a, b, c⟩
      | note => refine ⟨a, b, ?_⟩; simp only [CoreLeakView.lowerEv, CoreLeakView.put?]; split <;> exact c
      | _ => cases f
    | block n p e v fm hon ok =>
      obtain ⟨rfl, q⟩ := an.1 (an.1 (an.1 f).2).1; refine ⟨a, b, ?_⟩
      generalize CoreLeakView.run g l.reverse = s at c q
      have k : ∀ {u : CoreLeakView.S} {i x y z w}, Lin u → Lin (CoreLeakView.put? u i x y z w) := fun h => by unfold CoreLeakView.put?; split <;> exact h
      cases ok; exact k c
      have r := o _ _ _ _ _ (.head _); have q := of_decide_eq_true q; obtain ⟨c0, c1, c2, c3⟩ := c
      have u : (s.t.node p).cls = p := by rwa [← q, r] at c2
      have d : ∀ x ∈ s.t.nodes.tail, x.sig.1 ≠ p := fun x m => by have := c1 x m; omega
      refine k ?_; simp only [Bool.not_true, Bool.false_eq_true, ite_false, u]
      rw [List.find?_eq_none.2 fun x m => by simp [d x m]]
      simp only [Lin, noTwin, decide_eq_true_eq, List.tail_append_of_ne_nil c0, List.length_append, List.length_singleton, List.forall_mem_append, List.pairwise_append, List.forall_mem_singleton] at c3 ⊢
      exact ⟨by simp, ⟨fun x m => Nat.lt_succ_of_lt (c1 x m), by omega⟩, by simp [Tab.node, q], c3, List.pairwise_singleton .., fun x m z => absurd z (d x m)⟩
variable {P : Par} {two : Bool} (hP : P.Ok) (hv : P.vt = .empty) (hl : two = true → P.lag = 0) (hw : P.win.toNat < 2 ^ 63) (ow : P.own = false) (R : Nat) [Lives P two R]
include hP hv hl hw ow
theorem fit_ok {a C mde al} (p : Play (design P two R) a C) (f : fair mde p.w = true) (b : plain al p.x = true) (t : taken dc p.x = true) (k : fits (dialOf P two R) dc p.x = true) :
    okAll p.x = true := by
  have c := fit_cls k fun _ _ _ _ _ m => by simpa using List.all_eq_true.1 (Bool.and_eq_true_iff.1 b).2 _ (List.mem_reverse.1 m)
  simp only [Play.x, List.reverse_reverse] at c
  have v := (tally_gives_verdict (dial_ok hP hv R) (dial_all hl hw R _ p.ord) (.inr c.2.1) p.ok c.1 f c.2.2.2.2.2).fol.agr
  exact List.all_eq_true.2 fun e m => by
    have := (takes_of P.MAX.toNat_lt ow t k v).2 e m
    cases e with
    | block _ _ _ _ _ h => cases h <;> exact this
    | agg => rfl
    | _ => exact this
/-- plain runs that the tally takes and that fit the design, one stamp a block: the privacy clauses and Count at the fixed shape; no verdict of the design's ledger is asked -/
theorem fit_K {B} (m : ∀ x, B x = true → plain allowAll x = true ∧ taken dc x = true ∧ fits (dialOf P two R) dc x = true ∧ lone x = true) :
    PrivOn (design P two R) .fresh B shape ∧ Count (design P two R) .fresh B shape := by
  have an := @Bool.and_eq_true_iff
  have h := count_K hP hv hl ow R (B := fun x => B x && okAll x) fun x b => have w := plain_wide (m x (an.1 b).1).1 (an.1 b).2; ⟨w.1, w.2, (m x (an.1 b).1).2.2.2⟩
  have e : ∀ {a C} (p : Play (design P two R) a C), p.good .fresh (fun x => B x && okAll x) = p.good .fresh B := fun p => Bool.eq_iff_iff.2
    ⟨fun z => an.2 ⟨(an.1 z).1, (an.1 (an.1 z).2).1⟩, fun z => have y := m _ (an.1 z).2
      an.2 ⟨(an.1 z).1, an.2 ⟨(an.1 z).2, fit_ok hP hv hl hw ow R p (an.1 (an.1 (an.1 z).1).1).1 y.1 y.2.1 y.2.2.1⟩⟩⟩
  simpa only [PrivOn, Count, Fr, e] using h
end LedgerRules.Criterion
#print axioms LedgerRules.Criterion.fit_K
