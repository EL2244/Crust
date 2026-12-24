import LedgerRules.CorrespondenceClass
/-! Which runs pass plain0: no read is shown, no cut, and a lift changes the anchor for tally and design alike. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace LedgerRules.Priv.TallyMatch
open LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage LedgerRules.Priv.PassiveNames
def dP (t : AllowedLeakage.Tab) (s : CoreLeakView.S) : Ev → Bool
  | .ask _ _ _ _ _ to _ => to = [] | .agg _ _ _ .cut _ _ => false
  | .agg _ _ tip (.lift d) [u] _ => let a := ((t.node tip).path[d]?).getD 0; let b := (t.pack u).1.anchor
    decide ((t.node a).cls = (t.node b).cls) = decide (CoreLeakView.cls s a = CoreLeakView.cls s b)
  | _ => true
def RP (a b : List (Stamp × Nat)) : Prop := ∀ v : Nat, (a[v]?.getD (default, 1)).2 = 0 → (a[v]?.getD (default, 1)).1.rel = (b[v]?.getD (default, 1)).1.rel
def IR (t : AllowedLeakage.Tab) (s : CoreLeakView.S) : Prop := RP t.packs s.t.packs ∧ t.out.map rels = s.t.out.map rels ∧
  ∀ z ∈ s.t.out.zip s.ex, pubE z.1 = false ∨ askOf z.2 = none
variable {g : CoreLeakView.Dial} {t t' : AllowedLeakage.Tab} {s s' : CoreLeakView.S}
theorem IR.next (r : IR t s) {u z x} (o : t'.out = u :: t.out) (o' : s'.t.out = z :: s.t.out) (e : s'.ex = x :: s.ex)
    (p : RP t'.packs s'.t.packs) (q : rels u = rels z) (a : pubE z = false ∨ askOf x = none) : IR t' s' :=
  ⟨p, by rw [o, o', List.map_cons, List.map_cons, q, r.2.1], by rw [o', e]; exact List.forall_mem_cons.2 ⟨a, r.2.2⟩⟩
theorem same_self (f : Form) : CoreLeakView.same f f = true := by simp [CoreLeakView.same, sameForm, samePlan, show ∀ l, sameSet l l = true by simp [sameSet]]
theorem rel_step (h : InvRun t s) (r : IR t s) {e} (d : dE g false t s e = true) (p : dP t s e = true) : IR (lowerEv onA t e) (CoreLeakView.lowerEv g s e) := by
  have K := h.k.2.2
  have re : ∀ v, (t.pack v).2 = 0 → (t.pack v).1.rel = (s.t.pack v).1.rel := r.1
  have ad : ∀ {x y : Stamp × Nat}, (x.2 = 0 → x.1.rel = y.1.rel) → RP (t.packs ++ [x]) (s.t.packs ++ [y]) := fun e v => by
    simp only [List.getElem?_append, h.k.1]; split; exact r.1 v; cases v - s.t.packs.length; exact e; exact fun _ => rfl
  cases e with
  | part | pressX | offer | deliver => cases d
  | plan | nop => exact r.next rfl rfl rfl r.1 rfl (.inr rfl)
  | prove => exact r.next rfl rfl rfl (ad fun _ => rfl) rfl (.inr rfl)
  | absorb _ _ _ hon => obtain rfl : hon = true := d; exact r.next rfl rfl rfl (ad fun _ => rfl) rfl (.inr rfl)
  | join | press | job => simp only [lowerEv, CoreLeakView.lowerEv, emit_A, CoreLeakView.put?]; repeat' first | exact r.next rfl rfl rfl r.1 rfl (.inr rfl) | split
  | credit a n => cases n <;> (try cases d) <;> simp only [lowerEv, CoreLeakView.lowerEv] <;> split <;> split <;> exact r.next rfl rfl rfl r.1 rfl (.inr rfl)
  | send v to =>
    simp only [lowerEv, CoreLeakView.lowerEv, emit_A, CoreLeakView.put?, ← (K v).1, anc_A h.k]; split
    · exact r.next rfl rfl rfl r.1 (congrArg (· :: []) (re v ‹_›)) (.inr rfl)
    · exact r.next rfl rfl rfl r.1 rfl (.inr rfl)
  | ask i a tip n pl to ok =>
    obtain rfl : to = [] := by simpa [dP] using p
    simp only [lowerEv, CoreLeakView.lowerEv, emit_A, CoreLeakView.put?]
    by_cases a : why [(s.t.credited tip a (CoreLeakView.ref s n), 1)] = 0 <;> simp only [a, if_true, if_false] <;> exact r.next rfl rfl rfl r.1 (by split <;> (try split) <;> rfl) (.inl rfl)
  | reveal x =>
    cases x with
    | host | disk | plan | nseed => cases d
    | pk | pak => exact r.next rfl rfl rfl r.1 rfl (.inr rfl)
    | seed => simp only [lowerEv, show onA .sent = false from rfl, Bool.false_and, show ∀ l : List PlanR, l.filter (fun _ => false) = [] by simp]; exact r.next rfl rfl rfl r.1 rfl (.inr rfl)
    | note i => simp only [lowerEv, CoreLeakView.lowerEv, emit_A, CoreLeakView.put?]; split <;> split <;> split <;> exact r.next rfl rfl rfl r.1 rfl (.inr rfl)
  | block b par e packs fs hon ok =>
    simp only [dE, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at d; obtain ⟨⟨⟨⟨⟨a, c⟩, rfl⟩, rfl⟩, _⟩, _⟩ | ⟨⟨⟨a, c⟩, rfl⟩, rfl⟩ := d
    rotate_left
    · simp only [lowerEv, CoreLeakView.lowerEv, emit_A, CoreLeakView.put?, if_true, Bool.not_false] at a c ⊢
      generalize (if (true && _) = true then why [] (CoreLeakView.minable g s par _ :: _) else why _ _) = no at c ⊢
      have n : no ≠ 0 := by rintro rfl; simp [CoreLeakView.put] at c
      simp only [Tab.mark, Tab.emit, List.head?_cons, Option.map_some, Option.some.injEq, ne_eq] at a ⊢; simp only [a, n, if_false]
      exact r.next rfl rfl rfl r.1 rfl (.inr rfl)
    simp only [lowerEv, CoreLeakView.lowerEv, emit_A, CoreLeakView.put?, if_true] at a c ⊢
    generalize (if (true && _) = true then why [] (CoreLeakView.minable g s par _ :: _) else why _ _) = no at c ⊢
    obtain rfl : no = 0 := by split at c <;> simpa [CoreLeakView.put] using c
    simp only [Tab.mark, Tab.emit, List.head?_cons, Option.map_some, Option.some.injEq] at a ⊢; simp only [a, if_true]
    rw [if_pos (by simp [(K _).2.1])] at a
    exact r.next rfl rfl rfl r.1 (by simp only [rels, Tab.owed, CoreLeakView.owed, List.map_map]; exact congrArg (· ++ _) (List.map_congr_left fun v m => (congrArg (·.rel) (anc_A h.k v)).trans <| re v ((DeliverySim.why_zero.1 a).2 _ (.tail _ (List.mem_map_of_mem (f := fun v => (t.pack v).2) m))))) (.inr rfl)
  | agg v x tip op args ok =>
    have pu : (args.map fun v => (t.pack v).1).all (·.own.isEmpty) = true := by simp [(K _).2.1]
    have pk : (args.map fun v => (s.t.pack v).1.own).all (·.isEmpty) = true := by simp [(K _).2.2.1]
    simp only [dE] at d; rw [Bool.or_eq_true] at d; simp only [Bool.and_eq_true, decide_eq_true_eq] at d; obtain ⟨a, _⟩ | ⟨⟨a, _⟩, o⟩ := d
    · exact r.next rfl rfl rfl (ad fun n => absurd (congrArg some n) a) rfl (.inr rfl)
    simp only [lowerEv, Tab.mark, Tab.emit, List.head?_cons, Option.map_some, Option.some.injEq, pu, if_true] at a
    have z := DeliverySim.why_zero.1 a; have z0 : ∀ u ∈ args, (t.pack u).2 = 0 := fun u m => z.2 _ (List.mem_map_of_mem (f := fun v => (t.pack v).2) m)
    have ne : ∀ u ∈ args, 0 < (CoreLeakView.ents s u).length := fun u m => by
      rw [ents_eq h.k (z0 u m), List.length_map]; exact List.length_pos_iff.2 ((K u).2.2.2 (z0 u m)).2.2.1.2
    have sp : ∀ l, CoreLeakView.samePack l l = true := fun l => by simp [CoreLeakView.samePack]
    rcases op with d | _ | _ <;> rcases args with _ | ⟨u, _ | ⟨w, l⟩⟩ <;> first | (cases p; done) | exact (z.1 _ (.head _)).elim (fun h => Bool.noConfusion h) nofun | skip
    all_goals refine r.next rfl rfl rfl (ad fun _ => ?_) rfl (.inr rfl); simp only [pk, Bool.true_or, Bool.true_and]
    · have n := ne u (.head _); simp only [dP, decide_eq_true_eq, decide_eq_decide] at p
      simp only [List.map_cons, List.map_nil, (K u).2.1, List.isEmpty_nil, Bool.and_true, decide_eq_true_eq, p, List.find?_cons, List.find?_nil, ← path_eq h.n,
        List.getD_eq_getElem?_getD, ents_eq h.k (z0 u (.head _)), List.map_map, Function.comp_def] at n ⊢
      split <;> rename_i c
      · simp only [c, sp, Option.map_some, Option.getD_some, re u (z0 u (.head _))]
      · cases e : (t.pack u).1.forms <;> simp [e] at n; simp [CoreLeakView.samePack, same_self, Ne.symm c, List.countP_map, Function.comp_def]
    · simp [sp, re u (z0 u (.head _))]
    · rw [List.find?_eq_none.2 fun y m => ?_]; rfl
      have a := ne u (.head _); have b := ne w (.tail _ (.head _)); have le : ∀ (l : List Nat) y, y ∈ l → (CoreLeakView.ents s y).length ≤ (l.map (CoreLeakView.ents s)).flatten.length := fun l y m =>
        (List.sublist_flatten_of_mem (List.mem_map_of_mem m)).length_le
      simp only [CoreLeakView.samePack, Bool.and_eq_true, decide_eq_true_eq, List.map_cons, List.flatten_cons, List.length_append, not_and]; intro e
      rcases List.mem_cons.1 m with rfl | m; omega
      rcases List.mem_cons.1 m with rfl | m; omega
      have := le l y m; omega
variable (g) (dc : Decl)
def pAll : List Ev → Bool | [] => true | e :: l => dP (runTally dc l.reverse) (CoreLeakView.run g l.reverse) e && pAll l
variable {g dc}
theorem plain_of_decl (mx : g.MAX < 2 ^ 64) (ow : g.own = false) {x} (d : decl g dc x = true) (p : pAll g dc x.reverse = true) : plain0 g dc x = true := by
  have run : ∀ l, dAll g dc false l = true → pAll g dc l = true → IR (runTally dc l.reverse) (CoreLeakView.run g l.reverse) := fun l => by
    induction l with
    | nil => exact fun _ _ => ⟨fun _ _ => rfl, rfl, fun _ m => absurd m List.not_mem_nil⟩
    | cons e l ih =>
      intro d p; simp only [dAll, pAll, Bool.and_eq_true] at d p
      rw [show runTally dc (e :: l).reverse = lowerEv onA (runTally dc l.reverse) e by simp [runTally], show CoreLeakView.run g (e :: l).reverse = CoreLeakView.lowerEv g (CoreLeakView.run g l.reverse) e by simp [CoreLeakView.run]]
      exact rel_step (run2L mx ow l d.2).1 (ih d.2 p.2) d.1 p.1
  simp only [decl, declO, Bool.and_eq_true] at d; have r := run _ d.1.1 p; rw [List.reverse_reverse] at r
  have rc : ∀ u, relD (cv g id id u) = relD u := fun u => by induction u <;> simp [cv, relD, cvS, Function.comp_def, *]
  have lk : ∀ (l : List Nat) v, ((l.zip l).lookup v).getD v = v := fun l v => by induction l <;> simp [List.lookup_cons]; split <;> simp_all
  simp only [plain0, plainS, id, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, Option.isNone_iff_eq_none]
  refine ⟨fun z m => r.2.2 z (List.mem_reverse.1 m), fun u m => .inr ?_⟩
  obtain ⟨w, k, rfl⟩ := List.mem_map.1 m; obtain ⟨y, j, rfl⟩ := List.mem_map.1 k; obtain ⟨i, j⟩ := List.getElem?_of_mem j
  obtain ⟨k1, k2⟩ := List.getElem?_zip_eq_some.1 j; have k1 := (List.getElem?_zip_eq_some.1 k1).1
  have := congrArg (·.reverse[i]?) r.2.1; simp only [← List.map_reverse, List.getElem?_map, k2, show (runTally dc x).out.reverse[i]? = _ from k1, Option.map_some, Option.some.injEq] at this
  have rd : ∀ u, rels (du u) = rels u := fun u => by rcases du_cases u with a | ⟨_, _, rfl⟩; rw [a.1]; simp [du, rels]
  simp only [rd, this, lk]; exact rc _
#print axioms plain_of_decl
end LedgerRules.Priv.TallyMatch
