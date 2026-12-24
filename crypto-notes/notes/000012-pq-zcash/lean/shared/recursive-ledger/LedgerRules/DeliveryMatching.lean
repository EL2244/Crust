import LedgerRules.LeakSideItems
/-! Deliveries: if deliver moves stand at equal places, the i-th delivered notes are matched openings. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace LedgerRules.Priv.TallyMatch
open LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage LedgerRules.Priv.PassiveNames
def isD : Ev → Bool | .deliver .. => true | _ => false
theorem step_got (g : CoreLeakView.Dial) (s : CoreLeakView.S) (e : Ev) : ∃ z, (CoreLeakView.lowerEv g s e).t.out = z :: s.t.out ∧
    if isD e then ∃ y, z = .notes [y.2] ∧ (CoreLeakView.lowerEv g s e).t.got = s.t.got ++ [y] else (CoreLeakView.lowerEv g s e).t.got = s.t.got := by
  cases e with
  | deliver => exact ⟨_, rfl, _, rfl, rfl⟩
  | block b p n u v hon ok =>
    cases hon
    · cases ok <;> exact ⟨_, rfl, rfl⟩
    · simp only [CoreLeakView.lowerEv, if_true, CoreLeakView.put?]
      generalize (if (true && _) = true then why [] _ else why _ _) = no
      by_cases z : no = 0 <;> cases ok <;> simp only [z, if_true, if_false] <;> exact ⟨_, rfl, rfl⟩
  | reveal x => cases x <;> simp only [CoreLeakView.lowerEv, CoreLeakView.put?, isD, Bool.false_eq_true, if_false] <;> (try split) <;> exact ⟨_, rfl, rfl⟩
  | credit a n t c => simp only [CoreLeakView.lowerEv, isD, Bool.false_eq_true, if_false]; split <;> exact ⟨_, rfl, rfl⟩
  | _ => simp only [CoreLeakView.lowerEv, CoreLeakView.put?, isD, Bool.false_eq_true, if_false] <;> (try split) <;> (try split) <;> exact ⟨_, rfl, rfl⟩
theorem got_all2 {g : CoreLeakView.Dial} {Q : LEv → LEv → Prop} : ∀ {l l' : List Ev}, l.map isD = l'.map isD →
    All2 Q (CoreLeakView.run g l.reverse).t.out (CoreLeakView.run g l'.reverse).t.out →
    All2 (fun y y' => Q (.notes [y.2]) (.notes [y'.2])) (CoreLeakView.run g l.reverse).t.got (CoreLeakView.run g l'.reverse).t.got
  | [], [], _, _ => .nil
  | e :: l, e' :: l', h, p => by
    have r : ∀ e l, CoreLeakView.run g (e :: l).reverse = CoreLeakView.lowerEv g (CoreLeakView.run g l.reverse) e := fun e l => by simp [CoreLeakView.run]
    obtain ⟨z, a, b⟩ := step_got g (CoreLeakView.run g l.reverse) e; obtain ⟨z', a', b'⟩ := step_got g (CoreLeakView.run g l'.reverse) e'
    simp only [List.map_cons, List.cons.injEq] at h
    rw [r, r] at p ⊢; rw [a, a'] at p; rw [← h.1] at b'
    cases p with | cons q p =>
    cases d : isD e <;> simp only [d, if_true, if_false, Bool.false_eq_true] at b b'
    · rw [b, b']; exact got_all2 h.2 p
    · obtain ⟨y, rfl, b⟩ := b; obtain ⟨y', rfl, b'⟩ := b'; rw [b, b']; exact MoveVerdicts.app (got_all2 h.2 p) (.cons q .nil)
/-- l, l': the events, newest first -/
theorem got_match {g : CoreLeakView.Dial} {l l' : List Ev} {c π0} (k : KK g (CoreLeakView.run g l.reverse) (CoreLeakView.run g l'.reverse) c π0) (h : l.map isD = l'.map isD) :
    All2 (fun y y' => c.al.nt y.2 y'.2) (CoreLeakView.run g l.reverse).t.got (CoreLeakView.run g l'.reverse).t.got := by
  have rv : ∀ {R : LEv → LEv → Prop} {l m : List (LEv × CoreLeakView.Ex)}, All2 (fun a b => R a.1 b.1) l m → All2 R (l.map (·.1)).reverse (m.map (·.1)).reverse := fun h => by
    induction h with | nil => exact .nil | cons p _ ih => simp only [List.map_cons, List.reverse_cons]; exact all2_snoc ih p
  have p := rv (R := fun z z' => ∀ m m', z = .notes [m] → z' = .notes [m'] → c.al.nt m m') (MoveVerdicts.imp (posK k).1 fun z u z' u' q m m' e e' => by
    have a := (k.x.sh z u).1; have a' := (k.y.sh z' u').1; have q := q.1; rw [e] at a q; rw [e'] at a' q
    cases (q rfl).2 with | cons q _ =>
    obtain ⟨_, i, q⟩ := (cov_small (stdK k) (y := .notes _) trivial q).2.2.2 _ rfl; cases i
    obtain ⟨_, i, q⟩ := q.mem m (.head _); cases List.mem_singleton.1 i
    exact nt_of (k.x.sk.2.2.2.1 ▸ a _ (.head _) m (.head _)) (show c.symm.X.sc m' from k.y.sk.2.2.2.1 ▸ a' _ (.head _) m' (.head _)) q)
  rw [zs_fst k.x, zs_fst k.y, List.reverse_reverse, List.reverse_reverse] at p
  exact MoveVerdicts.imp (got_all2 h p) fun _ _ _ _ q => q _ _ rfl rfl
end LedgerRules.Priv.TallyMatch
