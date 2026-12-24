import LedgerRules.EqualLeaksEqualViews
/-! Coverage: events, stamps and forms at equal places are matched, with equal numbers. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace LedgerRules.Priv.TallyMatch
open LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage
variable {on : AllowedLeakage.On} {C : List LedgerRules.Role} {R : AllowedLeakage.Wd → AllowedLeakage.Wd → Prop}
theorem MoveVerdicts.app {S : α → β → Prop} {l m l' m'} (h : All2 S l m) (k : All2 S l' m') : All2 S (l ++ l') (m ++ m') := by
  induction h with | nil => exact k | cons p _ ih => exact .cons p ih
theorem MoveVerdicts.imp {S S' : α → β → Prop} {l m} (h : All2 S l m) (k : ∀ a ∈ l, ∀ b ∈ m, S a b → S' a b) : All2 S' l m := by
  induction h with
  | nil => exact .nil
  | cons p _ ih => exact .cons (k _ (by simp) _ (by simp) p) (ih fun a s b t => k a (by simp [s]) b (by simp [t]))
theorem Bag2.imp {S S' : α → β → Prop} {l m} (h : Bag2 S l m) (k : ∀ a ∈ l, ∀ b ∈ m, S a b → S' a b) : Bag2 S' l m :=
  let ⟨n, p, q⟩ := h; ⟨n, p, MoveVerdicts.imp q fun a u b v => k a u b (p.mem_iff.1 v)⟩
theorem MoveVerdicts.flip {S : α → β → Prop} {l m} (h : All2 S l m) : All2 (flip S) m l := by
  induction h with | nil => exact .nil | cons p _ ih => exact .cons p ih
theorem MoveVerdicts.filter {S : α → β → Prop} {p q l m} (h : All2 S l m) (k : ∀ a b, S a b → p a = q b) : All2 S (l.filter p) (m.filter q) := by
  induction h with
  | nil => exact .nil
  | cons s _ ih => simp only [List.filter_cons, ← k _ _ s]; split
                   · exact .cons s ih
                   · exact ih
def leaf : LEv → Prop | .both .. => False | _ => True
theorem leaf_flat : ∀ {z x}, x ∈ flat z → leaf x := by
  intro z; induction z with
  | both a b p q => intro x m; simp only [flat, List.mem_append] at m; exact m.elim p q
  | _ => intro x m; simp only [flat, List.mem_singleton] at m; subst m; trivial
theorem ev_shape (x : LEv) : ev on C x = .nil ∨ ∃ a b, ev on C x = .cons a b ∧ (leaf x → ∃ k, a = .n k) := by
  cases x <;> simp [ev, Doc.tup, leaf]
theorem flat_dm : ∀ {z z'}, DM R (ev on C z) (ev on C z') → All2 (fun x y => DM R (ev on C x) (ev on C y)) (flat z) (flat z') := by
  have lb : ∀ {R : AllowedLeakage.Wd → AllowedLeakage.Wd → Prop} {x a b}, leaf x → ¬DM R (ev on C x) (ev on C (.both a b)) := fun {R x a b} l h => by
    rcases ev_shape (on := on) (C := C) x with e | ⟨p, q, e, k⟩ <;> rw [e] at h <;> simp [ev] at h
    obtain ⟨k, rfl⟩ := k l; rcases ev_shape (on := on) (C := C) a with e | ⟨_, _, e, _⟩ <;> simp [e] at h
  intro z; induction z with
  | both a b p q =>
    intro z' h; cases z' with
    | both a' b' => simp only [ev, dm_cons] at h; exact MoveVerdicts.app (p h.1) (q h.2)
    | _ => exact absurd h.symm (lb trivial)
  | _ => intro z' h; cases z' with
    | both => exact absurd h (lb trivial)
    | _ => exact .cons h .nil
def EvD (on : AllowedLeakage.On) (C : List LedgerRules.Role) (x : LEv) (d : D) : Prop := (seen C x = false ∧ d = .nil) ∨
  (seen C x = true ∧ (d = ev on C x ∨ ∃ b, d = .cons (ev on C x) (.set b)))
theorem es_spec : ∀ (T : List LEv) (l : List D), ∃ ds, T.foldl (stepE on C) l = l ++ ds ∧ All2 (EvD on C) T ds
  | [], l => ⟨[], by simp, .nil⟩
  | x :: T, l => by
    obtain ⟨ds, e, h⟩ := es_spec T (stepE on C l x)
    obtain ⟨d, q, k⟩ : ∃ d, stepE on C l x = l ++ [d] ∧ EvD on C x d := by
      refine ⟨_, rfl, ?_⟩
      cases s : seen C x
      · exact .inl ⟨s, by simp⟩
      · refine .inr ⟨s, ?_⟩; simp only [Bool.not_true, Bool.false_eq_true, if_false]; split
        · exact .inr ⟨_, rfl⟩
        · exact .inr ⟨_, rfl⟩
        · exact .inl rfl
    exact ⟨d :: ds, by rw [List.foldl_cons, e, q, List.append_assoc]; rfl, .cons k h⟩
/-- move by move: if z is seen then z' is seen, and the parts of the two events are matched in order -/
def EM (on : AllowedLeakage.On) (C : List LedgerRules.Role) (R : AllowedLeakage.Wd → AllowedLeakage.Wd → Prop) (z z' : LEv) : Prop := seen C z = true →
  seen C z' = true ∧ All2 (fun x y => DM R (ev on C x) (ev on C y)) (flat z) (flat z')
theorem cov_ev {T T'} (h : DM R (body on C T) (body on C T')) : All2 (EM on C R) T T' := by
  replace h := dm_list h
  obtain ⟨ds, e, p⟩ := es_spec (on := on) (C := C) T []; obtain ⟨ds', e', q⟩ := es_spec (on := on) (C := C) T' []
  rw [es, es, e, e'] at h; simp only [List.nil_append] at h; clear e e'
  induction p generalizing T' ds' with
  | nil => cases h; cases q; exact .nil
  | @cons x d _ _ p _ ih =>
    cases h with | cons h h' => cases q with | @cons y d' _ _ q q' =>
    refine .cons (fun s => ?_) (ih _ h' q')
    have nn : ev on C x ≠ .nil := by cases x <;> simp [ev, Doc.tup, seen] at s ⊢
    have ns : ∀ {R : AllowedLeakage.Wd → AllowedLeakage.Wd → Prop} {x b y}, ¬DM R (.cons (ev on C x) (.set b)) (ev on C y) := fun {R x b y} h => by
      rcases ev_shape (on := on) (C := C) y with e | ⟨p, q, e, k⟩
      · simp [e] at h
      cases y with
      | both u v => simp only [ev, dm_cons] at h; rcases ev_shape (on := on) (C := C) v with e | ⟨_, _, e, _⟩ <;> simp [e] at h
      | _ => obtain ⟨k, rfl⟩ := k trivial; rw [e] at h; rcases ev_shape (on := on) (C := C) x with e | ⟨_, _, e, _⟩ <;> simp [e] at h
    rcases p with ⟨p, _⟩ | ⟨_, rfl | ⟨b, rfl⟩⟩
    · simp [p] at s
    · rcases q with ⟨_, rfl⟩ | ⟨t, rfl | ⟨b', rfl⟩⟩
      · rcases ev_shape (on := on) (C := C) x with e | ⟨_, _, e, _⟩ <;> simp [e] at h nn
      · exact ⟨t, flat_dm h⟩
      · exact absurd h.symm ns
    · rcases q with ⟨_, rfl⟩ | ⟨t, rfl | ⟨b', rfl⟩⟩
      · simp at h
      · exact absurd h ns
      · exact ⟨t, flat_dm (dm_cons.1 h).1⟩
def own (p : Plan) : Nat → Bool := fun r => r = p.me
variable (S : Std on)
include S
macro "kind " y:ident l:ident h:ident : tactic => `(tactic| (cases $y:ident <;> (try exact absurd $l:ident id) <;>
  simp only [ev, Doc.tup, Doc.list, dm_cons, dm_n, no_cons_nil, Int.natCast_inj] at $h:ident <;> (try omega)))
theorem cov_send {t s y} (l : leaf y) (h : DM R (ev on C (.send t s)) (ev on C y)) : ∃ t' s', y = .send t' s' ∧ DM R (stamp on true s) (stamp on true s') := by
  kind y l h; rw [S.t .ancPool (by decide)] at h; exact ⟨_, _, rfl, h.2.2.1⟩
theorem cov_block {b p e ss y} (l : leaf y) (h : DM R (ev on C (.block b p e ss)) (ev on C y)) :
    ∃ b' p' e' ss', y = .block b' p' e' ss' ∧ (on .parent = true → p = p') ∧ All2 (fun s s' => DM R (stamp on true s) (stamp on true s')) ss ss' := by
  kind y l h
  simp only [S.t .ancChain (by decide), S.t .group (by decide), S.t .order (by decide), if_true, Doc.list, dm_cons] at h
  exact ⟨_, _, _, _, rfl, fun q => by simpa [num, q, Int.natCast_inj] using h.2.1, MoveVerdicts.unmap (dm_list h.2.2.1)⟩
theorem cov_job {t f a y} (l : leaf y) (h : DM R (ev on C (.job t f a)) (ev on C y)) : ∃ t' f', y = .job t' f' a ∧ f.fee = f'.fee ∧
    All2 (DM R) (planD on f.p (own f.p) false false) (planD on f'.p (own f'.p) false false) := by
  kind y l h
  simp only [S.t .job (by decide), S.f, Bool.not_true, Bool.false_eq_true, if_false, Doc.list, dm_cons, dm_n, Int.natCast_inj, Bool.false_or] at h
  exact ⟨_, _, by rw [h.2.2.2.1], h.2.2.1, dm_list h.2.2.2.2.2⟩
theorem cov_plan {k t p s y} (K : on k = true) (l : leaf y) (h : DM R (ev on C (.plan k t p s)) (ev on C y)) : ∃ k' t' p', y = .plan k' t' p' s ∧
    p.pub = p'.pub ∧ p.ext = p'.ext ∧ DM R (memoD 2 p) (memoD 2 p') ∧ All2 (DM R)
      (planD on p (fun r => k != .part && own p r) (k != .part && on .index)) (planD on p' (fun r => k' != .part && own p' r) (k' != .part && on .index)) := by
  kind y l h
  rename_i k' t' p' s'
  cases K' : on k' <;> simp only [K, K', S.f, Bool.not_true, Bool.not_false, if_true, Bool.false_eq_true, if_false, Doc.list, dm_cons, dm_n,
    Int.natCast_inj, Bool.false_or, no_cons_nil, and_false, extD, num] at h
  refine ⟨k', t', p', ?_, h.2.2.1, ?_, h.2.2.2.2.1, dm_list h.2.2.2.2.2.2.2⟩
  · have := h.2.2.2.2.2.1; cases s <;> cases s' <;> simp at this ⊢
  · have := h.2.2.2.1; cases e : p.ext; cases e' : p'.ext; simp [e, e'] at this ⊢; exact this
theorem cov_small {x y} (l : leaf y) (h : DM R (ev on C x) (ev on C y)) :
    (∀ a, x = .pk a → ∃ b, y = .pk b ∧ R (2, kn 0 a) (2, kn 0 b)) ∧
    (∀ a, x = .pak a → ∃ b, y = .pak b ∧ R (2, kn 0 a) (2, kn 0 b) ∧ R (2, kn 1 a) (2, kn 1 b)) ∧
    (∀ p, x = .party p → ∃ q, y = .party q ∧ R (2, .party p) (2, .party q)) ∧
    (∀ ns, x = .notes ns → ∃ ms, y = .notes ms ∧ Bag2 (fun n m => DM R (opening n) (opening m)) ns ms) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro a rfl <;> kind y l h
  · exact ⟨_, rfl, by simpa [keyD, kn] using h⟩
  · exact ⟨_, rfl, by simpa [keyD, akD, kn] using h⟩
  · exact ⟨_, rfl, by simpa using h⟩
  · exact ⟨_, rfl, dm_bag2 h.2.1⟩
theorem cov_stamp {s s'} (h : DM R (stamp on true s) (stamp on true s')) :
    (s.anchor = s'.anchor ∧ (on .rel = true → R (0, .rel s.rel) (0, .rel s'.rel))) ∧ Bag2 (fun f f' => DM R (form on f) (form on f')) s.forms s'.forms := by
  unfold stamp at h
  cases e : s.forms <;> cases e' : s'.forms <;>
    simp only [e, e', S.t .mark (by decide), if_true, Doc.tup, Doc.list, dm_cons, num, dm_n, Int.natCast_inj, no_cons_nil, no_nil_cons, and_false] at h
  · exact ⟨⟨h.2.1, fun q => by simpa [q] using h.2.2.1.1⟩, [], .refl _, .nil⟩
  · obtain ⟨k, p, q⟩ := dm_bag2 h.2.2.2.2.1
    exact ⟨⟨h.2.1, fun q => by simpa [q] using h.2.2.1.1⟩, _ :: k, p.cons _, .cons h.2.2.2.1 q⟩
end LedgerRules.Priv.TallyMatch
