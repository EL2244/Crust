import DevicePrivacy.LedgerRules.CoalitionPaymentKeys
import LedgerRules.CountFromMatching
import DevicePrivacy.LedgerRules.PrivacyOrderOblivious
import DevicePrivacy.LedgerRules.PrivacyStaticHalf
import DevicePrivacy.MirrorNamespace
mirror
open DevicePrivacy
/-! One matching for all orders on passive plays, from its parts. -/
namespace DevicePrivacy.LedgerRules.Criterion
open LedgerRules.ChainCircuits PaymentKeys
variable {P : Par} {two : Bool} {R : Nat} {accts : List Acct} {roles : List Role}
theorem LR.rev {α β : Type} {Q : α → β → Prop} {l l'} (h : LR Q l l') : LR Q l.reverse l'.reverse :=
  h.ind (M := fun l l' => LR Q l.reverse l'.reverse) lr_nil fun _ _ _ _ a _ i => by
    rw [List.reverse_cons, List.reverse_cons]; exact i.app (lr_cons.2 ⟨a, lr_nil⟩)
theorem LR.getD {α β : Type} {Q : α → β → Prop} {l l' a b} (h : LR Q l l') (z : Q a b) (k) : Q (l.getD k a) (l'.getD k b) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  cases e : l[k]? with
  | some x => obtain ⟨y, e', r⟩ := h.get e; rw [e']; exact r
  | none => rw [List.getElem?_eq_none (h.1 ▸ List.getElem?_eq_none_iff.1 e)]; exact z
theorem pr_list {Q : Term → Term → Prop} {l l'} : PR Q (.list l) (.list l') ↔ LR (PR Q) l l' := by
  have := pr_dl (Q := Q) (f := id) (g := id) (l := l) (l' := l'); simpa [dl] using this
variable {p q : KP P two R accts roles} {Q : Term → Term → Prop}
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
theorem inp_rel {i T} (k : PkO P two R) (c : calm p.x = true) (n : noHk p.x = true) (len : p.w.view.length = p.ms.length) (i1 : i ≤ 1)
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
theorem c2_eq {l a b} (h : Cl Eq l a b) : a = b := by induction h <;> simp_all
variable (P two R) in
structure PasParts (mde : Mode) (B : List Ev → Bool) (L : Leak)
    (Same : ∀ {accts roles}, KP P two R accts roles → KP P two R accts roles → Prop) : Prop where
  pk : PkO P two R
  cls : ∀ x, B x = true → calm x = true ∧ noHk x = true
  len : ∀ accts roles (p : KP P two R accts roles), p.w.view.length = p.ms.length
  eq : ∀ accts roles (p r : KP P two R accts roles), p.good mde B = true → r.act = p.act → r.x = p.x ∧ (r.named = true → r.good mde B = true) ∧ Same r p ∧
    ∀ (j : Nat) e, p.x[j]? = some e → ordEv e = true → ow (ent r j) = ow (ent p j)
  ex : ∀ accts roles (p : KP P two R accts roles), p.good mde B = true → ∀ lt, StrictTotal lt →
    ∃ r : KP P two R accts roles, r.lt = lt ∧ r.act = p.act ∧ r.ms.map Move.input = p.ms.map Move.input
  pas : ∀ accts roles (p q : KP P two R accts roles), p.good mde B = true → q.good mde B = true → LeakEq (L roles p.x) (L roles q.x) →
    p.ms.length = q.ms.length → ∃ S, BiU S ∧ LR (DP fun a b => C2 S a b ∨ ∃ l, a = .h DomainTagNumber.an l) p.w.view q.w.view ∧
      ∀ r r' : KP P two R accts roles, r.good mde B = true → r'.good mde B = true → r.x = p.x → r'.x = q.x → Same r p → Same r' q →
        OrdPair r.lt r'.lt (C2 S) → LR (DP (C2 S)) r.w.view r'.w.view
theorem PasParts.uniform {mde B L Same} (h : PasParts P two R mde B L Same) : Uniform (designQ P two R) mde B L := by
  intro accts roles p q g g' l e
  obtain ⟨S, u, s0, s⟩ := h.pas _ _ p q g g' l (by simpa using (seen_inp (oeq_pr e)).1)
  obtain ⟨c, n⟩ := h.cls _ (Bool.and_eq_true_iff.1 g).2
  refine ⟨S, u, fun r a b o lt t od => ?_⟩
  obtain ⟨r', rfl, a', i'⟩ := h.ex _ _ q g' lt t
  obtain ⟨x, _, sm, w⟩ := h.eq _ _ p r g a; obtain ⟨x', b', sm', _⟩ := h.eq _ _ q r' g' a'
  replace b' := b' (named_of g' i')
  have i : p.ms.map Move.input = r.ms.map Move.input := dlist_inj ((pr_list.2 (inp_rel (T := Eq) h.pk c n (h.len _ _ p) (Nat.zero_le _) o
    fun j ev y z => w j ev y z ▸ ⟨rfl, fun _ _ _ u v => .inl (.base (Option.some.inj (u.symm.trans v)))⟩)).mono fun _ _ _ _ => c2_eq).eq
  refine ⟨r', rfl, a', x', b', .cons ?_ (pr_list.2 ((s r r' b b' x x' sm sm' od).map fun _ _ => wire_pr t od))⟩
  rw [List.append_nil, List.append_nil, ← i, i']
  exact pr_list.2 (inp_rel h.pk c n (h.len _ _ p) (Nat.le_refl _) e fun j _ _ _ => dp_ow (s0.rev.getD .nil j))
end DevicePrivacy.LedgerRules.Criterion
