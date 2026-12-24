import DevicePrivacy.LedgerRules.LastAnswers
import LedgerRules.CountPerCoalition
import DevicePrivacy.MirrorNamespace
mirror
open DevicePrivacy
/-! The static half of PrivOn on plain runs; classes of runs that are plain. -/
namespace DevicePrivacy.LedgerRules.Criterion
open LedgerRules.ChainCircuits LedgerRules.Priv.TallyMatch
variable {P : Par} {two : Bool} {R : Nat} {accts : List Acct} {roles : List Role} {p q : KP P two R accts roles}
theorem words_list {α} {a : α} : ∀ {l : List (Doc α)}, a ∈ (Doc.list l).words ↔ ∃ d ∈ l, a ∈ d.words
  | [] => by simp [Doc.list, Doc.words] | d :: l => by simp [Doc.list, Doc.words, words_list (l := l)]
theorem old_seen (F : p.w.view.length = p.ms.length) {a} (m : a ∈ (p.seen 1).words) : Old p a := by
  rcases List.mem_append.1 m with m | m <;> obtain ⟨d, u, m⟩ := words_list.1 m
  · obtain ⟨k, u⟩ := List.mem_iff_getElem?.1 (List.append_nil _ ▸ u)
    exact ⟨k, .inr ⟨by simpa using (List.getElem?_eq_some_iff.1 u).1, by rw [inp, List.getD_eq_getElem?_getD, u]; exact m⟩⟩
  · obtain ⟨d, u', rfl⟩ := List.mem_map.1 u
    obtain ⟨i, u⟩ := List.mem_iff_getElem?.1 u'
    rw [List.getElem?_drop] at u
    have l := (List.getElem?_eq_some_iff.1 u).1
    refine ⟨p.w.view.length - 1 - (1 + i), .inl ⟨by omega, ?_⟩⟩
    rw [ent, List.getD_eq_getElem?_getD, List.getElem?_reverse (by omega), show p.w.view.length - 1 - (p.w.view.length - 1 - (1 + i)) = 1 + i by omega, u]
    exact mem_wire.1 m
theorem take_one (F : p.w.view.length = p.ms.length) {k} (l : k + 1 = p.ms.length) : p.w.view.take 1 = [ent p k] := by
  unfold ent; cases e : p.w.view with
  | nil => rw [e] at F; exact absurd (F.trans l.symm) nofun
  | cons d t => rw [e] at F; have : k = t.reverse.length := by simp at F ⊢; omega
                simp [this]
theorem z_flip {d d' : Doc Term} : Z d' d = flip (Z d d') := by
  funext a b; simp only [flip, Z, List.mem_iff_getElem?, List.getElem?_zip_eq_some, and_comm]
theorem plain_mono {f g : Ev → Bool} {x} (m : ∀ e ∈ x, f e = true → g e = true) (h : plain f x = true) : plain g x = true := by
  obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 h
  refine Bool.and_eq_true_iff.2 ⟨a, List.all_eq_true.2 fun e u => ?_⟩
  have b := List.all_eq_true.1 b e u; have m := m e u
  cases e with
  | deliver => simp only [Bool.and_eq_true] at b ⊢; exact ⟨⟨m b.1.1, b.1.2⟩, b.2⟩
  | block _ _ _ _ _ hon => cases hon; exact Bool.and_eq_true_iff.2 ((Bool.and_eq_true_iff.1 b).imp_right m); exact b
  | _ => first | exact b | exact m b
theorem plain_disk {x} (h : inPlain x = true) : noDisk x = true := List.all_eq_true.2 fun e u => by
  have b := List.all_eq_true.1 (Bool.and_eq_true_iff.1 h).2 e u
  split
  · cases b
  · rfl
theorem wide_mono {f g : Ev → Bool} {x} (m : ∀ e ∈ x, f e = true → g e = true) (h : wide f x = true) : wide g x = true := by
  obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 h
  refine Bool.and_eq_true_iff.2 ⟨a, List.all_eq_true.2 fun e u => ?_⟩
  have b := List.all_eq_true.1 b e u; have m := m e u
  cases e with
  | deliver => simp only [Bool.and_eq_true] at b ⊢; exact ⟨⟨m b.1.1, b.1.2⟩, b.2⟩
  | block _ _ _ _ _ hon => cases hon; exact m b; exact b
  | _ => first | exact b | exact m b
/-- the core takes every honest step -/
def okAll (x : List Ev) : Bool := x.all fun
  | .plan _ _ _ _ _ _ _ _ _ _ _ _ _ ok | .join _ _ _ _ ok | .press _ _ ok | .prove _ _ _ _ _ _ _ ok | .credit _ _ _ ok | .ask _ _ _ _ _ _ ok => ok
  | .block _ _ _ _ _ hon ok => !hon || ok | _ => true
/-- the fixed class lies in the wide one, where the core takes every honest step -/
theorem plain_wide {x} (h : plain allowAll x = true) (k : okAll x = true) : inPlain x = true ∧ noAgg x = true := by
  obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 h
  refine ⟨Bool.and_eq_true_iff.2 ⟨a, List.all_eq_true.2 fun e u => ?_⟩, List.all_eq_true.2 fun e u => ?_⟩ <;> have b := List.all_eq_true.1 b e u
  · have k := List.all_eq_true.1 k e u
    cases e with
    | prove => cases (k : _ = true); exact (Bool.and_eq_true_iff.1 b).2
    | block _ _ _ _ _ hon => cases hon; exact (Bool.and_eq_true_iff.1 b).2; exact k
    | plan | join | press | credit => cases (k : _ = true); exact b
    | agg => cases b
    | _ => exact b
  · cases e <;> first | rfl | cases b
/-- at most one stamp in every block -/
def lone (x : List Ev) : Bool := x.all fun | .block _ _ _ vs .. => vs.length ≤ 1 | _ => true
theorem noAgg_rigid {C x} (h : inPlain x = true) (n : noAgg x = true) (o : lone x = true) : rigid C x.reverse = true := by
  have : ∀ l : List Ev, (∀ e ∈ l, argsE e = []) → rigid C l = true := fun l => by
    induction l with
    | nil => exact fun _ => rfl
    | cons e l i => exact fun a => Bool.and_eq_true_iff.2 ⟨by rw [a e (.head _)]; rfl, i fun e m => a e (.tail _ m)⟩
  refine this _ fun e m => ?_
  have a := List.all_eq_true.1 (Bool.and_eq_true_iff.1 h).2 e (List.mem_reverse.1 m); have b := List.all_eq_true.1 n e (List.mem_reverse.1 m)
  cases e with
  | prove => exact List.isEmpty_iff.1 (Bool.and_eq_true_iff.1 a).2
  | agg => cases b
  | block => exact if_pos (of_decide_eq_true (List.all_eq_true.1 o _ (List.mem_reverse.1 m)))
  | _ => rfl
theorem wide_good {D mde} {B : List Ev → Bool} {p : Play D accts roles} (m : ∀ x, B x = true → inPlain x = true ∧ rigid roles x.reverse = true)
    (g : p.good mde B = true) : p.good mde inPlain = true ∧ rigid roles p.w.ev = true :=
  let ⟨a, b⟩ := Bool.and_eq_true_iff.1 g; ⟨Bool.and_eq_true_iff.2 ⟨a, (m _ b).1⟩, List.reverse_reverse p.w.ev ▸ (m _ b).2⟩
variable (P two R)
/-- what the one-world and the public lemmas give -/
structure Parts : Prop where
  one : ∀ accts roles (p : KP P two R accts roles), p.good .fresh inPlain = true → rigid roles p.w.ev = true → Forms p ∧ Table p
  pub : ∀ accts roles (p q : KP P two R accts roles), p.good .fresh inPlain = true → q.good .fresh inPlain = true →
    rigid roles p.w.ev = true → rigid roles q.w.ev = true → OEq p.lt q.lt (p.seen 1) (q.seen 1) →
    Pub p q (C2 (Z (p.seen 1) (q.seen 1))) ∧ PubOrd p q (C2 (Z (p.seen 1) (q.seen 1)))
variable {P two R}
theorem static_wide (h : Parts P two R) {B : List Ev → Bool} (m : ∀ x, B x = true → inPlain x = true ∧ rigid roles x.reverse = true) :
    StaticAt (designQ P two R) .fresh B shapeM accts roles := by
  intro p q g g' l e
  obtain ⟨g, r⟩ := wide_good m g; obtain ⟨g', r'⟩ := wide_good m g'
  have a := h.pub _ _ p q g g' r r' e; have a' := h.pub _ _ q p g' g r' r (oeq_symm e); rw [z_flip] at a'
  obtain ⟨π, b, _, dm⟩ := shape_inv l
  obtain ⟨F, T⟩ := h.one _ _ p g r; obtain ⟨F', T'⟩ := h.one _ _ q g' r'
  have c : Cx p q π (Z (p.seen 1) (q.seen 1)) := ⟨(Bool.and_eq_true_iff.1 g).2, (Bool.and_eq_true_iff.1 g').2, F, F', T, T',
    a.1, a'.1, (oeq_iff.1 e).2.1, b, dm,
    fun _ _ s => ⟨old_seen F.len.2 (List.of_mem_zip s).1, old_seen F'.len.2 (List.of_mem_zip s).2⟩, ⟨r, r'⟩, a.2, a'.2⟩
  refine ⟨_, c.biU, fun y m => c.sup (.base m), ?_⟩
  cases n : p.ms.length with
  | zero =>
    rw [List.eq_nil_of_length_eq_zero (F.len.2.trans n), List.eq_nil_of_length_eq_zero (F'.len.2.trans (c.pub.len ▸ n))]; exact .nil
  | succ k => rw [take_one F.len.2 n.symm, take_one F'.len.2 (c.pub.len ▸ n.symm), ← n]; exact .cons (c.last n.symm) .nil
theorem Static.sub {D mde L} {A B : List Ev → Bool} (s : Static D mde A L) (m : ∀ x, B x = true → A x = true) : Static D mde B L :=
  have g : ∀ {accts roles} (p : Play D accts roles), p.good mde B = true → p.good mde A = true :=
    fun _ g => Bool.and_eq_true_iff.2 ((Bool.and_eq_true_iff.1 g).imp_right (m _))
  fun a r p q x y => s a r p q (g p x) (g q y)
theorem hostile_all {e} (h : hostileEv e = true) : allowAll e = true := by
  cases e with
  | reveal y => cases y <;> first | exact h | cases h
  | _ => first | exact h | cases h
theorem unlink_plain {x} (h : inUnlink x = true) (k : okAll x = true) : plain allowAll x = true := by
  obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 h
  refine plain_mono (fun e u v => ?_) b
  cases e with
  | ask _ _ _ n pol =>
    exact Bool.and_eq_true_iff.2 ⟨List.all_eq_true.1 k _ u, (Bool.and_eq_true_iff.1 (List.all_eq_true.1 (Bool.and_eq_true_iff.1 a).2 (n, pol) (List.mem_filterMap.2 ⟨_, u, rfl⟩))).1⟩
  | absorb => rfl
  | _ => exact hostile_all v
theorem oob_plain {x} (h : inNoteOOB x = true) : plain allowAll x = true := plain_mono (fun e _ v => by
  cases e with
  | reveal y => cases y with | note n => cases n <;> exact v | _ => exact hostile_all v
  | _ => exact hostile_all v) h
end DevicePrivacy.LedgerRules.Criterion
#print axioms LedgerRules.Criterion.static_wide
