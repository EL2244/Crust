import LedgerRules.RecipePairs
/-! OEq as a bi-unique, order-keeping relation; documents place by place; wire order. -/
namespace LedgerRules.Criterion
open Term (ofList)
variable {S : Term → Term → Prop} {α β : Type}
/-- words at equal places -/
def Z (d d' : Doc Term) (a b : Term) : Prop := (a, b) ∈ d.words.zip d'.words
def OrdPair (lt : α → α → Bool) (lt' : β → β → Bool) (R : α → β → Prop) : Prop := ∀ a b a' b', R a b → R a' b' → lt a a' = lt' b b'
theorem run_cl {φ ψ : List Term} (e : φ.length = ψ.length) : ∀ (r : Term) (l), Term.built atomOk l r = true →
    Cl (fun a b => (a, b) ∈ φ.zip ψ) l (r.run φ) (r.run ψ) := by
  intro r
  induction r with
  | cons a r i j => intro l; cases l <;> simp only [Term.built, Bool.and_eq_true]; exact nofun; exact fun h => .cons (i _ h.1) (j _ h.2)
  | h g a i => intro l; cases l <;> simp only [Term.built, Bool.false_or]; exact fun h => .h g (i _ h); exact nofun
  | seed i =>
    intro l; cases l
    · intro _; simp only [Term.run, List.getD_eq_getElem?_getD]
      by_cases h : i < φ.length
      · rw [List.getElem?_eq_getElem h, List.getElem?_eq_getElem (e ▸ h)]
        exact .base (List.mem_iff_getElem?.2 ⟨i, List.getElem?_zip_eq_some.2 ⟨List.getElem?_eq_getElem _, List.getElem?_eq_getElem _⟩⟩)
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]; exact .num 0
    · exact nofun
  | nil => intro l; cases l; exact nofun; exact fun _ => .nil
  | adv => intro l; cases l; exact fun _ => .adv _; exact nofun
  | _ => intro l; cases l; exact fun _ => .num _; exact nofun
theorem run_list (φ) : ∀ l, (ofList l).run φ = ofList (l.map (·.run φ)) | [] => rfl | _ :: l => congrArg (Term.cons _) (run_list φ l)
theorem cl_run {φ ψ : List Term} {l a b} (c : Cl (fun a b => (a, b) ∈ φ.zip ψ) l a b) :
    ∃ r : Term, Term.built atomOk l r = true ∧ r.run φ = a ∧ r.run ψ = b := by
  induction c with
  | base s =>
    obtain ⟨i, s⟩ := List.mem_iff_getElem?.1 s; have s := List.getElem?_zip_eq_some.1 s
    exact ⟨.seed i, rfl, by simp [Term.run, s.1], by simp [Term.run, s.2]⟩
  | num k => exact ⟨.num k, rfl, rfl, rfl⟩ | adv k => exact ⟨.adv k, rfl, rfl, rfl⟩ | nil => exact ⟨.nil, rfl, rfl, rfl⟩
  | cons _ _ i j => obtain ⟨r, i, rfl, rfl⟩ := i; obtain ⟨s, j, rfl, rfl⟩ := j; exact ⟨.cons r s, Bool.and_eq_true_iff.2 ⟨i, j⟩, rfl, rfl⟩
  | h g _ i => obtain ⟨r, i, rfl, rfl⟩ := i; exact ⟨.h g r, i, rfl, rfl⟩
theorem skel_len : ∀ {d : Doc α} {d' : Doc β}, d.skel = d'.skel → d.words.length = d'.words.length := by
  intro d; induction d <;> intro d' e <;> cases d' <;> simp only [Doc.skel, Doc.cons.injEq, Doc.set.injEq, reduceCtorEq] at e <;> try rfl
  · next i j _ _ => simp only [Doc.words, List.length_append, i e.1, j e.2]
  · next i _ => exact (i e :)
theorem oeq_iff {lt lt' d d'} : OEq lt lt' d d' ↔ d.skel = d'.skel ∧ BiU (Z d d') ∧ OrdPair lt lt' (C2 (Z d d')) := by
  refine and_congr_right fun e => ⟨fun h => ⟨fun _ _ _ _ x y => ?_, fun _ _ _ _ x y => ?_⟩, fun h r s a b => ?_⟩
  · obtain ⟨r, i, rfl, rfl⟩ := cl_run x; obtain ⟨s, j, rfl, rfl⟩ := cl_run y; exact (h r s i j).1
  · obtain ⟨r, i, rfl, rfl⟩ := cl_run x; obtain ⟨s, j, rfl, rfl⟩ := cl_run y; exact (h r s i j).2
  · have x := run_cl (skel_len e) r _ a; have y := run_cl (skel_len e) s _ b
    exact ⟨h.1 _ _ _ _ x y, h.2 _ _ _ _ x y⟩

/-- same shape and numbers, words related place by place -/
inductive PR (R : α → β → Prop) : Doc α → Doc β → Prop
  | w {x y} : R x y → PR R (.w x) (.w y)
  | n (k) : PR R (.n k) (.n k)
  | nil : PR R .nil .nil
  | cons {a a' b b'} : PR R a a' → PR R b b' → PR R (.cons a b) (.cons a' b')
  | set {a b} : PR R a b → PR R (.set a) (.set b)
variable {R R' : α → β → Prop}
theorem pr_iff {d d'} : PR R d d' ↔ d.skel = d'.skel ∧ ∀ y ∈ d.words.zip d'.words, R y.1 y.2 := by
  refine ⟨fun h => ?_, ?_⟩
  · induction h with
    | w r => exact ⟨rfl, by simpa [Doc.words] using r⟩
    | n | nil => exact ⟨rfl, nofun⟩
    | cons _ _ i j =>
      refine ⟨by simp only [Doc.skel, i.1, j.1], ?_⟩
      simp only [Doc.words, List.zip_append (skel_len i.1), List.mem_append]; exact fun y m => m.elim (i.2 y) (j.2 y)
    | set _ i => exact ⟨congrArg _ i.1, i.2⟩
  · induction d generalizing d' <;> cases d' <;> simp only [Doc.skel, Doc.cons.injEq, Doc.set.injEq, Doc.n.injEq, reduceCtorEq, false_and, false_imp_iff]
    · exact fun h => .w (h.2 (_, _) (.head _))
    · exact fun h => h.1 ▸ .n _
    · exact fun _ => .nil
    · next i j _ _ =>
      intro ⟨e, h⟩; simp only [Doc.words, List.zip_append (skel_len e.1), List.mem_append] at h
      exact .cons (i ⟨e.1, fun y m => h y (.inl m)⟩) (j ⟨e.2, fun y m => h y (.inr m)⟩)
    · next i _ => exact fun h => .set (i h)
theorem PR.mono {d d'} (h : PR R d d') (m : ∀ a ∈ d.words, ∀ b ∈ d'.words, R a b → R' a b) : PR R' d d' :=
  pr_iff.2 ⟨(pr_iff.1 h).1, fun y q => m _ (List.of_mem_zip q).1 _ (List.of_mem_zip q).2 ((pr_iff.1 h).2 y q)⟩
theorem PR.flip {d d'} (h : PR R d d') : PR (flip R) d' d := by induction h <;> constructor <;> assumption
theorem PR.eq {d d' : Doc α} (h : PR Eq d d') : d = d' := by induction h <;> simp_all
theorem PR.left {d d'} (h : PR R d d') : ∀ a ∈ d.words, ∃ b ∈ d'.words, R a b := by
  induction h with
  | w r => exact fun a m => ⟨_, .head _, List.mem_singleton.1 m ▸ r⟩
  | n | nil => exact nofun
  | cons _ _ i j =>
    exact fun a m => (List.mem_append.1 m).elim (fun m => let ⟨b, x, y⟩ := i a m; ⟨b, List.mem_append_left _ x, y⟩)
      fun m => let ⟨b, x, y⟩ := j a m; ⟨b, List.mem_append_right _ x, y⟩
  | set _ i => exact i
theorem oeq_pr {lt lt' d d'} (h : OEq lt lt' d d') : PR (Z d d') d d' := pr_iff.2 ⟨h.1, fun _ => id⟩
theorem oeq_of {lt lt' d d'} (b : BiU S) (o : OrdPair lt lt' (C2 S)) (h : PR (C2 S) d d') : OEq lt lt' d d' :=
  have m : ∀ a b, Z d d' a b → C2 S a b := fun a b => (pr_iff.1 h).2 (a, b)
  oeq_iff.2 ⟨(pr_iff.1 h).1, b.mono m, fun _ _ _ _ x y => o _ _ _ _ (x.mono m) (y.mono m)⟩
theorem oeq_symm {lt lt' d d'} (h : OEq lt lt' d d') : OEq lt' lt d' d := ⟨h.1.symm, fun r s a b => ⟨(h.2 r s a b).1.symm, (h.2 r s a b).2.symm⟩⟩
theorem PR.list : ∀ {z : List (Doc α × Doc β)}, (∀ y ∈ z, PR R y.1 y.2) → PR R (.list (z.map (·.1))) (.list (z.map (·.2)))
  | [], _ => .nil | _ :: _, q => .cons (q _ (.head _)) (PR.list fun y m => q y (.tail _ m))
theorem PR.unlist : ∀ {l : List (Doc α)} {d}, PR R (.list l) d → ∃ z : List (Doc α × Doc β), (∀ y ∈ z, PR R y.1 y.2) ∧ l = z.map (·.1) ∧ d = .list (z.map (·.2))
  | [], _, q => by cases q; exact ⟨[], nofun, rfl, rfl⟩
  | a :: _, _, q => by
    cases q with | cons x y =>
    obtain ⟨z, p, rfl, rfl⟩ := y.unlist
    exact ⟨(a, _) :: z, List.forall_mem_cons.2 ⟨x, p⟩, rfl, rfl⟩
theorem toList_list : ∀ l : List (Doc α), (Doc.list l).toList = l | [] => rfl | a :: l => congrArg (a :: ·) (toList_list l)
theorem dlist_inj {a b : List (Doc α)} (e : Doc.list a = Doc.list b) : a = b := by rw [← toList_list a, e, toList_list]
theorem DP.mono {d d'} (h : DP R d d') : (∀ a ∈ d.words, ∀ b, R a b → R' a b) → DP R' d d' := by
  induction h with
  | w r => exact fun m => .w (m _ (.head _) _ r)
  | n => exact fun _ => .n _ | nil => exact fun _ => .nil
  | cons _ _ i j => exact fun m => .cons (i fun a q => m a (List.mem_append_left _ q)) (j fun a q => m a (List.mem_append_right _ q))
  | set _ p i => exact fun m => .set (i m) p
theorem DP.list : ∀ {z : List (Doc α × Doc β)}, (∀ y ∈ z, DP R y.1 y.2) → DP R (.list (z.map (·.1))) (.list (z.map (·.2)))
  | [], _ => .nil | _ :: _, q => .cons (q _ (.head _)) (DP.list fun y m => q y (.tail _ m))

/-! wire order -/
section
variable {lt : α → α → Bool} (h : StrictTotal lt)
include h
theorem cmp_swap (a b : Doc α) : Doc.cmp lt b a = (Doc.cmp lt a b).swap := by
  induction a generalizing b <;> cases b <;> simp only [Doc.cmp, Ordering.swap_then, Int.compare_swap, Ordering.swap_lt, Ordering.swap_gt, Ordering.swap_eq, *]
  next a b =>
    have := h.2.1 a b a; have := h.1 a
    cases p : lt a b <;> cases q : lt b a <;> simp_all
theorem cmp_eq {a b : Doc α} (e : Doc.cmp lt a b = .eq) : a = b := by
  induction a generalizing b <;> cases b <;> simp only [Doc.cmp, Ordering.then_eq_eq, Int.compare_eq_eq, reduceCtorEq] at e
  · next a b => have := h.2.2 a b; cases p : lt a b <;> cases q : lt b a <;> simp_all
  · rw [e]
  · rfl
  · next i j _ _ => rw [i e.1, j e.2]
  · next i _ => rw [i e]
theorem cmp_trans {a b c : Doc α} (x : Doc.cmp lt a b = .lt) (y : Doc.cmp lt b c = .lt) : Doc.cmp lt a c = .lt := by
  induction a generalizing b c <;> cases b <;> cases c <;>
    simp only [Doc.cmp, Ordering.then_eq_lt, Int.compare_eq_lt, reduceCtorEq] at x y ⊢
  · next a b c => have := h.2.1 a b c; cases p : lt a b <;> cases q : lt b c <;> cases r : lt b a <;> cases s : lt c b <;> simp_all
  · omega
  · next i j _ _ _ _ =>
    rcases x with x | ⟨x, x'⟩ <;> rcases y with y | ⟨y, y'⟩
    · exact .inl (i x y)
    · exact .inl (cmp_eq h y ▸ x)
    · exact .inl (cmp_eq h x ▸ y)
    · exact .inr ⟨cmp_eq h y ▸ x, j x' y'⟩
  · next i _ _ => exact i x y
theorem sort_sorted {γ} (f : γ → Doc α) (l : List γ) : (Doc.sortOn lt f l).Pairwise fun a b => (Doc.cmp lt (f a) (f b) != .gt) = true := by
  refine List.pairwise_mergeSort (fun a b c x y => ?_) (fun a b => ?_) l
  · cases p : Doc.cmp lt (f a) (f b) <;> cases q : Doc.cmp lt (f b) (f c) <;> simp only [p, q, reduceCtorEq, bne_self_eq_false] at x y
    · rw [cmp_trans h p q]; rfl
    · rw [← cmp_eq h q, p]; rfl
    · rw [cmp_eq h p, q]; rfl
    · rw [cmp_eq h p, q]; rfl
  · rw [cmp_swap h (f a)]; cases Doc.cmp lt (f a) (f b) <;> rfl
/-- sorting forgets the order given -/
theorem sort_perm_eq {γ} {f : γ → Doc α} (inj : ∀ a b, f a = f b → a = b) {l l' : List γ} (p : l.Perm l') : Doc.sortOn lt f l = Doc.sortOn lt f l' := by
  refine List.Perm.eq_of_pairwise (fun a b _ _ x y => inj _ _ (cmp_eq h ?_)) (sort_sorted h f l) (sort_sorted h f l')
    ((List.mergeSort_perm _ _).trans (p.trans (List.mergeSort_perm _ _).symm))
  rw [cmp_swap h (f a)] at y; cases e : Doc.cmp lt (f a) (f b) <;> simp [e] at x y ⊢
end
variable {lt : α → α → Bool} {lt' : β → β → Bool}
theorem cmp_pr (o : OrdPair lt lt' R) {a b} (x : PR R a b) : ∀ {a' b'}, PR R a' b' → Doc.cmp lt a a' = Doc.cmp lt' b b' := by
  induction x <;> intro _ _ y <;> cases y <;> simp only [Doc.cmp]
  · next r _ _ s => rw [o _ _ _ _ r s, o _ _ _ _ s r]
  · next i j _ _ _ _ u v => rw [i u, j v]
  · next i _ _ u => exact i u
theorem wire_list (lt : α → α → Bool) : ∀ l, (Doc.list l).wire lt = .list (l.map (·.wire lt)) | [] => rfl | _ :: l => congrArg (Doc.cons _) (wire_list lt l)
/-- WIRE. Related documents, written in wire order under orders that agree, are related place by place. -/
theorem wire_pr (t : StrictTotal lt') (o : OrdPair lt lt' R) {d d'} (h : DP R d d') : PR R (d.wire lt) (d'.wire lt') := by
  induction h with
  | w r => exact .w r | n => exact .n _ | nil => exact .nil
  | cons _ _ i j => exact .cons i j
  | set _ p i =>
    simp only [Doc.wire, wire_list, toList_list] at i ⊢
    obtain ⟨z, q, e1, e2⟩ := i.unlist
    rw [← sort_perm_eq (f := id) t (fun _ _ => id) (p.map _), e1, dlist_inj e2, Doc.sortOn, Doc.sortOn,
      ← List.map_mergeSort (r := fun a b => Doc.cmp lt a.1 b.1 != .gt) (fun _ _ _ _ => rfl),
      ← List.map_mergeSort (r := fun a b => Doc.cmp lt a.1 b.1 != .gt) (fun a x b y => by rw [cmp_pr o (q a x) (q b y)]; rfl)]
    exact .set (.list fun y m => q y (List.mem_mergeSort.1 m))
theorem toList_words : ∀ d : Doc α, d.toList.flatMap Doc.words = d.words := by
  intro d; induction d <;> simp_all [Doc.toList, Doc.words]
theorem mem_wire {x} : ∀ {d : Doc α}, x ∈ (d.wire lt).words ↔ x ∈ d.words := by
  intro d
  induction d with
  | cons a b i j => simp only [Doc.wire, Doc.words, List.mem_append, i, j]
  | set d i => simp only [Doc.wire, Doc.words, Doc.list_words, ← i]; rw [← toList_words]; simp [Doc.sortOn]
  | _ => rfl
theorem pr_refl {R : α → α → Prop} : ∀ {d : Doc α}, (∀ a ∈ d.words, R a a) → PR R d d
  | .w _, h => .w (h _ (.head _)) | .n _, _ => .n _ | .nil, _ => .nil | .set _, h => .set (pr_refl h)
  | .cons .., h => .cons (pr_refl fun a m => h a (List.mem_append_left _ m)) (pr_refl fun a m => h a (List.mem_append_right _ m))
/-- the wire form reads the order of the document's own words only -/
theorem wire_congr {l2 : α → α → Bool} : ∀ {d : Doc α}, (∀ a ∈ d.words, ∀ b ∈ d.words, lt a b = l2 a b) → d.wire lt = d.wire l2 := by
  intro d h
  induction d with
  | cons a b i j =>
    simp only [Doc.wire, i fun a x b y => h a (List.mem_append_left _ x) b (List.mem_append_left _ y),
      j fun a x b y => h a (List.mem_append_right _ x) b (List.mem_append_right _ y)]
  | set d i =>
    have k : ∀ a ∈ (d.wire l2).toList, PR (fun a b => a = b ∧ a ∈ d.words) a a := fun a m => pr_refl fun x q =>
      ⟨rfl, mem_wire.1 (toList_words (d.wire l2) ▸ List.mem_flatMap.2 ⟨a, m, q⟩)⟩
    have := List.map_mergeSort (f := id) (r := fun a b => Doc.cmp lt a b != .gt) (s := fun a b => Doc.cmp l2 a b != .gt) fun a x b y => by
      rw [cmp_pr (lt' := l2) (fun a _ b _ ⟨rfl, x⟩ ⟨rfl, y⟩ => h a x b y) (k a x) (k b y)]; rfl
    simp only [Doc.wire, i h, Doc.sortOn, id]; rw [List.map_id, List.map_id] at this; rw [this]
  | _ => rfl
end LedgerRules.Criterion
