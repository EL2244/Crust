import LedgerRules.PoolPackSimulation
import LedgerRules.NoPackTransfer
/-! Transfer to the recursive design's model with pool packs shown: parts add fresh words, pinned by their first send. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Criterion.UnseenMerges.PoolPartsShown.HonestTransfer
open LedgerRules.ChainCircuits LedgerRules.Priv.TallyMatch LedgerRules.Priv.DeliverySim TwoOrders.WireForms.DroppedParts Pool List
section
variable {S A : Term → Term → Prop} {N : Nat → Nat → Prop}
theorem cl_down (n : ∀ a b, A a b → ¬ No N a) {l a b} (c : Cl (fun a b => S a b ∨ A a b) l a b) : No N a → Cl S l a b := by
  induction c with
  | base s => exact fun h => .base (s.resolve_right fun s => n _ _ s h)
  | num => exact fun _ => .num _ | adv => exact fun _ => .adv _ | nil => exact fun _ => .nil
  | cons _ _ i j => exact fun h => .cons (i h.1) (j h.2)
  | h g _ i => exact fun h => .h g (i h)
theorem half2 (u : ∀ a b b', C2 S a b → C2 S a b' → b = b') (s : ∀ a b, S a b → No N a) (n : ∀ a b, A a b → ∃ i j, a = .coin i j ∧ N i j)
    (f : ∀ a b b', A a b → A a b' → b = b') : ∀ k a, sizeOf a < k → ∀ b b', C2 (fun a b => S a b ∨ A a b) a b → C2 (fun a b => S a b ∨ A a b) a b' → b = b'
  | k + 1, a, lt, b, b', x, y => by
    have n' : ∀ a b, A a b → ¬ No N a := fun a b h => let ⟨_, _, e, q⟩ := n a b h; e ▸ fun z => z q
    by_cases h : No N a; exact u _ _ _ (cl_down n' x h) (cl_down n' y h)
    replace x := x.head; replace y := y.head
    rcases x with (x | x) | x; exact absurd (s _ _ x) h
    all_goals rcases y with (y | y) | y; exact absurd (s _ _ y) h
    · exact f _ _ _ x y
    · obtain ⟨_, _, rfl, _⟩ := n _ _ x; cases y
    · obtain ⟨_, _, rfl, _⟩ := n _ _ y; cases x
    · generalize e : a = a' at y
      cases x <;> cases y <;> try cases e
      · rfl
      · rfl
      · rename_i g z p g' z' q
        injection e with e1 e2
        rw [e1, sn_eq (list_inj e2) fun v m v' m' e => half2 u s n f k v.1
          (by have := size_mem (List.mem_map_of_mem (f := (·.1)) m); simp [fs] at lt; omega) _ _ (p v m) (e ▸ q v' m')]
end
variable {P : Par} {two : Bool} {R : Nat} {accts : List Acct} {roles : List LedgerRules.Role} {u v : KP P two R accts roles} {p q : SP P two R accts roles} {g : CoreLeakView.Dial}
theorem Pair.good (a : Pair u p) {mde B} : p.good mde B = u.good mde B := by
  rw [Play.good, Play.good, a.ev.1, a.ev.2.2, taped, taped, List.reverse_inj.1 a.ev.1, named_same a.inp]
theorem keeps (D : DialOk g P) (a : Pair u p) (f : Fol accts roles g u.w) : Keeps (keepK (CoreLeakView.run g u.x)) (PW p) := fun i j k ku z x y e => by
  have U := uq f.sim.p D f.reach f.pas
  have fm : ∀ {y e y' e'}, FM u.w (CoreLeakView.run g u.x) y e → FM u.w (CoreLeakView.run g u.x) y' e' → (y.1.p.me = y'.1.p.me ↔ e.1.m (symOps u.lt) P = e'.1.m (symOps u.lt) P) := by
    rintro _ _ _ _ ⟨r, x, _, c, _, e, k, _⟩ ⟨r', x', _, c', _, e', k', _⟩
    rw [e, e', k.hd.1, k'.hd.1]; show (AllowedLeakage.Tab.plan _ r).q.me = (AllowedLeakage.Tab.plan _ r').q.me ↔ _
    erw [(f.sim.p.yes r x c.1).hd.2.1, (f.sim.p.yes r' x' c'.1).hd.2.1]
    refine ⟨fun h => ?_, fun h => congrArg _ (U.as r x r' x' c c' (.inr ?_))⟩
    · cases Nat.eq_of_mul_eq_mul_left (by decide) h; cases c.1.symm.trans c'.1; rfl
    · rw [(f.sim.p.yes r x c.1).id, (f.sim.p.yes r' x' c'.1).id, if_pos c.2, if_pos c'.2]; exact congrArg some h
  obtain ⟨k', x', e1⟩ := a.pk i k x; obtain ⟨ku', y', e2⟩ := a.pk j ku y
  have A : BG _ _ _ := (f.sim.k.yes i k' x').2.1.2.2.2.2; have B : BG _ _ _ := (f.sim.k.yes j ku' y').2.1.2.2.2.2
  rw [e1] at A; rw [e2, e] at B
  rw [Bool.eq_iff_iff, keepK, any_eq_true]; erw [mem_ids]
  simp only [any_eq_true, beq_iff_eq]
  have lt : ∀ b : Body Term, b.m (symOps p.lt) P = b.m (symOps u.lt) P := fun _ => by rw [a.lt]
  refine ⟨fun ⟨s, m, h⟩ => ?_, fun ⟨s, m, s', m', h⟩ => ?_⟩
  · obtain ⟨b, mb, r⟩ := A.r s m; obtain ⟨c, mc, r'⟩ := B.r z (.head _)
    exact ⟨b, mb, c, mc, (fm r' r).2 (by rw [← lt, ← lt]; exact h.symm)⟩
  · obtain ⟨b, mb, r⟩ := A.l s m; obtain ⟨c, mc, r'⟩ := B.l s' m'; cases mem_singleton.1 mc
    exact ⟨b, mb, by rw [lt, lt]; exact ((fm r' r).1 h).symm⟩
def Rows (g : CoreLeakView.Dial) (C : List LedgerRules.Role) (x y : List Ev) : Prop := ∀ (k : Nat) e e', x[k]? = some e → y[k]? = some e' → rowE g C x e = rowE g C y e'
theorem rows_eq {ρ : Nat → Nat → Prop} {f f' : Ev → Option (List Nat)} {x y : List Ev} (r : DM ρ (.list (x.map fun e => rowD (f e))) (.list (y.map fun e => rowD (f' e)))) :
    ∀ (k : Nat) e e', x[k]? = some e → y[k]? = some e' → f e = f' e' := by
  have ns : ∀ l l' : List Nat, DM ρ (.list (l.map fun k : Nat => .n k)) (.list (l'.map fun k : Nat => .n k)) → l = l' := fun l => by
    induction l with
    | nil => intro l' h; cases l'; rfl; cases h
    | cons a l i =>
      intro l' h; cases l'; cases h
      obtain ⟨x, y⟩ := Priv.TallyMatch.dm_cons.1 h; rw [i _ y]; exact congrArg (· :: _) (Int.natCast_inj.1 ((fun _ _ h => by cases h; rfl : ∀ a b, DM ρ (.n a) (.n b) → a = b) _ _ x))
  induction x generalizing y with
  | nil => exact fun _ _ _ h => nomatch h
  | cons a x i =>
    cases y; cases r
    obtain ⟨r1, r2⟩ := Priv.TallyMatch.dm_cons.1 r
    intro k e e' s t; cases k
    · cases s; cases t; dsimp only at r1; generalize f _ = c at r1; generalize f' _ = c' at r1
      cases c <;> cases c' <;> first | rfl | exact congrArg _ (ns _ _ (Priv.TallyMatch.dm_cons.1 r1).2) | cases r1
    · exact i r2 _ _ _ s t
theorem leak_inv (D : DOk g) {C x y} (h : LeakEq (leakP g C x) (leakP g C y)) : HK g C x y ∧ Rows g C x y := by
  obtain ⟨ρ, b, m⟩ := dm_iso h; obtain ⟨m, r⟩ := Priv.TallyMatch.dm_cons.1 m
  obtain ⟨π0, B, m⟩ := dm_unnumber b m; obtain ⟨s, ex⟩ := Priv.TallyMatch.dm_cons.1 m; obtain ⟨R, π, d, sub⟩ := dl_of_dm (std_K D).1 B s
  exact ⟨⟨R, π, π0, fun X Y τ τ' a b e => ⟨D, d, B, sub, ex, a, b, e, fun _ _ => .rfl, fun _ _ => ⟨.rfl, .rfl, id, fun _ _ => ⟨id, id⟩⟩, fun _ => ⟨.rfl, .rfl⟩⟩⟩, rows_eq r⟩
theorem Rows.seen {C x y} (h : Rows g C x y) {k : Nat} {e e'} (a : x[k]? = some e) (b : y[k]? = some e') : seenE C e = seenE C e' := by
  have : ∀ x e, seenE C e = (rowE g C x e).isSome := fun x e => by cases e <;> first | rfl | (simp only [seenE, rowE]; split <;> simp_all)
  rw [this x, h k _ _ a b, ← this]
def Sn (C : List LedgerRules.Role) (x y : List Ev) : Prop := ∀ (k : Nat) e e', x[k]? = some e → y[k]? = some e' → seenE C e = seenE C e'
theorem Rows.sn {C x y} (h : Rows g C x y) : Sn C x y := fun _ _ _ => h.seen
variable (a : Pair u p) (b : Pair v q) {S : Term → Term → Prop} (o : OrdPair u.lt v.lt (C2 S))
include a b o
theorem at_ent (r : LR (PR (C2 S)) (u.ms.map Move.input) (v.ms.map Move.input)) {j : Nat} {d d'} (x : p.w.view.reverse[j]? = some d) (y : q.w.view.reverse[j]? = some d') :
    ∃ e e' s s', u.x[j]? = some e ∧ v.x[j]? = some e' ∧ EP (symEnv accts roles p.lt) (PW p).pack? e s d ∧ EP (symEnv accts roles q.lt) (PW q).pack? e' s' d' ∧
      (PR (C2 S) ((ent u j).wire u.lt) ((ent v j).wire v.lt) ↔ PR (C2 S) (s.wire u.lt) (s'.wire v.lt)) := by
  have l : j < u.ms.length := by simpa [a.len] using (List.getElem?_eq_some_iff.1 x).1
  have l' : j < v.ms.length := r.1 |> fun e => by simp only [length_map] at e; exact e ▸ l
  have z := List.getElem?_eq_getElem (lens.1 ▸ l : j < u.x.length); have z' := List.getElem?_eq_getElem (lens.1 ▸ l' : j < v.x.length)
  obtain ⟨s, t, c⟩ := a.ent j _ _ z x; obtain ⟨s', t', c'⟩ := b.ent j _ _ z' y
  exact ⟨_, _, s, s', z, z', c, c', te_any v.ord o t t' (kind l z) (kind l' z') (r.2 j _ _ (RigidEntries.inp_get l) (RigidEntries.inp_get l'))⟩
omit o in
theorem seen_iff {i} : (PR (C2 S) (u.seen i) (v.seen i) ↔ LR (PR (C2 S)) (u.ms.map Move.input) (v.ms.map Move.input) ∧
      ∀ j, j + i < u.ms.length → PR (C2 S) ((ent u j).wire u.lt) ((ent v j).wire v.lt)) ∧
    (PR (C2 S) (p.seen i) (q.seen i) ↔ LR (PR (C2 S)) (u.ms.map Move.input) (v.ms.map Move.input) ∧ ∀ j d d', j + i < u.ms.length →
      p.w.view.reverse[j]? = some d → q.w.view.reverse[j]? = some d' → PR (C2 S) (d.wire u.lt) (d'.wire v.lt)) := by
  have k : ∀ {l l' : List (Doc Term)} {f f' : Doc Term → Doc Term} {n}, l.length = n → l'.length = n → (LR (PR (C2 S)) ((l.drop i).map f) ((l'.drop i).map f') ↔
      ∀ j d d', j + i < n → l.reverse[j]? = some d → l'.reverse[j]? = some d' → PR (C2 S) (f d) (f' d')) := fun {l l' f f' n} e e' => by
    have g : ∀ {l : List (Doc Term)} {f : Doc Term → Doc Term} {j d}, l.length = n → j + i < n → l.reverse[j]? = some d → ((l.drop i).map f).reverse[j]? = some (f d) :=
      fun e h x => by rw [← map_reverse, reverse_drop, getElem?_map, getElem?_take, if_pos (by omega), x]; rfl
    refine lr_rev.trans ⟨fun h j d d' c x y => h.2 j _ _ (g e c x) (g e' c y), fun h => ⟨by simp [e, e'], fun j _ _ x y => ?_⟩⟩
    obtain ⟨_, x', rfl⟩ := rev_get x; obtain ⟨_, y', rfl⟩ := rev_get y
    exact h j _ _ (by have := (List.getElem?_eq_some_iff.1 x).1; simp [e] at this; omega) x' y'
  simp only [Play.seen, pr_cons, pr_list, append_nil, a.inp, b.inp]
  have n : LR (PR (C2 S)) (u.ms.map Move.input) (v.ms.map Move.input) → v.ms.length = u.ms.length := fun r => by simpa using r.1.symm
  refine ⟨and_congr_right fun r => (k lens.2 (lens.2.trans (n r))).trans ⟨fun h j l => h j _ _ l ?_ ?_, fun h j d d' l x y => ?_⟩,
    and_congr_right fun r => (k a.len (b.len.trans (n r))).trans (by simp only [show ∀ d, Doc.wire p.lt d = Doc.wire u.lt d from fun _ => by rw [a.lt], show ∀ d, Doc.wire q.lt d = Doc.wire v.lt d from fun _ => by rw [b.lt]])⟩
  · rw [ent, getD_eq_getElem?_getD, getElem?_eq_getElem (by simp [lens.2]; omega)]; rfl
  · rw [ent, getD_eq_getElem?_getD, getElem?_eq_getElem (by simp [lens.2, n r]; omega)]; rfl
  · have := h j l; rwa [ent, ent, getD_eq_getElem?_getD, getD_eq_getElem?_getD, x, y] at this
theorem down (w : Sn roles u.x v.x) {i} (h : PR (C2 S) (p.seen i) (q.seen i)) : PR (C2 S) (u.seen i) (v.seen i) := by
  obtain ⟨r, h⟩ := (seen_iff a b).2.1 h
  refine (seen_iff a b).1.2 ⟨r, fun j l => ?_⟩
  obtain ⟨d, x⟩ : ∃ d, p.w.view.reverse[j]? = some d := ⟨_, getElem?_eq_getElem (by simp [a.len]; omega)⟩
  obtain ⟨d', y⟩ : ∃ d, q.w.view.reverse[j]? = some d := ⟨_, getElem?_eq_getElem (by have := r.1; simp [b.len] at this ⊢; omega)⟩
  have h := h j _ _ l x y
  obtain ⟨e, e', s, s', z, z', c, c', k⟩ := at_ent a b o r x y
  have sn := w _ _ _ z z'; refine k.2 ?_
  clear k x y
  cases c <;> cases c' <;> try exact h
  · rename_i n _ _ _ _ _ _ m _; exact nomatch n.symm.trans (sn.trans m)
  · exact nomatch (pr_cons.1 h).2
  · rename_i m _ n; exact nomatch n.symm.trans (sn.symm.trans m)
  · exact nomatch (pr_cons.1 h).2
  · simp only [Doc.list, Doc.wire, pr_cons] at h ⊢; exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1.1, h.2.2.2.2⟩
/-- entry j shows the wallet proof z of step t alone -/
def Alone (p : SP P two R accts roles) (j t : Nat) (z : Body Term × Nat × Term) : Prop := ∃ r n s, p.w.view.reverse[j]? = some (.cons r (.list [.n n, .w (rw_ t),
  .cons (pS p.lt P [z]) (.bag [(piece p.lt P t z).doc]), s]))
omit b o in
theorem first_send (k : Keeps (keepK (CoreLeakView.run g u.x)) (PW p)) (ro : rooted g roles u.x = true) {i l y} (m : .send i l ∈ u.x) (s : l.any roles.contains = true) (e : (PW p).pack? i = some y) :
    y.pack.2 ~ (leaves g u.x i).flatMap (pc (PW p)) ∧ ∀ c ∈ leaves g u.x i, Leaf (u.x.map prvE) (PW p) c ∧ ∃ l, u.x[Pool.first roles u.x c]? = some (.send c l) ∧ l.any roles.contains = true := by
  have h := a.pi _ k i y e
  refine ⟨h.1, fun c mc => ⟨h.2 c mc, ?_⟩⟩
  have := all_eq_true.1 ro _ m; simp only [s, Bool.not_true, Bool.false_or] at this
  have n := findIdx_lt_length_of_exists (any_eq_true.1 (all_eq_true.1 this c mc)); have f := findIdx_getElem (w := n)
  rw [Pool.first, getElem?_eq_getElem n]; generalize u.x[findIdx _ _] = e at f
  cases e with
  | send => obtain ⟨f1, f2⟩ := Bool.and_eq_true_iff.1 f; cases beq_iff_eq.1 f1; exact ⟨_, rfl, f2⟩
  | _ => cases f
theorem up' (w : Rows g roles u.x v.x) (k : Keeps (keepK (CoreLeakView.run g u.x)) (PW p)) (k' : Keeps (keepK (CoreLeakView.run g v.x)) (PW q)) (ro : rooted g roles u.x = true) (ro' : rooted g roles v.x = true)
    (at' : ∀ j t z t' z', Alone p j t z → Alone q j t' z' → Idle (u.x.map prvE) (3 * t) 63 → Idle (v.x.map prvE) (3 * t') 63 → C2 S (rw_ t) (rw_ t') → C2 S (.coin (3 * t) 63) (.coin (3 * t') 63))
    (h : PR (C2 S) (u.seen 0) (v.seen 0)) : PR (C2 S) (p.seen 0) (q.seen 0) := by
  obtain ⟨r, h⟩ := (seen_iff a b).1.1 h
  refine (seen_iff a b).2.2 ⟨r, fun j d d' l x y => ?_⟩
  obtain ⟨e, e', s, s', z, z', c, c', t⟩ := at_ent a b o r x y
  have sn := w.seen z z'; have h0 := t.1 (h j l); clear t x y
  cases c <;> cases c' <;> try exact h0
  · rename_i n _ _ _ _ _ _ m _; exact nomatch n.symm.trans (sn.trans m)
  · exact nomatch (pr_cons.1 h0).2
  · rename_i m _ n; exact nomatch n.symm.trans (sn.symm.trans m)
  · exact nomatch (pr_cons.1 h0).2
  rename_i i _ y _ _ _ m e i' _ y' _ _ _ m' e'
  suffices PR (C2 S) ((Doc.bag (y.pack.2.map Piece.doc)).wire u.lt) ((Doc.bag (y'.pack.2.map Piece.doc)).wire v.lt) by
    simp only [Doc.list, Doc.wire, pr_cons] at h0 ⊢; exact ⟨h0.1, h0.2.1, h0.2.2.1, ⟨h0.2.2.2.1, this⟩, h0.2.2.2.2⟩
  obtain ⟨A1, A2⟩ := first_send a k ro (mem_of_getElem? z) m e; obtain ⟨B1, B2⟩ := first_send b k' ro' (mem_of_getElem? z') m' e'
  have rw' := w j _ _ z z'; simp only [rowE] at rw'; erw [if_pos m, if_pos m'] at rw'
  have pm : (leaves g v.x i').map (Pool.first roles v.x) ~ (leaves g u.x i).map (Pool.first roles u.x) :=
    (mergeSort_perm ..).symm.trans (Option.some.inj rw' ▸ mergeSort_perm ..)
  obtain ⟨M, M1, M2⟩ := lr_permL (Q := fun n c => n = Pool.first roles v.x c) pm (l := leaves g v.x i') ⟨by simp, fun n _ _ s t => Option.some.inj (s.symm.trans (get_map _ t))⟩
  have L : LR (fun c c' => LR (fun y y' : Piece Term => DP (C2 S) y.doc y'.doc) (pc (PW p) c) (pc (PW q) c')) (leaves g u.x i) M := by
    refine ⟨by simpa using M1.1, fun n c c' s t => ?_⟩
    have f := M1.2 n _ _ (get_map _ s) t
    obtain ⟨⟨y, z, e, f1, id1⟩, _, g1, g2⟩ := A2 c (mem_of_getElem? s); obtain ⟨⟨y', z', e', f1', id1'⟩, _, g1', g2'⟩ := B2 c' (M2.subset (mem_of_getElem? t))
    rw [← f] at g1'; generalize Pool.first roles u.x c = j at g1 g1'
    have l : j < u.ms.length := lens.1 ▸ (List.getElem?_eq_some_iff.1 g1).1
    obtain ⟨d, x⟩ : ∃ d, p.w.view.reverse[j]? = some d := ⟨_, getElem?_eq_getElem (by simpa [a.len] using l)⟩
    obtain ⟨d', x'⟩ : ∃ d, q.w.view.reverse[j]? = some d := ⟨_, getElem?_eq_getElem (by have := r.1; simp [b.len] at this ⊢; omega)⟩
    obtain ⟨_, _, s, s', w1, w2, c, c', t⟩ := at_ent a b o r x x'
    cases w1.symm.trans g1; cases w2.symm.trans g1'; have h0 := t.1 (h j l); clear t
    have inv : ∀ {p : SP P two R accts roles} {c l s d y}, EP (symEnv accts roles p.lt) (PW p).pack? (.send c l) s d → l.any roles.contains = true → (PW p).pack? c = some y →
        ∃ r n b, s = .cons r (.list [.n n, .w (rw_ y.rel), pS p.lt P y.pack.1, b]) ∧ d = .cons r (.list [.n n, .w (rw_ y.rel), .cons (pS p.lt P y.pack.1) (.bag (y.pack.2.map Piece.doc)), b]) := fun c m e => by
      cases c with
      | same n => exact nomatch n.symm.trans m
      | none _ _ n => exact nomatch n.symm.trans e
      | some _ _ _ _ n => cases n.symm.trans e; exact ⟨_, _, _, rfl, rfl⟩
    obtain ⟨_, _, _, rfl, rfl⟩ := inv c g2 e; obtain ⟨_, _, _, rfl, rfl⟩ := inv c' g2' e'
    rw [f1] at x h0; rw [f1'] at x' h0
    simp only [Doc.list, Doc.wire, pr_cons, pr_w] at h0
    have at' := at' j _ _ _ _ ⟨_, _, _, x⟩ ⟨_, _, _, x'⟩ id1 id1' h0.2.2.1
    have h1 := h0.2.2.2.1; rw [a.lt, b.lt] at h1
    obtain ⟨_, u1, u2⟩ := (wS v.ord o).1 h1; cases perm_singleton.1 u2; have er := (lr_cons.1 u1).1
    unfold pc; beta_reduce; rw [e, e']; simp only [Option.map_some, Option.getD_some, f1, f1']
    exact lr_cons.2 ⟨.cons (.w at') (.cons (.n _) (.cons (by rw [piece, piece, er.num.2.2]; exact .n _)
      (.cons (dp_bag (lr_cons.2 ⟨.w er.hd.m, lr_nil⟩)) (.cons (dp_bag (f := .w) (g := .w) lr_nil) .nil)))), lr_nil⟩
  obtain ⟨m2, n1, n2⟩ := lr_permL A1.symm (L.flatMap fun _ _ => id)
  exact wire_pr v.ord o (.set (dp_dl n1) ((n2.trans ((M2.flatMap_right _).trans B1.symm)).map _))
omit o
theorem oeq_down (w : Sn roles u.x v.x) {i} (e : OEq p.lt q.lt (p.seen i) (q.seen i)) : OEq u.lt v.lt (u.seen i) (v.seen i) := by
  rw [a.lt, b.lt] at e; exact let ⟨_, z, o⟩ := oeq_iff.1 e; oeq_of z o (down a b o w ((oeq_pr e).mono fun _ _ _ _ => .base))
omit b in
theorem sane_ext (hv : P.vt = .empty) (n : noDisk u.x = true) : Sane accts roles (ext u p.w.K) := by
  have s := sane (hv ▸ rfl) u.ok n; have r := s.read
  have ex : ∀ {Q : Doc Term → Prop}, (∀ x, ¬ Q (.w x)) → ((∃ d ∈ u.w.view, Q d) ↔ ∃ d ∈ u.w.view ++ p.w.K.map .w, Q d) := fun h =>
    ⟨fun ⟨d, x, y⟩ => ⟨d, mem_append_left _ x, y⟩, fun ⟨d, x, y⟩ => (mem_append.1 x).elim (⟨d, ·, y⟩) fun x => by obtain ⟨_, _, rfl⟩ := mem_map.1 x; exact absurd y (h _)⟩
  have kq : KQ u.w.K (u.w.K ++ p.w.K) := ⟨subset_append_left .., fun x m => (mem_append.1 m).elim .inl (a.kq.1.2 x)⟩
  refine ⟨⟨fun x => ?_, fun f => (r.KF f).trans (ex fun _ ⟨_, h, _⟩ => nomatch h), fun f => (r.KS f).trans (ex nofun), all_app r.au (forall_mem_map.2 fun _ _ _ h => by cases h with | sig h => cases h),
    fun x m => mem_append_left _ (r.bad x m), r.heard, ⟨fun _ _ => trivial, r.tidy.plans, r.tidy.packs, r.tidy.got, r.tidy.inbox⟩⟩,
    fun x m => (kq.2 x m).elim (s.proper x) fun h => h.elim known_proper fun ⟨_, _, e⟩ => e ▸ trivial,
    fun x m => s.seed x ((kq.2 _ m).elim id fun h => h.elim (fun h => (der_of_known h).seed) nofun),
    fun x m h => let ⟨d, y, z⟩ := s.au x m ((kq.kn (by simp [NoC, No, Term.ofList])).trans h); ⟨d, mem_append_left _ y, z⟩, s.good⟩
  refine mem_append.trans ⟨fun h => h.elim (fun h => let ⟨d, y, z⟩ := (r.K x).1 h; ⟨d, mem_append_left _ y, z⟩) fun h => ⟨_, mem_append_right _ (mem_map_of_mem h), .head _⟩,
    fun ⟨d, y, z⟩ => (mem_append.1 y).imp (fun y => (r.K x).2 ⟨d, y, z⟩) fun y => ?_⟩
  obtain ⟨_, y', rfl⟩ := mem_map.1 y; cases mem_singleton.1 z; exact y'
-- A lemma on the admissibility of moves, unrelated to the tactic of the same name.
theorem admit (hv : P.vt = .empty) (rs : Sn roles u.x v.x) (n : noDisk u.x = true) (n' : noDisk v.x = true) {m0 m1}
    (f0 : m0.formed (symEnv accts roles p.lt) p.w = true) (f1 : m1.formed (symEnv accts roles q.lt) q.w = true)
    (e : OEq p.lt q.lt (p.seen 0 [m0.input]) (q.seen 0 [m1.input])) (h : (step (symEnv accts roles p.lt) p.w m0).isSome = true) :
    (step (symEnv accts roles q.lt) q.w m1).isSome = true := by
  obtain ⟨n0, x0, t0, y0, z0⟩ := a.adm m0 f0; obtain ⟨n1, x1, t1, y1, z1⟩ := b.adm m1 f1
  obtain ⟨_, z, o⟩ := oeq_iff.1 e
  have .cons i w0 := (oeq_pr e).mono (R' := C2 _) fun _ _ _ _ => .base
  generalize Z _ _ = S at z o i w0
  have o' : OrdPair u.lt v.lt (C2 S) := a.lt ▸ b.lt ▸ o
  have .cons _ w := down a b o' rs (i := 0) (.cons (by rw [List.append_nil, List.append_nil]; exact i.init) w0)
  have t0' := tw_of (sane (hv ▸ rfl) u.ok n) (sane (hv ▸ rfl) v.ok n') z o' w
  have wd : ∀ {u v : KP P two R accts roles} {p q S}, Pair u p → Pair v q → PR (C2 S) (.list ((p.w.view.drop 0).map (·.wire p.lt))) (.list ((q.w.view.drop 0).map (·.wire q.lt))) →
      (∀ d ∈ u.w.view, ∃ d' ∈ v.w.view, DL (C2 S) d d') → ∀ d ∈ (ext u p.w.K).view, ∃ d' ∈ (ext v q.w.K).view, DL (C2 S) d d' := fun a b w f =>
    all_app (fun d m => let ⟨d', x, y⟩ := f d m; ⟨d', mem_append_left _ x, y⟩) (forall_mem_map.2 fun x m => by
      obtain ⟨d, c, e⟩ := (a.kq.2 x).1 m; obtain ⟨y, c', r⟩ := w.left x (words_list.2 ⟨_, mem_map_of_mem c, mem_wire.2 e⟩)
      obtain ⟨_, s0, e'⟩ := words_list.1 c'; obtain ⟨d', s, rfl⟩ := mem_map.1 s0
      exact ⟨_, mem_append_right _ (mem_map_of_mem ((b.kq.2 y).2 ⟨d', s, mem_wire.1 e'⟩)), .w r⟩)
  have t : Tw accts roles S (ext u p.w.K) (ext v q.w.K) := ⟨sane_ext a hv n, sane_ext b hv n', z, o', wd a b w0 t0'.fw, wd b a w0.c2flip t0'.bw⟩
  have k : PR (C2 S) n0.input n1.input ∧ PR (C2 S) x0 x1 := by
    have i := i.last
    generalize n0.input = d at t0; generalize n1.input = d' at t1; generalize m0.input = s at t0 i; generalize m1.input = s' at t1 i
    have no : ∀ {lt Q d s y z r}, TI lt P d s → ¬ PR (α := Term) (β := Term) Q s (.tup 4 [.cons y z, r]) := fun x h => by
      cases x with
      | same n => cases h with | cons c => cases c; exact (n _).2 rfl
      | forge => cases h with | cons c => cases c
      | offer => cases h with | cons _ c => cases c with | cons c => cases c
    cases t0 <;> cases t1
    · next x y => exact ⟨(ti_iff x y).2 i, .nil⟩
    · next x _ _ => exact absurd i (no x)
    · next x => exact absurd i.flip (no x)
    · simp only [Doc.tup, Doc.list, pr_cons, pr_pack, pr_pS] at i ⊢; exact ⟨⟨i.1, i.2.1.1, i.2.2⟩, i.2.1.2⟩
  rw [z0, Bool.and_eq_true] at h; obtain ⟨_, s⟩ := Option.isSome_iff_exists.1 h.1
  rw [z1, t.admit hv k.1 y1 s, t.can k.2 h.2]; rfl
end LedgerRules.Criterion.UnseenMerges.PoolPartsShown.HonestTransfer
