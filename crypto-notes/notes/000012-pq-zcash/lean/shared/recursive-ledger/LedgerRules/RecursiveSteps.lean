import LedgerRules.StampDerivationSound
/-! The recursive back end: the steps exist. Lift, sublist, merge with cut and overlap of lists in one order, within |A| + |B| openings. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.RecursiveRows
open LedgerRules.ChainCircuits LedgerRules.Safe List
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par)
/-- a list from its last element -/
def lr : List W → W
  | [] => zero o
  | x :: r => ls o (lr r) x
theorem chain_lr : ∀ l r : List W, (chain o (lr o r) (l.map (·, true))).1 = lr o (l.reverse ++ r)
  | [], _ => rfl
  | x :: l, r => by simpa [chain, lr] using chain_lr l (x :: r)
theorem list_lr (l : List W) : (list o l).1 = lr o l.reverse := by simpa [list, lr] using chain_lr o l []
theorem head_or {m : W} {A M} (h : A <+ m :: M) (n : m ∉ M) : (A <+ M ∧ m ∉ A) ∨ ∃ A', A = m :: A' ∧ A' <+ M := by
  cases h with
  | cons _ h => exact .inl ⟨h, fun x => n (h.subset x)⟩
  | cons_cons _ h => exact .inr ⟨_, rfl, h⟩
theorem pops : ∀ M A B O : List W, M.Nodup → A <+ M → B <+ M → O <+ M → (∀ x ∈ O, x ∈ A ∨ x ∈ B) →
    ∃ l, l.length ≤ A.length + B.length ∧ walk o false false false l (lr o A) (lr o B) (lr o O)
  | [], _, _, _, _, _, _, h, _ => ⟨[], Nat.zero_le _, by cases h; simp [walk, lr]⟩
  | m :: M, A, B, O, n, a, b, c, k => by
    have ⟨n, N⟩ := nodup_cons.1 n
    have sk : ∀ {A' B' O'}, O' <+ M → O' ⊆ O → (A = A' ∨ A = m :: A') → (B = B' ∨ B = m :: B') → ∀ x ∈ O', x ∈ A' ∨ x ∈ B' := fun s t p q x y => by
      have : x ≠ m := fun e => n (e ▸ s.subset y)
      obtain rfl | rfl := p <;> obtain rfl | rfl := q <;> simpa [this] using k x (t y)
    obtain ⟨c1, -⟩ | ⟨O, rfl, c1⟩ := head_or c n <;> obtain ⟨a1, a'⟩ | ⟨A, rfl, a1⟩ := head_or a n <;> obtain ⟨b1, b'⟩ | ⟨B, rfl, b1⟩ := head_or b n
    case inr.inl.inl => exact ((k m (.head _)).elim a' b').elim
    all_goals obtain ⟨l, e, w⟩ := pops M A B O N a1 b1 c1 (sk c1 (by simp) (by simp) (by simp))
    · exact ⟨l, e, w⟩
    · exact ⟨⟨false, true, false, lr o B, m, m⟩ :: l, by simp; omega, by simpa [walk, lr] using w⟩
    · exact ⟨⟨true, false, false, lr o A, m, m⟩ :: l, by simp; omega, by simpa [walk, lr] using w⟩
    · exact ⟨⟨true, false, false, lr o A, m, m⟩ :: ⟨false, true, false, lr o B, m, m⟩ :: l, by simp; omega, by simpa [walk, lr] using w⟩
    · exact ⟨⟨false, true, true, lr o B, m, lr o O⟩ :: l, by simp; omega, by simpa [walk, lr] using w⟩
    · exact ⟨⟨true, false, true, lr o A, m, lr o O⟩ :: l, by simp; omega, by simpa [walk, lr] using w⟩
    · exact ⟨⟨true, false, true, lr o A, m, lr o O⟩ :: ⟨false, true, false, lr o B, m, m⟩ :: l, by simp; omega, by simpa [walk, lr] using w⟩
theorem idle {e0 e1 l a b c} (z : W) : ∀ n, walk o false e0 e1 (replicate n ⟨false, false, false, z, z, z⟩ ++ l) a b c = walk o false e0 e1 l a b c
  | 0 => rfl
  | n + 1 => by simpa [replicate_succ, walk] using idle z n
/-- the walk of exactly n steps -/
theorem merge {M A B O : List W} {n} (N : M.Nodup) (a : A <+ M) (b : B <+ M) (c : O <+ M) (k : ∀ x ∈ O, x ∈ A ∨ x ∈ B) (l : A.length + B.length ≤ n) :
    ∃ p, p.length = n ∧ walk o false false false p (list o A).1 (list o B).1 (list o O).1 := by
  obtain ⟨p, e, w⟩ := pops o _ _ _ _ ((reverse_perm M).nodup_iff.2 N) a.reverse b.reverse c.reverse (by simpa using k)
  exact ⟨replicate (n - p.length) ⟨false, false, false, zero o, zero o, zero o⟩ ++ p, by simp at e ⊢; omega, by simpa only [idle, list_lr] using w⟩
/-- the anchor x opens to an; a is x, 0, or under x -/
def Near (x : W) (an : U × W × W × W) (a : W) : Prop := a = x ∨ a = zero o ∨ ∃ p, unlift o P x [⟨a, an.1, an.2.1, an.2.2.1, an.2.2.2, p⟩] = some a
variable {o P}
theorem kid {x an a} (t : W) (h : Near o P x an a) : ∃ q : Kid W, q.t = t ∧ ∀ (g : Cfg) (w : Wit W), g.un = 0 → w.x = x → (w.e, w.rt, w.hr, w.sp) = an → q.ok o P g w (o.H DomainTagNumber.it [t, a]) := by
  obtain rfl | rfl | ⟨p, h⟩ := h
  · exact ⟨⟨t, a, 0, false, true, replicate (P.lgE + 2) (false, t), []⟩, rfl, fun _ _ g e _ => by simp [Kid.ok, unOk, g, e]⟩
  · exact ⟨⟨t, zero o, 0, true, true, replicate (P.lgE + 2) (false, t), []⟩, rfl, fun _ _ g _ _ => by simp [Kid.ok, unOk, g]⟩
  · refine ⟨⟨t, a, 1, false, true, p, []⟩, rfl, fun _ w g e f => ?_⟩
    subst e f
    have : p.length = P.lgE + 2 := by simp only [unlift, Option.ite_none_right_eq_some, Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1
    simp [Kid.ok, unOk, g, this, Wit.lw, h]
/-- mg joins two stamps (j), or lifts and re-masks the first -/
theorem mg_ex {x an a b} (s t : W) (j : Bool) (h : Near o P x an a) (k : Near o P x an b) :
    ∃ w : Wit W, w.ok o P mg [o.H DomainTagNumber.it [s, a], o.H DomainTagNumber.it [t, b]] ∧ w.x = x ∧ w.t o mg = if j then sn o s t else s := by
  obtain ⟨p, rfl, h⟩ := kid s h; obtain ⟨q, rfl, k⟩ := kid t k
  refine ⟨⟨x, an.2.1, an.2.2.1, an.2.2.2, x, x, an.1, [p, q], [j], false, false, false, [], [], []⟩, ?_, rfl, rfl⟩
  simp only [Wit.ok, zip_cons_cons, zip_nil_right, all_cons, Bool.and_eq_true]
  exact ⟨⟨⟨rfl, rfl⟩, h _ _ rfl rfl rfl, k _ _ rfl rfl rfl, rfl⟩, rfl⟩
/-- mv on a child u with slots for A and (if on) B, A chained to B (c), and a walk -/
theorem mv_ex {x an a n u out e0 e1 p} {s t : Slot W} (h : Near o P x an a) (hs : s.ok o false 5 u) (ht : t.ok o false 5 u) (l : p.length = n + 1) (c : Bool)
    (k : walk o false e0 e1 p s.v (let b := if t.on then t.v else zero o; if c then ls o b s.v else b) out) : ∃ w : Wit W, w.ok o P (mv (n + 1)) [o.H DomainTagNumber.it [u, a]] ∧ w.x = x ∧ w.t o (mv (n + 1)) = out := by
  obtain ⟨q, rfl, h⟩ := kid u h
  refine ⟨⟨x, an.2.1, an.2.2.1, an.2.2.2, q.t, out, an.1, [q], [], false, e0, e1, s :: t :: { s with on := c } :: replicate 15 { s with on := false }, [], p⟩, ?_, rfl, by simp [Wit.t, mv]⟩
  have : ∀ b, Slot.ok o false 5 q.t { s with on := b } := fun _ => hs
  simp [Wit.ok, mv, Wit.top, Wit.ts, Kid.val, tree, hs, ht, this, Wit.walks, l, Wit.sv, Wit.B, chain, k]
  exact h _ _ rfl rfl rfl
def at0 (on : Bool) (u : W) : Slot W := ⟨on, u, replicate 5 (false, false, u), true :: replicate 5 false⟩
def at1 (b : Bool) (v s : W) : Slot W := ⟨true, v, (false, b, s) :: replicate 4 (false, false, s), false :: true :: replicate 4 false⟩
variable {x a b : W} {an : U × W × W × W} {M A B O : List W} {n : Nat}
/-- lift and re-mask of any stamp: one step -/
theorem lift_ex (u : W) (h : Near o P x an a) : ∃ w : Wit W, w.ok o P (mv (n + 1)) [o.H DomainTagNumber.it [u, a]] ∧ w.x = x ∧ w.t o (mv (n + 1)) = u :=
  mv_ex (s := at0 true u) (t := at0 false u) (e0 := true) (e1 := false) (p := replicate (n + 1) ⟨false, false, false, u, u, u⟩ ++ []) h
    (by simp [Slot.ok, at0, ups, replicate]) (by simp [Slot.ok, at0, ups, replicate]) (by simp) false (by rw [idle]; simp [walk, at0])
/-- any sublist, lifted: one step, no other stamp -/
theorem cut_ex (h : Near o P x an a) (N : A.Nodup) (c : O <+ A) (l : A.length ≤ n + 1) :
    ∃ w : Wit W, w.ok o P (mv (n + 1)) [o.H DomainTagNumber.it [(list o A).1, a]] ∧ w.x = x ∧ w.t o (mv (n + 1)) = (list o O).1 :=
  let ⟨_, e, w⟩ := merge o (B := []) N (.refl _) (nil_sublist _) c (fun _ m => .inl (c.subset m)) l
  mv_ex (s := at0 true _) (t := at0 false _) h (by simp [Slot.ok, at0, ups, replicate]) (by simp [Slot.ok, at0, ups, replicate]; rfl) e false w
/-- merge with cuts and overlap, both lifted: two steps -/
theorem merge_ex (h : Near o P x an a) (k : Near o P x an b) (N : M.Nodup) (p : A <+ M) (q : B <+ M) (c : O <+ M) (s : ∀ x ∈ O, x ∈ A ∨ x ∈ B)
    (l : A.length + B.length ≤ n + 1) : ∃ v w : Wit W, v.ok o P mg [o.H DomainTagNumber.it [(list o A).1, a], o.H DomainTagNumber.it [(list o B).1, b]] ∧
      w.ok o P (mv (n + 1)) [(Step.n mg [] v).root o] ∧ (Step.n (mv (n + 1)) [] w).root o = o.H DomainTagNumber.it [(list o O).1, x] := by
  obtain ⟨v, v1, rfl, v3⟩ := mg_ex (list o A).1 (list o B).1 true h k
  obtain ⟨_, e, w⟩ := merge o N p q c s l
  obtain ⟨w, w1, w2, w3⟩ := mv_ex (P := P) (an := an) (u := v.t o mg) (s := at1 false (list o A).1 (list o B).1) (t := at1 true (list o B).1 (list o A).1) (.inl rfl : Near o P v.x an v.x)
    (by simp [Slot.ok, at1, ups, replicate, v3, pair, sn, tg]) (by simp [Slot.ok, at1, ups, replicate, v3, pair, sn, tg]) e false w
  exact ⟨v, w, v1, w1, by simp only [Step.root, Step.pre, w2, w3]⟩
variable {Hs : Hist} {Au : Auth}
theorem valid_app : ∀ {u v : List (Step W)}, valid o P Hs Au u → valid o P Hs Au v → valid o P Hs Au (u ++ v)
  | [], _, _, h => h
  | s :: u, v, k, h => by
    simp only [valid, cons_append, Bool.and_eq_true] at k ⊢
    refine ⟨?_, valid_app k.2 h⟩
    cases s <;> try exact k.1
    simp only [Step.ok, Bool.and_eq_true, all_eq_true, contains_iff_mem, map_append, mem_append] at k ⊢; exact ⟨fun r m => .inl (k.1.1 r m), k.1.2⟩
/-- the stamp on (t, a) has a derivation -/
def Der (o : Ops W) (P : Par) (Hs : Hist) (Au : Auth) (a t : W) : Prop := ∃ us, valid o P Hs Au us ∧ o.H DomainTagNumber.it [t, a] ∈ us.map (·.root o)
theorem Der.mg {s t} (j : Bool) (h : Near o P x an a) (k : Near o P x an b) : Der o P Hs Au a s → Der o P Hs Au b t → Der o P Hs Au x (if j then sn o s t else s)
  | ⟨u, p, q⟩, ⟨v, r, y⟩ => let ⟨w, c, d, e⟩ := mg_ex s t j h k
    ⟨.n RecursiveRows.mg _ w :: (u ++ v), Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨by simp only [all_cons, all_nil, map_append, Bool.and_eq_true, contains_iff_mem, mem_append, q, y]; simp, c⟩,
      valid_app p r⟩, d ▸ e ▸ .head _⟩
theorem Der.sn {s t} : Der o P Hs Au a s → Der o P Hs Au a t → Der o P Hs Au a (sn o s t) := Der.mg (an := (0, a, a, a)) true (.inl rfl) (.inl rfl)
theorem Der.nil {t} : Der o P Hs Au a t → Der o P Hs Au a (zero o) := fun ⟨u, p, q⟩ => by
  obtain ⟨w, c, d, e⟩ := mv_ex (o := o) (P := P) (an := (0, a, a, a)) (n := 911) (u := t) (out := zero o) (s := at0 true t) (t := at0 false t) (e0 := false) (e1 := false)
    (p := replicate 912 ⟨false, false, false, t, t, t⟩ ++ []) (.inl rfl : Near o P a _ a) (by simp [Slot.ok, at0, ups, replicate]) (by simp [Slot.ok, at0, ups, replicate])
    (by rw [append_nil, length_replicate]) false (by rw [idle]; simp [walk])
  exact ⟨.n _ _ w :: u, Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨by simp only [all_cons, all_nil, Bool.and_eq_true, contains_iff_mem, q]; simp, c⟩, p⟩, d ▸ e ▸ .head _⟩
theorem Der.ls {s t} (h : Der o P Hs Au a s) (k : Der o P Hs Au a t) : Der o P Hs Au a (ls o s t) := by
  obtain ⟨u, p, q⟩ := h.sn k
  obtain ⟨w, c, d, e⟩ := mv_ex (o := o) (P := P) (an := (0, a, a, a)) (n := 911) (u := RecursiveRows.sn o s t) (out := RecursiveRows.ls o s t) (s := at1 true t s) (t := at1 false s t) (e0 := false) (e1 := true)
    (p := replicate 912 ⟨false, false, false, t, t, t⟩ ++ []) (.inl rfl : Near o P a _ a) (by simp [Slot.ok, at1, ups, replicate, pair, RecursiveRows.sn, tg]) (by simp [Slot.ok, at1, ups, replicate, pair, RecursiveRows.sn, tg])
    (by rw [append_nil, length_replicate]) true (by rw [idle]; simp [walk, at1])
  exact ⟨.n _ _ w :: u, Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨by simp only [all_cons, all_nil, Bool.and_eq_true, contains_iff_mem, q]; simp, c⟩, p⟩, d ▸ e ▸ .head _⟩
theorem der_level : ∀ l, (∀ y ∈ l, Der o P Hs Au a y) → (level o false true l []).2.1 = [] ∧ ∀ y ∈ (level o false true l []).1, Der o P Hs Au a y
  | p :: q :: r, h => by
    simp only [level, forall_mem_cons, tail_nil, headD_nil, ite_true] at *; exact ⟨(der_level r h.2.2).1, h.1.sn h.2.1, (der_level r h.2.2).2⟩
  | [p], h => ⟨rfl, h⟩
  | [], h => ⟨rfl, h⟩
theorem der_tree (z : Der o P Hs Au a (zero o)) : ∀ n l, (∀ y ∈ l, Der o P Hs Au a y) → Der o P Hs Au a (tree o false true n l []).1
  | n + 1, p :: q :: r, h => by simp only [tree, (der_level _ h).1]; exact der_tree z n _ (der_level _ h).2
  | 0, [], _ | _ + 1, [], _ => z
  | 0, p :: _, h | _ + 1, [p], h => h p (.head _)
theorem der_chain : ∀ (l : List W) y, Der o P Hs Au a y → (∀ y ∈ l, Der o P Hs Au a y) → Der o P Hs Au a (chain o y (l.map (·, true))).1
  | [], _, h, _ => h
  | p :: l, _, h, k => der_chain l _ (h.ls (k p (.head _))) fun y m => k y (.tail _ m)
theorem chunks_sub {k} : ∀ n (l : List W), ∀ y ∈ chunks k n l, y ⊆ l
  | n + 1, _ :: _ => forall_mem_cons.2 ⟨take_subset _ _, fun y m => (chunks_sub n _ y m).trans (drop_subset _ _)⟩
  | 0, _ | _ + 1, [] => by simp [chunks]
theorem der_lifts {t} : ∀ ls a, unlift o P a ls = some b → Der o P Hs Au b t → Der o P Hs Au a t
  | [], _, e, h => Option.some.inj e ▸ h
  | l :: r, a, e, h => by
    simp only [unlift, Option.ite_none_right_eq_some] at e
    have n : Near o P a (l.e, l.rt, l.hr, l.sp) l.low := .inr (.inr ⟨l.path, by simp only [unlift, Option.ite_none_right_eq_some, and_true]; exact e.1⟩)
    exact Der.mg false n n (der_lifts r _ e.2 h) (der_lifts r _ e.2 h)
/-- Converse of sound: if no circuit is off, all the pack's elements share anchor a, and every fact has a witness (and there is one fact), any parts of the pack's elements have a derivation by mg and mv. -/
theorem complete (on : ∀ c, P.off c = false) {m ls f0} {p : Pack W} (one : ∀ y ∈ p, y.2.2 = a) (n0 : f0 ∈ p.facts o P) (h : ∀ f ∈ p.facts o P, ∃ w, (R o P Hs Au f w).isSome)
    (s : ls.flatten ⊆ (els o P p).map (·.1)) : Der o P Hs Au a (parts o m ls).1 := by
  have lf : ∀ y ∈ p, ∀ f ∈ y.1.facts o P y.2.2, Der o P Hs Au a (o.H (word o f).1 (word o f).2) := fun ⟨y, _, a⟩ p f q => by
    obtain ⟨w, r⟩ := h f (mem_flatMap.2 ⟨_, p, q⟩); cases one _ p
    simp only [Body.facts, on, mem_flatMap, Bool.false_eq_true, ite_false, mem_append, mem_singleton] at q
    obtain ⟨j, -, rfl | rfl⟩ := q <;> cases w <;> try cases r
    · rename_i ls w
      obtain ⟨_, r⟩ := Option.isSome_iff_exists.1 r; obtain ⟨c, e, r⟩ := Option.bind_eq_some_iff.1 r
      exact der_lifts ls _ e ⟨[.v { y.vpub o P a j with anc := c } w], Bool.and_eq_true_iff.2 ⟨Option.isSome_iff_exists.2 ⟨_, r⟩, rfl⟩, .head _⟩
    · have : Der o P Hs Au (zero o) _ := ⟨[.s _ _], Bool.and_eq_true_iff.2 ⟨r, rfl⟩, .head _⟩
      exact Der.mg (an := (0, a, a, a)) false (.inr (.inl rfl)) (.inr (.inl rfl)) this this
  obtain ⟨_, m0, n0⟩ := mem_flatMap.1 n0
  have z := (lf _ m0 _ n0).nil
  have u : ∀ t ∈ (els o P p).map (·.1), Der o P Hs Au a t := forall_mem_map.2 (forall_mem_map.2 fun y p => der_tree z _ _ (forall_mem_map.2 (forall_mem_map.2 (lf y p))))
  refine der_tree z _ _ (forall_mem_map.2 (forall_mem_map.2 fun l q => ?_))
  have u : ∀ t ∈ l, _ := fun t r => u t (s (mem_flatten.2 ⟨l, q, r⟩))
  unfold canon; split
  · exact u _ (.head _)
  · exact der_tree z _ _ (forall_mem_map.2 (forall_mem_map.2 fun y p => der_chain y _ z fun t q => u t (chunks_sub _ _ y p q)))
section
variable {lt : W → W → Prop} (irr : ∀ x, ¬ lt x x) (tr : ∀ {x y z}, lt x y → lt y z → lt x z) (tot : ∀ x y, lt x y ∨ x = y ∨ lt y x)
include tr tot in
theorem ins (x : W) : ∀ M : List W, M.Pairwise lt → ∃ N : List W, N.Pairwise lt ∧ ∀ y, y ∈ N ↔ y = x ∨ y ∈ M
  | [], _ => ⟨[x], by simp, by simp⟩
  | m :: M, h => by
    have ⟨p, q⟩ := pairwise_cons.1 h
    obtain e | rfl | e := tot x m
    · exact ⟨x :: m :: M, pairwise_cons.2 ⟨forall_mem_cons.2 ⟨e, fun y k => tr e (p y k)⟩, h⟩, by simp⟩
    · exact ⟨x :: M, h, by simp⟩
    · obtain ⟨N, r, s⟩ := ins x M q
      exact ⟨m :: N, pairwise_cons.2 ⟨fun y k => ((s y).1 k).elim (· ▸ e) (p y), r⟩, by simp only [mem_cons, s]; grind⟩
include irr tr in
theorem sub_sorted : ∀ M A : List W, M.Pairwise lt → A.Pairwise lt → A ⊆ M → A <+ M
  | _, [], _, _, _ => nil_sublist _
  | [], _ :: _, _, _, s => by cases s (.head _)
  | m :: M, x :: A, h, k, s => by
    have ⟨p, q⟩ := pairwise_cons.1 h; have ⟨u, v⟩ := pairwise_cons.1 k
    obtain rfl | e := mem_cons.1 (s (.head _))
    · exact .cons_cons _ (sub_sorted M A q v fun y n => (mem_cons.1 (s (.tail _ n))).resolve_left fun e => irr x (e ▸ u y n))
    · exact .cons _ (sub_sorted M _ q k (cons_subset.2 ⟨e, fun y n => (mem_cons.1 (s (.tail _ n))).resolve_left fun f => irr x (tr (f ▸ u y n) (p x e))⟩))
include irr tr tot in
/-- merge_ex for lists sorted by any strict total order -/
theorem merge_sorted (h : Near o P x an a) (k : Near o P x an b) (p : A.Pairwise lt) (q : B.Pairwise lt) (c : O.Pairwise lt) (s : O ⊆ A ++ B) (l : A.length + B.length ≤ n + 1) :
    ∃ v w : Wit W, v.ok o P mg [o.H DomainTagNumber.it [(list o A).1, a], o.H DomainTagNumber.it [(list o B).1, b]] ∧ w.ok o P (mv (n + 1)) [(Step.n mg [] v).root o] ∧
      (Step.n (mv (n + 1)) [] w).root o = o.H DomainTagNumber.it [(list o O).1, x] := by
  have : ∀ l : List W, ∃ M : List W, M.Pairwise lt ∧ l ⊆ M := fun l => by
    induction l with
    | nil => exact ⟨[], .nil, nil_subset _⟩
    | cons y l ih => obtain ⟨M, u, v⟩ := ih; obtain ⟨N, r, t⟩ := ins (lt := lt) tr tot y M u; exact ⟨N, r, cons_subset.2 ⟨(t y).2 (.inl rfl), fun z e => (t z).2 (.inr (v e))⟩⟩
  obtain ⟨M, u, v⟩ := this (A ++ B)
  exact merge_ex (M := M) h k (u.imp fun {y z} (e : lt y z) (f : y = z) => by subst f; exact irr y e) (sub_sorted irr tr M A u p (append_subset.1 v).1) (sub_sorted irr tr M B u q (append_subset.1 v).2)
    (sub_sorted irr tr M O u c (s.trans v)) (fun _ e => mem_append.1 (s e)) l
end
end LedgerRules.RecursiveRows
#print axioms LedgerRules.RecursiveRows.complete
#print axioms LedgerRules.RecursiveRows.merge_sorted
#print axioms LedgerRules.RecursiveRows.cut_ex
#print axioms LedgerRules.RecursiveRows.lift_ex
