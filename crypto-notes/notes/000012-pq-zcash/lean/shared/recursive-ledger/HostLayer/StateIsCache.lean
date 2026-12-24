import HostLayer.HostCore
/-! The host's state is a cache: theorems on every state that any shell, server and disk adversary can reach. -/
namespace LedgerRules.HostCore
open List
variable {S : Sys}
abbrev Ch (S : Sys) := List (Hd S × S.B)      -- newest first
/-- the stateless wallet's view: a function of keys and chain -/
def viewOf (k : S.K) : Ch S → View S | [] => .new k | x :: L => (viewOf k L).push k x.1 x.2
def tipOf (L : Ch S) : S.I := (L.head?.map (·.1.id)).getD S.gen
def boxOf (k : S.K) : List S.B → List (Ent S) | [] => [] | b :: ch => grow k b ch (boxOf k ch)
def stamp (f : S.B → List α) : List S.B → List (α × Nat) | [] => [] | b :: ch => (f b).map (·, ch.length + 1) ++ stamp f ch
theorem viewOf_eq (k : S.K) : ∀ L : Ch S, viewOf k L = ⟨S.tag k, (L.reverse.map (·.1.id)).toArray, (L.reverse.map (·.1.anc)).toArray, L.map (·.2),
    boxOf k (L.map (·.2)), stamp S.txids (L.map (·.2)), stamp S.coins (L.map (·.2)), (L.reverse.map (·.1.time)).toArray⟩
  | [] => rfl
  | x :: L => by simp [viewOf, viewOf_eq k L, View.push, boxOf, stamp]
theorem tip_eq (k : S.K) (L : Ch S) : (viewOf k L).tip = tipOf L := by cases L <;> simp [viewOf_eq, View.tip, tipOf]
theorem first_le {k : S.K} {x} : ∀ ch, first k x ch ≤ ch.length
  | [] => Nat.le_refl _ | b :: ch => by have := first_le (k := k) (x := x) ch; simp only [first, length_cons]; split <;> omega
theorem first_zero {k : S.K} {x} : ∀ {ch}, first k x ch = 0 ↔ ∀ b ∈ ch, S.hit k b x = false
  | [] => by simp [first]
  | b :: ch => by
    simp only [first, mem_cons, forall_eq_or_imp, ← first_zero (ch := ch)]
    split <;> rename_i h <;> simp_all <;> grind
theorem first_drop {k : S.K} {x} (f) : ∀ ch, first k x (ch.drop (ch.length - f)) = if f < first k x ch then 0 else first k x ch
  | [] => by simp [first]
  | b :: ch => by
    have := first_le (k := k) (x := x) (b :: ch); have := first_le (k := k) (x := x) ch
    by_cases h : f ≤ ch.length
    · rw [length_cons, Nat.succ_sub h, drop_succ_cons, first_drop f ch]; simp only [first]; grind
    · rw [length_cons] at *; rw [show ch.length + 1 - f = 0 by omega, drop_zero, ite_eq_right (by omega)]
/-- the flag of an entry is the first hit on this chain -/
def Flag (k : S.K) (ch : List S.B) (e : Ent S) : Prop := e.dead = first k e.x ch ∧ e.born ≤ ch.length
theorem Flag.mark {k b ch} {e : Ent S} (h : Flag k ch e) : Flag k (b :: ch) (e.mark k b (ch.length + 1)) := by
  obtain ⟨a, c⟩ := h; unfold Ent.mark Flag; simp only [first, length_cons]; split <;> simp_all <;> omega
theorem mark_x {k b l} {e : Ent S} : (e.mark k b l).x = e.x ∧ (e.mark k b l).born = e.born := by unfold Ent.mark; split <;> simp
theorem flag_trim {k ch f} {box : List (Ent S)} (h : ∀ e ∈ box, Flag k ch e) : ∀ e ∈ trim f box, Flag k (ch.drop (ch.length - f)) e ∧
    ∃ e' ∈ box, e'.x = e.x ∧ e'.born = e.born ∧ e.born ≤ f := by
  intro e m; simp only [trim, mem_map, mem_filter, decide_eq_true_eq] at m; obtain ⟨e, ⟨m, l⟩, rfl⟩ := m
  obtain ⟨a, c⟩ := h e m; refine ⟨?_, e, m, by split <;> simp [l]⟩
  unfold Flag; rw [first_drop, length_drop]; split <;> simp_all <;> omega
theorem learns {k : S.K} {ch} : ∀ (xs : List S.N) (box), ∃ new, xs.foldl (learn k ch) box = box ++ new ∧
    (∀ e ∈ new, e.x ∈ xs ∧ e.born = ch.length ∧ e.dead = first k e.x ch) ∧ ∀ x ∈ xs, ∃ e ∈ box ++ new, S.nid e.x = S.nid x
  | [], box => ⟨[], by simp⟩
  | x :: xs, box => by
    obtain ⟨new, e, a, c⟩ := learns xs (learn k ch box x); rw [foldl_cons, e]; unfold learn at *
    split at c <;> rename_i h
    · refine ⟨new, by simp [h], fun e m => ⟨mem_cons_of_mem _ (a e m).1, (a e m).2⟩, ?_⟩
      simp only [any_eq_true, decide_eq_true_eq] at h; obtain ⟨y, m, h⟩ := h
      simp only [mem_cons, forall_eq_or_imp]; exact ⟨⟨y, mem_append_left _ m, h⟩, c⟩
    · refine ⟨⟨x, ch.length, first k x ch⟩ :: new, by simp [h], ?_, ?_⟩
      · simp only [mem_cons, forall_eq_or_imp, true_or, true_and]; exact fun e m => ⟨.inr (a e m).1, (a e m).2⟩
      · simp only [mem_cons, forall_eq_or_imp]; exact ⟨⟨⟨x, ch.length, first k x ch⟩, by simp, rfl⟩, by simpa using c⟩
theorem box_spec {k : S.K} : ∀ ch, (∀ e ∈ boxOf k ch, Flag k ch e ∧ ∃ b ∈ ch, e.x ∈ S.scan k b) ∧
    ∀ b ∈ ch, ∀ x ∈ S.scan k b, ∃ e ∈ boxOf k ch, S.nid e.x = S.nid x
  | [] => by simp [boxOf]
  | b :: ch => by
    obtain ⟨i, j⟩ := box_spec (k := k) ch
    obtain ⟨new, e, a, c⟩ := learns (k := k) (ch := b :: ch) (S.scan k b) ((boxOf k ch).map (·.mark k b (ch.length + 1)))
    rw [boxOf, grow, e]; refine ⟨fun e m => ?_, fun b' m x mx => ?_⟩
    · rcases mem_append.1 m with m | m
      · obtain ⟨e, m', rfl⟩ := mem_map.1 m; obtain ⟨f, b', mb, s⟩ := i e m'
        exact ⟨f.mark, b', mem_cons_of_mem _ mb, by rw [mark_x.1]; exact s⟩
      · exact ⟨⟨(a e m).2.2, Nat.le_of_eq (a e m).2.1⟩, b, mem_cons_self, (a e m).1⟩
    · rcases mem_cons.1 m with rfl | m
      · exact c x mx
      · obtain ⟨e, m, h⟩ := j b' m x mx; exact ⟨_, mem_append_left _ (mem_map_of_mem m), by rw [mark_x.1]; exact h⟩
theorem trim_box {k : S.K} (f) : ∀ ch, trim f (boxOf k ch) = boxOf k (ch.drop (ch.length - f))
  | [] => by simp [trim, boxOf]
  | b :: ch => by
    by_cases h : f ≤ ch.length
    · obtain ⟨new, e, a, -⟩ := learns (k := k) (ch := b :: ch) (S.scan k b) ((boxOf k ch).map (·.mark k b (ch.length + 1)))
      rw [length_cons, Nat.succ_sub h, drop_succ_cons, ← trim_box f ch, boxOf, grow, e]
      have : new.filter (·.born ≤ f) = [] := filter_eq_nil_iff.2 fun e m => by have := (a e m).2.1; simp at *; omega
      simp only [trim, filter_append, this, append_nil, filter_map, map_map, Function.comp_def, mark_x]
      refine map_congr_left fun e _ => ?_
      obtain ⟨x, u, d⟩ := e; unfold Ent.mark; split <;> simp_all; omega
    · rw [show (b :: ch).length - f = 0 by simp; omega, drop_zero]
      have g := fun e m => ((box_spec (k := k) (b :: ch)).1 e m).1
      rw [trim, filter_eq_self.2 fun e m => by have := (g e m).2; simp at *; omega]
      refine (map_congr_left fun e m => ?_).trans (map_id _)
      have := first_le (k := k) (x := e.x) (b :: ch); have := (g e m).1; simp at *; omega
theorem stamp_le {g : S.B → List α} : ∀ ch, ∀ y ∈ stamp g ch, y.2 ≤ ch.length
  | b :: ch, y, m => by
    rcases mem_append.1 m with m | m
    · obtain ⟨_, _, rfl⟩ := mem_map.1 m; simp
    · have := stamp_le ch y m; simp; omega
theorem stamp_cut {g : S.B → List α} (f) : ∀ ch, (stamp g ch).filter (·.2 ≤ f) = stamp g (ch.drop (ch.length - f))
  | [] => by simp [stamp]
  | b :: ch => by
    by_cases h : f ≤ ch.length
    · rw [length_cons, Nat.succ_sub h, drop_succ_cons, ← stamp_cut f ch, stamp, filter_append, filter_eq_nil_iff.2, nil_append]
      intro y m; obtain ⟨_, _, rfl⟩ := mem_map.1 m; simp; omega
    · rw [show (b :: ch).length - f = 0 by simp; omega, drop_zero]
      exact filter_eq_self.2 fun y m => by have := stamp_le _ y m; simp at *; omega
/-- rollback of the cache = the view of the shorter chain -/
theorem cut_view (k : S.K) (L : Ch S) (f) : (viewOf k L).cut f = viewOf k (L.drop (L.length - f)) := by
  simp only [viewOf_eq, View.cut, trim_box, stamp_cut, length_map, map_drop, List.extract_toArray, extract_eq_take_drop, drop_zero, Nat.sub_zero,
    ← map_take, take_reverse]

/-- True headers: an id names one chain (hash idealised). -/
structure Truth (T : S.I → Option (Ch S)) : Prop where
  gen : T S.gen = some []
  up : ∀ {i x L}, T i = some (x :: L) → x.1.id = i ∧ T x.1.par = some L
  root : ∀ {i}, T i = some [] → i = S.gen
/-- a true header with a sound test: on the true chain below, only the true block passes; the server picks the rest -/
def Sound (T : S.I → Option (Ch S)) (x : Offer S) : Prop := ∀ L b, T x.1.par = some L → x.2 (L.map (·.2)) = some b → T x.1.id = some ((x.1, b) :: L)
/-- All copies of all hosts: a tree, so any state (RAM image too) goes on any number of times. U: the user's acts since the boot, each under its last name. -/
inductive Reach (T : S.I → Option (Ch S)) : St S → List S.I → Prop
  | empty (k) : Reach T (boot k none) []
  | load {s U} (k) : Reach T s U → (S.tag s.k = S.tag k → s.k = k) → Reach T (boot k (some s.v)) []
  | adopt {s t U f xs g} : Reach T s U → (∀ x ∈ xs, Sound T x) → s.adopt f xs g = some t → Reach T t U
  | act {s U} (r) : Reach T s U → Reach T (s.act r) (r :: U)
  | pass {s t U n r r'} : Reach T s U → s.pass n r r' = some t → Reach T t (r' :: U.erase r)
  | sleep {s U} : Reach T s U → Reach T s.sleep []
  | out {s t U now a q an co w} : Reach T s U → s.out now a q an co = some (w, t) → Reach T t U
variable {T : S.I → Option (Ch S)} {s t : St S} {U U' : List S.I}
def On (T : S.I → Option (Ch S)) (L : Ch S) : Prop := T (tipOf L) = some L
theorem On.drop (h : Truth T) : ∀ n {L}, On T L → On T (L.drop n)
  | 0, _, a => a | _ + 1, [], a => a
  | n + 1, x :: L, a => On.drop h n (L := L) <| by
    cases L with | nil => exact h.gen | cons y L => have := (h.up a).2; exact (congrArg T (h.up this).1).trans this
theorem takes {k} : ∀ {xs : List (Offer S)} {L v}, (∀ x ∈ xs, Sound T x) → On T L → xs.foldlM (View.take k) (viewOf k L) = some v →
    ∃ L', On T L' ∧ v = viewOf k L' ∧ ∀ x ∈ xs.getLast?, L'.head?.map (·.1) = some x.1
  | [], L, v, _, o, e => ⟨L, o, by cases e; rfl, by simp⟩
  | x :: xs, L, v, a, o, e => by
    simp only [foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, View.take, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at e
    obtain ⟨_, ⟨p, b, r, rfl⟩, e⟩ := e
    rw [tip_eq] at p; rw [viewOf_eq] at r
    obtain ⟨L', o', e', l⟩ := takes (L := (x.1, b) :: L) (fun y m => a y (mem_cons_of_mem _ m)) (a x mem_cons_self L b (p ▸ o) r) e
    refine ⟨L', o', e', ?_⟩
    cases xs with
    | nil => cases e; have := congrArg View.tip e'; rw [← viewOf.eq_2 k (x.1, b), tip_eq, tip_eq] at this
             have u := a x mem_cons_self L b (p ▸ o) r; rw [On, ← this] at o'; cases u.symm.trans o'; simp
    | cons y ys => simpa [getLast?_cons_cons] using l
theorem out_eq {now a q an co w} (e : s.out now a q an co = some (w, t)) : s.gate now q an = true ∧ S.prove a s.k s.v.chain q an co = some w ∧
    an ≠ 0 ∧ s.v.ancs[an - 1]? = some (S.anc w) ∧ t = s.act (S.rid q) := by
  simp only [St.out, Option.ite_none_right_eq_some, Option.map_eq_some_iff, Option.filter_eq_some_iff, decide_eq_true_eq, Prod.mk.injEq] at e
  obtain ⟨g, _, ⟨p, u, v⟩, rfl, rfl⟩ := e; exact ⟨g, p, u, v, rfl⟩
theorem attended_inv {now r} (h : s.attended now r = true) : s.fresh now = true ∧ ∃ l, (r, l) ∈ s.armed ∧ s.v.chain.length ≤ l + 40 := by
  simp only [St.attended, Bool.and_eq_true] at h; obtain ⟨l, m, e⟩ := (Option.any_eq_true _ _).1 h.2; have e := of_decide_eq_true e
  obtain ⟨_, _, g, _⟩ := lookup_eq_some_iff.1 m; exact ⟨h.1, l, by simp [g], e⟩
theorem young_spec {k : S.K} {L now} (h : (viewOf k L).young now = true) : ∃ y ∈ L.take 11, now ≤ y.1.time + 900 := by
  simp only [View.young, viewOf_eq, List.extract_toArray, extract_eq_take_drop, List.size_toArray, length_map, length_reverse, any_eq_true, decide_eq_true_eq] at h
  obtain ⟨t, m, u⟩ := h; have m := mem_of_mem_take m; rw [← map_drop, drop_reverse] at m; obtain ⟨y, m', rfl⟩ := mem_map.1 m
  exact ⟨y, (take_prefix_take_left (by omega)).subset (mem_reverse.1 m'), u⟩
theorem inv (h : Truth T) (r : Reach T s U) : (∃ L, On T L ∧ s.v = viewOf s.k L ∧ (s.time = 0 ∨ L.head?.map (·.1.time) = some s.time)) ∧ ∀ x ∈ s.armed, x.1 ∈ U := by
  induction r with
  | empty k => exact ⟨⟨[], h.gen, rfl, .inl rfl⟩, nofun⟩
  | @load s U k _ tg i =>
    obtain ⟨⟨L, o, e, -⟩, -⟩ := i; refine ⟨?_, nofun⟩; obtain ⟨a, b, c, -⟩ := boot_eq k (some s.v); rw [a, b, c, Option.filter_some]
    split <;> rename_i g
    · rw [e, viewOf_eq, decide_eq_true_eq] at g; exact ⟨L, o, tg g ▸ e, .inl rfl⟩
    · exact ⟨[], h.gen, rfl, .inl rfl⟩
  | @adopt s t U f xs _ _ a e i =>
    obtain ⟨⟨L, o, g, -⟩, u⟩ := i; obtain ⟨k, e, c, m⟩ := adopt_eq e; rw [g, cut_view] at e
    obtain ⟨L', o', e', l⟩ := takes a (o.drop h _) e
    refine ⟨⟨L', o', k ▸ e', ?_⟩, m ▸ u⟩; rw [c]
    cases x : xs.getLast? with | none => exact .inl rfl | some y => have := l y x; cases L' <;> simp_all
  | act r _ i => exact ⟨i.1, fun x m => (mem_cons.1 m).elim (· ▸ mem_cons_self) fun m => mem_cons_of_mem _ (i.2 x m)⟩
  | sleep _ i => exact ⟨i.1, nofun⟩
  | pass _ e i =>
    obtain ⟨a, b, c, -, -, m⟩ := pass_eq e; rw [a, b, c, m]; refine ⟨i.1, fun x u => (mem_cons.1 u).elim (· ▸ mem_cons_self) fun u => mem_cons_of_mem _ ?_⟩
    have u := mem_filter.1 u; exact (mem_erase_of_ne (of_decide_eq_true u.2)).2 (i.2 x u.1)
  | out _ e i =>
    obtain ⟨g, -, -, -, rfl⟩ := out_eq e; simp only [St.gate, Bool.and_eq_true] at g; obtain ⟨-, l, m, -⟩ := attended_inv g.1.1
    exact ⟨i.1, fun x n => (mem_cons.1 n).elim (fun e => by rw [e]; exact i.2 (_, l) m) (i.2 x)⟩
/-- The disk is a cache: at a tip that names L the whole view is the stateless one -/
theorem cache (h : Truth T) (r : Reach T s U) {L} (o : T s.v.tip = some L) : s.v = viewOf s.k L ∧ (s.time = 0 ∨ L.head?.map (·.1.time) = some s.time) := by
  obtain ⟨⟨L', o', e, c⟩, -⟩ := inv h r; rw [e, tip_eq, o'] at o; cases o; exact ⟨e, c⟩
theorem tip_true (h : Truth T) (r : Reach T s U) : ∃ L, T s.v.tip = some L := by
  obtain ⟨⟨L', o', e, c⟩, -⟩ := inv h r; exact ⟨L', by rw [e, tip_eq, o']⟩
/-- held = scanned and never hit, one entry a name -/
theorem held_spec (k : S.K) (L : Ch S) : (∀ e ∈ (viewOf k L).held, (∃ y ∈ L, e.x ∈ S.scan k y.2) ∧ ∀ y ∈ L, S.hit k y.2 e.x = false) ∧
    ∀ y ∈ L, ∀ x ∈ S.scan k y.2, ∃ e ∈ (viewOf k L).box, S.nid e.x = S.nid x ∧ ((∀ y ∈ L, S.hit k y.2 e.x = false) → e ∈ (viewOf k L).held) := by
  obtain ⟨i, j⟩ := box_spec (k := k) (L.map (·.2)); simp only [viewOf_eq, View.held, mem_filter, decide_eq_true_eq]
  refine ⟨fun e ⟨m, z⟩ => ?_, fun y m x u => ?_⟩
  · obtain ⟨f, b, mb, u⟩ := i e m; obtain ⟨y, my, rfl⟩ := mem_map.1 mb
    exact ⟨⟨y, my, u⟩, fun y m => first_zero.1 (f.1 ▸ z) _ (mem_map_of_mem m)⟩
  · obtain ⟨e, me, g⟩ := j _ (mem_map_of_mem m) x u
    exact ⟨e, me, g, fun a => ⟨me, (i e me).1.1.trans (first_zero.2 fun b mb => by obtain ⟨y, my, rfl⟩ := mem_map.1 mb; exact a y my)⟩⟩
/-- the restored wallet: empty disk, the chain read from genesis -/
def offers (L : Ch S) : List (Offer S) := L.reverse.map fun x => (x.1, fun _ => some x.2)
theorem takes_true {k} (h : Truth T) : ∀ (N : Ch S) {L}, On T (N ++ L) → (offers N).foldlM (View.take k) (viewOf k L) = some (viewOf k (N ++ L))
  | [], _, _ => rfl
  | x :: N, L, o => by
    have o' : On T (N ++ L) := o.drop h 1
    have p : x.1.par = tipOf (N ++ L) := by
      have a := (h.up o).2; cases e : N ++ L with
      | nil => exact h.root (by simpa [e] using a) | cons y M => exact (h.up (by simpa [e] using a)).1.symm
    simp [offers, foldlM_append] at *; have := takes_true (k := k) h N o'; simp [offers] at this; rw [this]; simp [View.take, tip_eq, p, viewOf]
/-- Never wedged: from any disk, the true blocks above a common ancestor bring the host to the true tip -/
theorem heals (h : Truth T) (r : Reach T s U) {A N L got} (a : T s.v.tip = some (A ++ L)) (o : On T (N ++ L)) :
    ∃ t, s.adopt L.length (offers N) got = some t ∧ t.v = viewOf s.k (N ++ L) := by
  have e : (offers N).foldlM (View.take s.k) (s.v.cut L.length) = some (viewOf s.k (N ++ L)) := by
    rw [(cache h r a).1, cut_view]; simpa using takes_true h N o
  cases g : s.adopt L.length (offers N) got with
  | none => simp [St.adopt, e] at g | some t => exact ⟨t, rfl, Option.some.inj ((adopt_eq g).2.1.symm.trans e)⟩
/-- Advice cannot change what is public in a plan or a form. -/
structure Blind (T : S.I → Option (Ch S)) (pub : S.F → β) : Prop where
  build : ∀ {L a a' k r co q q'}, On T L → S.build a k (L.map (·.2)) r co = some q → S.build a' k (L.map (·.2)) r co = some q' → q = q'
  prove : ∀ {L a a' k q an co w w'}, On T L → S.prove a k (L.map (·.2)) q an co = some w → S.prove a' k (L.map (·.2)) q an co = some w' →
    S.anc w = S.anc w' → pub w = pub w'
/-- Any two copies at one tip, whatever they loaded (one may be the restored wallet): equal views; what both show or build on equal requests and coins is equal, and what both release has equal public part. With equal advice and plan files also refusals, but for fresh and attended. -/
theorem twins (h : Truth T) (r : Reach T s U) (r' : Reach T t U') (k : s.k = t.k) (e : s.v.tip = t.v.tip) {pub : S.F → β} (b : Blind T pub) :
    s.v = t.v ∧ (s.time ≠ 0 → t.time ≠ 0 → s.time = t.time) ∧ (∀ n n', ∀ x ∈ s.show n, ∀ y ∈ t.show n', x = y) ∧
    (∀ n n' a a' q co, ∀ x ∈ s.build n a q co, ∀ y ∈ t.build n' a' q co, x = y) ∧
    (∀ n n' a a' q an co, ∀ x ∈ s.out n a q an co, ∀ y ∈ t.out n' a' q an co, pub x.1 = pub y.1) ∧
    (∀ n n' a q co, s.fresh n = t.fresh n' → s.show n = t.show n' ∧ s.build n a q co = t.build n' a q co) ∧
    (∀ n n' a q an co, s.attended n (S.rid q) = t.attended n' (S.rid q) → (s.out n a q an co).map (·.1) = (t.out n' a q an co).map (·.1)) := by
  obtain ⟨⟨L, o, g, c⟩, -⟩ := inv h r; have o' : T t.v.tip = some L := by rw [← e, g, tip_eq]; exact o
  obtain ⟨g', c'⟩ := cache h r' o'; have v : s.v = t.v := by rw [g, g', k]
  have ch : t.v.chain = L.map (·.2) := by rw [g', viewOf_eq]
  refine ⟨v, fun a b => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Option.some.inj ((c.resolve_left a).symm.trans (c'.resolve_left b))
  · simp +contextual [St.show, v]
  · simp only [St.build, Option.mem_def, Option.ite_none_right_eq_some, v, k, ch]; exact fun _ _ _ _ _ _ _ x _ y => b.build o x.2 y.2
  · intro _ _ _ _ _ _ _ x hx y hy; obtain ⟨-, p, -, u, -⟩ := out_eq (w := x.1) (t := x.2) hx; obtain ⟨-, p', -, u', -⟩ := out_eq (w := y.1) (t := y.2) hy
    rw [v, k, ch] at p; rw [ch] at p'; exact b.prove o p p' (Option.some.inj (u.symm.trans (v ▸ u')))
  · simp +contextual [St.show, St.build, v, k]
  · intro n n' _ q an _ x; have g : s.gate n q an = t.gate n' q an := by simp only [St.gate, x, v]
    simp only [St.out, g, v, k]; cases t.gate n' q an <;> simp [Function.comp_def]
/-- No unattended release: a form leaves only after the user's act on its plan in this life (none after a load), on a tip
    adopted in this life and fresh by the clock, within 40 blocks of the act or the last try, due on the true chain -/
theorem attended (h : Truth T) (r : Reach T s U) {now q an} (g : s.gate now q an = true) : S.rid q ∈ U ∧
    (∃ l, (S.rid q, l) ∈ s.armed ∧ s.v.chain.length ≤ l + 40) ∧ ∃ x L, T s.v.tip = some (x :: L) ∧ now ≤ s.got + 900 ∧ (∃ y ∈ (x :: L).take 11, now ≤ y.1.time + 900) ∧
      (viewOf s.k (x :: L)).due q = true ∧ S.lives q (L.length + 1) = true := by
  simp only [St.gate, Bool.and_eq_true] at g; obtain ⟨f, l, m, u⟩ := attended_inv g.1.1
  obtain ⟨L, o⟩ := tip_true h r; obtain ⟨e, c⟩ := cache h r o; have d := e ▸ g.1.2
  refine ⟨(inv h r).2 _ m, ⟨l, m, u⟩, ?_⟩
  cases L with
  | nil => simp_all [St.fresh]
  | cons x L => refine ⟨x, L, o, ?_, young_spec (e ▸ (Bool.and_eq_true_iff.1 f).2), d, ?_⟩ <;> simp_all [St.fresh, View.due, View.void, viewOf_eq]
theorem no_act_no_form (h : Truth T) (r : Reach T s []) (now a q an co) : s.out now a q an co = none := by
  cases e : s.out now a q an co with | none => rfl | some x => exact nomatch (attended h r (out_eq (w := x.1) (t := x.2) e).1).1
theorem void_up {k : S.K} {q} (lv : ∀ l, S.lives q (l + 1) = true → S.lives q l = true) {L} (v : (viewOf k L).void q = true) : ∀ N, (viewOf k (N ++ L)).void q = true
  | [] => v
  | x :: N => by
    have i := void_up lv v N; rw [cons_append, viewOf]; generalize viewOf k (N ++ L) = w at i
    obtain ⟨new, e, -⟩ := learns (k := k) (ch := x.2 :: w.chain) (S.scan k x.2) (w.box.map (·.mark k x.2 (w.chain.length + 1)))
    simp only [View.void, View.push, grow, e, Bool.or_eq_true, any_append, length_cons] at i ⊢
    rcases i with (((i | i) | i) | i) | i
    · obtain ⟨y, m, i⟩ := any_eq_true.1 i
      exact .inl (.inl (.inl (.inl (.inl (any_eq_true.2 ⟨_, mem_map_of_mem m, by simp_all [Ent.mark]⟩)))))
    · simp [i]
    · simp [i]
    · exact .inl (.inr (by simp at i ⊢; omega))
    · have := lv w.chain.length; exact .inr (by grind)
/-- a plan file is dropped only if no chain that keeps the blocks below tip - fin makes it due again; while kept, its inputs are not picked (theorem locked) -/
theorem dropped {k : S.K} {q fin} (lv : ∀ l, S.lives q (l + 1) = true → S.lives q l = true) {L} (d : (viewOf k L).keep fin q = false) (N) :
    (viewOf k (N ++ L.drop fin)).due q = false := by
  have l : (viewOf k L).chain.length = L.length := by simp [viewOf_eq]
  have e : L.drop (L.length - (L.length - fin)) = L.drop fin := by
    by_cases c : fin ≤ L.length
    · congr; omega
    · rw [drop_of_length_le (by omega), drop_of_length_le (by omega)]
  simp only [View.keep, cut_view, l, e, Bool.not_eq_false'] at d; simp [View.due, void_up lv d N]
theorem locked {v : View S} {pend q e} (m : q ∈ pend) (f : e ∈ v.free pend) : e ∈ v.held ∧ S.nid e.x ∉ S.ins q := by
  simp only [View.free, mem_filter, all_eq_true] at f; exact ⟨f.1, by simpa using f.2 q m⟩
end LedgerRules.HostCore
