import HostLayer.ChainMeaningLog
/-! The shell's parts: pick, joint parts, lane tip, timed release, the streaming host's feed. -/
namespace LedgerRules.HostCore
open List
variable {S : Sys} {T : S.I → Option (Ch S)} {s t : St S} {U U' : List S.I}
theorem same_view (h : Truth T) (r : Reach T s U) (r' : Reach T t U') (k : s.k = t.k) (e : s.v.tip = t.v.tip) : s.v = t.v := by
  obtain ⟨L, o⟩ := tip_true h r; rw [(cache h r o).1, (cache h r' (e ▸ o)).1, k]
theorem fold_all {α β} {p : α → Prop} {f : List α → β → List α} : ∀ {l : List β} {m}, (∀ m, ∀ b ∈ l, ∀ x ∈ f m b, x ∈ m ∨ p x) → (∀ x ∈ m, p x) → ∀ x ∈ l.foldl f m, p x
  | [], _, _, i => i
  | b :: l, m, h, i => fold_all (l := l) (m := f m b) (fun m c u => h m c (mem_cons_of_mem _ u)) fun x u => (h m b mem_cons_self x u).elim (i x) id
theorem mem_mrg {α} {k : α → Nat} {e n x y} : e ∈ mrg k n x y ↔ e ∈ x ∨ e ∈ y := by fun_induction mrg k n x y <;> grind
theorem mem_srt {α} {k : α → Nat} {e n l} : e ∈ srt k n l ↔ e ∈ l := by
  fun_induction srt k n l; · rename_i a b; rw [mem_mrg, a, b, ← mem_append, take_append_drop]
  rfl
theorem pick_sub (v : View S) (pend a) : ∀ e ∈ (v.pick pend a).2, e ∈ (v.pick pend a).1 := by
  refine fold_all (fun m b u x w => ?_) (fold_all (fun m b _ x w => ?_) nofun) <;> split at w <;> try exact .inl w
  · exact (mem_append.1 w).imp_right fun w => by rw [mem_singleton.1 w]; exact mem_srt.1 u
  · exact (mem_append.1 w).imp_right fun w => mem_srt.1 (mem_of_find?_eq_some (Option.mem_toList.1 w))
/-- PICK: unspent on the true chain; off every live plan unless the user says again; on every lapsed plan unless the user says sure -/
theorem pick_spec (h : Truth T) (r : Reach T s U) {L now pend a rd l} (o : T s.v.tip = some L) (p : s.pick now pend a rd = some l) :
    l = ((viewOf s.k L).pick pend a).2 ∧ (∀ e ∈ l, Unspent s.k L (S.nid e.x) ∧ a.ok e = true ∧ (a.again = false → ∀ q ∈ pend, s.v.void q = false → S.nid e.x ∉ S.ins q)) ∧
    (a.sure = false → ∀ q ∈ pend, s.v.void q = true → (∃ y ∈ L, ∃ i ∈ S.txids y.2, S.txid q = some i) ∨ (a.coin ≠ 0 ∧ S.coin q = a.coin) ∨ ∃ e ∈ l, S.nid e.x ∈ S.ins q) := by
  have c := (cache h r o).1
  simp only [St.pick, Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true, Bool.or_eq_true] at p; obtain ⟨⟨-, g⟩, rfl⟩ := p
  refine ⟨by rw [← c], fun e m => ?_, fun z q m v => ?_⟩
  · have m := mem_filter.1 (pick_sub _ _ _ e m); have k := m.2; have m := m.1
    have hd : e ∈ s.v.held := by split at m <;> exact (mem_filter.1 m).1
    refine ⟨⟨e.x, rfl, (held_spec s.k L).1 e (c ▸ hd)⟩, k, fun z q u v => ?_⟩
    rw [z] at m; exact (locked (mem_filter.2 ⟨u, by simp [v]⟩) m).2
  · cases x : s.v.mined.any (some ·.1 = S.txid q)
    · have := all_eq_true.1 (g.resolve_left (by simp [z])) q (mem_filter.2 ⟨m, by simp only [View.lapsed, v, x]; rfl⟩)
      exact .inr (by simpa [meets] using this)
    · obtain ⟨⟨i, n⟩, u, w⟩ := any_eq_true.1 x; rw [c, viewOf_eq] at u; obtain ⟨b, u, y⟩ := mem_stamp.1 ⟨n, u⟩; obtain ⟨z, u', rfl⟩ := mem_map.1 u
      exact .inl ⟨z, u', i, y, (of_decide_eq_true w).symm⟩
/-- two copies at one tip, any advice: equal picks on equal files, equal parts, equal lane tips -/
theorem shell_twins (h : Truth T) (r : Reach T s U) (r' : Reach T t U') (k : s.k = t.k) (e : s.v.tip = t.v.tip) (n n') :
    (∀ pend a rd rd', ∀ x ∈ s.pick n pend a rd, ∀ y ∈ t.pick n' pend a rd', x = y) ∧
    (∀ {α} i i' (f : _ → _ → Option α), ∀ x ∈ s.make n i f, ∀ y ∈ t.make n' i' f, x = y) ∧ (s.fresh n = t.fresh n' → s.near n = t.near n') := by
  have v := same_view h r r' k e
  refine ⟨fun _ _ _ _ x a y b => ?_, fun _ _ _ x a y b => ?_, fun f => funext fun _ => by simp only [St.near, f, v]⟩ <;>
    simp only [St.pick, St.make, Option.mem_def, Option.ite_none_right_eq_some, v, k] at a b <;> exact Option.some.inj (a.2.symm.trans b.2)
theorem make_spec (h : Truth T) (r : Reach T s U) {α L now i} {f : _ → _ → Option α} {x} (o : T s.v.tip = some L) (p : s.make now i f = some x) :
    s.fresh now = true ∧ (∀ j ∈ i, Unspent s.k L j) ∧ f s.k (L.map (·.2)) = some x := by
  have c := (cache h r o).1; simp only [St.make, Option.ite_none_right_eq_some, Bool.and_eq_true, all_eq_true] at p
  exact ⟨p.1.1, fun j u => has_spec (c ▸ p.1.2 j u), by have := p.2; rwa [c, viewOf_eq] at this⟩
theorem near_spec (h : Truth T) (r : Reach T s U) {L now i} (o : T s.v.tip = some L) (p : s.near now i = true) : s.fresh now = true ∧ ∃ y ∈ L.take 2, y.1.id = i := by
  simp only [St.near, Bool.and_eq_true, contains_iff_mem] at p; refine ⟨p.1, ?_⟩; have m := p.2; rw [(cache h r o).1] at m
  simp only [viewOf_eq, List.extract_toArray, extract_eq_take_drop, List.size_toArray, length_map, length_reverse] at m
  have m := mem_of_mem_take m; rw [← map_drop, drop_reverse] at m; obtain ⟨y, m', rfl⟩ := mem_map.1 m
  exact ⟨y, (take_prefix_take_left (by omega)).subset (mem_reverse.1 m'), rfl⟩
/-- a lane send (attended) needs a word of this life -/
theorem heard (h : Truth T) (r : Reach T s U) {now i} (g : s.attended now i = true) : i ∈ U ∧ s.fresh now = true :=
  let ⟨f, _, m, _⟩ := attended_inv g; ⟨(inv h r).2 _ m, f⟩
/-- Timed release: what leaves was St.out's form for this plan, the gate is open now, its anchor is on the chain now -/
theorem leave_spec (h : Truth T) (r : Reach T t U) {u n a q an co m now q' L} (d : s.made n a q an co = some (m, u)) (o : T t.v.tip = some L) (l : t.leave now q' m = true) :
    s.out n a q an co = some (m.w, u) ∧ S.rid q' = S.rid q ∧ t.gate now q' an = true ∧ S.rid q ∈ U ∧ (L.reverse[an - 1]?).map (·.1.anc) = some (S.anc m.w) := by
  obtain ⟨x, y, rfl⟩ := made_eq d; simp only [St.leave, Bool.and_eq_true, decide_eq_true_eq] at l; have e := l.1.2.trans y
  refine ⟨x, e, l.1.1, e ▸ (attended h r l.1.1).1, ?_⟩; have := l.2; rw [(cache h r o).1, viewOf_eq] at this; rw [← getElem?_map]; simpa using this
theorem clock_spec (now ok) : clock now ok = now ∨ ok ≠ 0 ∧ ok ≤ now ∧ now ≤ ok + 600 := by unfold clock; split; exact .inr ‹_›; exact .inl rfl
/-! The streaming host. -/
variable (k : S.K) (th : List S.N → S.B → S.B)
def thinCh : Ch S → Ch S | [] => [] | x :: L => (x.1, th ((viewOf k (thinCh L)).held.map (·.x)) x.2) :: thinCh L
structure Thin : Prop where
  scan : ∀ xs b, S.scan k (th xs b) = S.scan k b
  hit : ∀ xs b x, x ∈ xs ∨ x ∈ S.scan k b → S.hit k (th xs b) x = S.hit k b x
  less : ∀ xs b x, S.hit k (th xs b) x = true → S.hit k b x = true
/-- no note's word shows below the block where the note is first found -/
def Late : Ch S → Prop | [] => True | y :: L => Late L ∧ ∀ x ∈ S.scan k y.2, (∃ e ∈ (viewOf k L).box, S.nid e.x = S.nid x) ∨ ∀ z ∈ L, S.hit k z.2 x = false
variable {k th}
theorem thin_hd : ∀ L : Ch S, (thinCh k th L).map (·.1) = L.map (·.1) | [] => rfl | x :: L => congrArg (x.1 :: ·) (thin_hd L)
theorem thin_truth (h : Truth T) : Truth fun i => (T i).map (thinCh k th) := by
  refine ⟨by simp [h.gen, thinCh], fun {i x L} e => ?_, fun {i} e => ?_⟩ <;> obtain ⟨M, a, b⟩ := Option.map_eq_some_iff.1 e <;> cases M <;> cases b
  · exact ⟨(h.up a).1, by simp [(h.up a).2]⟩
  · exact h.root a
/-- FEED: a true block through thin keeps the host inside Reach, for the thinned chains -/
theorem feed_reach (h : Truth T) (r : Reach (fun i => (T i).map (thinCh s.k th)) s U) {f hd b g L} (o : T hd.id = some ((hd, b) :: L)) (e : s.feed th f hd b g = some t) :
    Reach (fun i => (T i).map (thinCh s.k th)) t U := by
  refine .adopt r (fun x m M c a y => ?_) e; cases mem_singleton.1 m; cases y
  obtain ⟨⟨N, on, v, -⟩, -⟩ := inv (thin_truth h) r; have p := (adopt_eq e).2.1
  simp only [foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, View.take, Option.ite_none_right_eq_some] at p; obtain ⟨_, ⟨p, -⟩, -⟩ := p
  rw [v, cut_view] at p ⊢; rw [tip_eq] at p; have z := on.drop (thin_truth h) (N.length - f); unfold On at z; rw [← p] at z; rw [← Option.some.inj (a.symm.trans z)]
  have u := (h.up o).2; dsimp only at a u ⊢; rw [u] at a; cases a; rw [o]; rfl
theorem learn_congr {ch ch'} (l : ch.length = ch'.length) : ∀ (xs : List S.N) (box), (∀ x ∈ xs, (∃ e ∈ box, S.nid e.x = S.nid x) ∨ first k x ch = first k x ch') → xs.foldl (learn k ch) box = xs.foldl (learn k ch') box
  | [], _, _ => rfl
  | x :: xs, box, h => by
    have e : learn k ch box x = learn k ch' box x := by
      unfold learn; split; rfl; rename_i n; rw [l, (h x mem_cons_self).resolve_left (by simpa using n)]
    rw [foldl_cons, foldl_cons, e]; refine learn_congr l xs _ fun y m => (h y (mem_cons_of_mem _ m)).imp_left fun ⟨z, u, v⟩ => ⟨z, ?_, v⟩
    unfold learn; split; exact u; exact mem_append_left _ u
theorem thin_miss (w : Thin k th) {x} : ∀ {L : Ch S}, (∀ z ∈ L, S.hit k z.2 x = false) → ∀ z ∈ thinCh k th L, S.hit k z.2 x = false
  | y :: _, h, z, m => (mem_cons.1 m).elim (fun e => Bool.eq_false_iff.2 fun a => by rw [e] at a; simpa [h y mem_cons_self] using w.less _ _ _ a) (thin_miss w (fun z u => h z (mem_cons_of_mem _ u)) z)
theorem thin_box (w : Thin k th) : ∀ {L : Ch S}, Late k L → (viewOf k (thinCh k th L)).box = (viewOf k L).box
  | [], _ => rfl
  | y :: L, a => by
    have i := thin_box w a.1; have l : (thinCh k th L).length = L.length := by simpa using congrArg length (thin_hd (k := k) (th := th) L)
    have c (M : Ch S) : (viewOf k M).chain = M.map (·.2) := by rw [viewOf_eq]
    simp only [thinCh, viewOf, View.push, grow, w.scan, View.held, i, c, length_map, l]
    rw [map_congr_left (l := (viewOf k L).box) (g := (·.mark k y.2 (L.length + 1))) fun e m => ?_]
    · refine learn_congr (by simp [l]) _ _ fun x m => (a.2 x m).imp (fun ⟨e, u, v⟩ => ⟨_, mem_map_of_mem u, by rw [mark_x.1]; exact v⟩) fun n => ?_
      have z (M : Ch S) (n : ∀ z ∈ M, S.hit k z.2 x = false) : first k x (M.map (·.2)) = 0 := first_zero.2 fun b u => by obtain ⟨z, u', rfl⟩ := mem_map.1 u; exact n z u'
      simp only [first, z _ n, z _ (thin_miss w n), w.hit _ _ _ (.inr m), length_map, l]
    · unfold Ent.mark; by_cases d : e.dead = 0
      · rw [w.hit _ _ _ (.inl (mem_map_of_mem (mem_filter.2 ⟨m, by simpa using d⟩)))]
      · simp [d]
/-- the streaming host holds the full host's notes, flags, ids, anchors and times -/
theorem stream_cache (h : Truth T) (w : Thin s.k th) (r : Reach (fun i => (T i).map (thinCh s.k th)) s U) {L} (o : T s.v.tip = some L) (a : Late s.k L) :
    let v := viewOf s.k L; s.v.box = v.box ∧ s.v.ids = v.ids ∧ s.v.ancs = v.ancs ∧ s.v.times = v.times ∧ s.v.chain = (thinCh s.k th L).map (·.2) := by
  have c := (cache (thin_truth h) r (L := thinCh s.k th L) (by simp [o])).1; have e := thin_hd (k := s.k) (th := th) L
  have z {α : Type} (g : Hd S → α) : (thinCh s.k th L).reverse.map (g ·.1) = L.reverse.map (g ·.1) := by simpa [← map_reverse, Function.comp_def] using congrArg (fun l => (l.map g).reverse) e
  refine ⟨by rw [c]; exact thin_box w a, ?_, ?_, ?_, ?_⟩ <;> rw [c] <;> simp only [viewOf_eq, z (·.id), z (·.anc), z (·.time)]
end LedgerRules.HostCore
#print axioms LedgerRules.HostCore.pick_spec
#print axioms LedgerRules.HostCore.shell_twins
#print axioms LedgerRules.HostCore.leave_spec
#print axioms LedgerRules.HostCore.feed_reach
#print axioms LedgerRules.HostCore.stream_cache
