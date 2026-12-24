import Refine.GlazeSamples.Proof.Setup.Links
/-! # The small calls of steps 8 to 11, and the spans of a reply -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GlazeSamples.Setup
open GlazeLasting hiding check_eq Store Loaded IsStore IsLoaded keyed_spec dealt_spec digit_spec
open GlazeLasting.Setup hiding RequestIs ShapeIs End EndIs RunIs turnBytes linked Own OwnIs First Second FirstIs SecondIs KeptIs Awaited Stages fields_spec handed_spec near_spec sums_spec dealt_by_spec transfers_spec places_spec trees_spec turn_spec linked_spec linked_le shape_grows partner_spec per_pair_spec handed_for_spec base_val wide_val deal_val tie_lanes_val squared_val layout_spec listed_one triangle_spec first_group_spec hashes test lanes_length
open Shape.Own
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_samples Classical
open Common (Bytes)
open Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open Glaze (Runs text)

/-- A loop on 0..n whose turns may end it. -/
theorem leave_loop {σ β : Type} (body : Span × σ → Result (ControlFlow (Span × σ) β)) (I : ℕ → σ → Prop) (post : β → Prop) (b : Usize) (s : σ) (h0 : I 0 s)
    (hs : ∀ (i : Usize) it it' s, i.val < b.val → nextOf it = ok (some i, it') → I i.val s →
      body (it, s) ⦃ r => (∃ s', r = .cont (it', s') ∧ I (i.val + 1) s') ∨ ∃ y, r = .done y ∧ post y ⦄)
    (hd : ∀ it it' s, nextOf it = ok (none, it') → I b.val s → body (it, s) ⦃ r => ∃ y, r = .done y ∧ post y ⦄) : loop body (⟨0#usize, b⟩, s) ⦃ post ⦄ := by
  refine loop.spec_decr_nat (fun x => b.val - x.1.start.val) (fun x => x.1.end = b ∧ x.1.start.val ≤ b.val ∧ I x.1.start.val x.2) _ _ _ ?_ ⟨rfl, by simp, h0⟩
  rintro ⟨it, s⟩ ⟨h1, h2, h3⟩
  dsimp only at h1 h2 h3
  obtain ⟨⟨o, it'⟩, e, e1, e2⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_spec it)
  rw [h1] at e1
  split at e1
  · obtain ⟨rfl, e1⟩ := e1
    refine spec_mono (hs _ it it' s ‹_› e h3) ?_
    rintro _ (⟨s', rfl, h⟩ | ⟨y, rfl, h⟩)
    · dsimp only at e1 e2 ⊢; exact ⟨⟨e2.trans h1, by omega, e1 ▸ h⟩, by omega⟩
    · exact h
  · obtain ⟨rfl, -⟩ := e1
    refine spec_mono (hd it it' s e (by rwa [show b.val = it.start.val by omega])) ?_
    rintro _ ⟨y, rfl, h⟩; exact h
section
variable {α β : Type} {R : α → β → Prop} {x : List α} {n : ℕ} {f : ℕ → β}
theorem all_of (h : Tags.Holds R x n f) : List.Forall₂ R x (listOf n f) :=
  List.forall₂_iff_get.2 ⟨by simp [Keys.listOf, h.1], fun i a _ => by simpa [Keys.listOf] using h.2 i a⟩
theorem holds_of [Inhabited β] {v : List β} (h : List.Forall₂ R x v) : Tags.Holds R x v.length (v[·]!) :=
  ⟨h.length_eq, fun i a => by dsimp only; rw [getElem!_pos v i (h.length_eq ▸ a)]; exact forall_get h a⟩
theorem map_of {g : α → β} (h : Tags.Holds (g · = ·) x n f) : x.map g = listOf n f := by
  rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff]; exact all_of h
theorem listOf_length : (listOf n f).length = n := by simp [Keys.listOf]
theorem mem_listOf {y} (h : y ∈ listOf n f) : ∃ i < n, f i = y := by simpa [Keys.listOf] using h
theorem fit_of {b} {g : ℕ → ℤ} (h : Keys.Fit b n g) : ∀ y ∈ listOf n g, -2 ^ (b - 1) ≤ y ∧ y < 2 ^ (b - 1) := fun y m => by
  obtain ⟨i, hi, rfl⟩ := mem_listOf m; exact h i hi
theorem mapM_stop {g : ℕ → Option β} {k} (hk : k < n) (e : g k = none) : (List.range n).mapM g = none := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [mapM_succ]
    by_cases c : k = n
    · subst c; rw [e]; cases (List.range k).mapM g <;> rfl
    · rw [ih (by omega)]; rfl
/-- A loop that reads one entry for each party, or refuses. -/
theorem read_loop (body : Span × alloc.vec.Vec α → Result (ControlFlow _ (core.result.Result (alloc.vec.Vec α) glaze_lasting.error.Abort))) (g : ℕ → Option β) (b : Usize)
    (s : alloc.vec.Vec α) (h0 : s.val = []) (hs : ∀ (i : Usize) it it' (s : alloc.vec.Vec α), i.val < b.val → nextOf it = ok (some i, it') → s.val.length = i.val →
      body (it, s) ⦃ r => match g i.val with
        | some y => ∃ s' a, r = .cont (it', s') ∧ s'.val = s.val ++ [a] ∧ R a y | none => r = .done (.Err .Form) ⦄)
    (hd : ∀ it it' s, nextOf it = ok (none, it') → body (it, s) = ok (.done (.Ok s))) :
    loop body (⟨0#usize, b⟩, s) ⦃ r => match (List.range b.val).mapM g with
      | some y => ∃ v, r = .Ok v ∧ List.Forall₂ R v.val y ∧ y.length = b.val | none => r = .Err .Form ⦄ := by
  refine leave_loop body (fun k s => ∃ y, (List.range k).mapM g = some y ∧ List.Forall₂ R s.val y ∧ y.length = k) _ _ _ ⟨[], rfl, h0 ▸ .nil, rfl⟩ ?_ ?_
  · rintro i it it' s hi e ⟨y, y1, y2, y3⟩
    refine spec_mono (hs i it it' s hi e (y2.length_eq.trans y3)) fun r q => ?_
    cases c : g i.val <;> simp only [c] at q
    · exact .inr ⟨_, q, by rw [mapM_stop hi c]⟩
    · obtain ⟨s', a, rfl, q1, q2⟩ := q
      exact .inl ⟨_, rfl, y ++ [_], by rw [mapM_succ, y1, c]; rfl, by rw [q1]; exact List.rel_append y2 (.cons q2 .nil), by simp [y3]⟩
  · rintro it it' s e ⟨y, y1, y2, y3⟩
    rw [hd it it' s e]; exact (spec_ok _).2 ⟨_, rfl, by rw [y1]; exact ⟨s, rfl, y2, y3⟩⟩
end
abbrev Strings := alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec U8))
/-- A loop that takes the part of each partner, and pushes its sums and what lasts of it. -/
theorem take_loop {A A' T T' : Type} {R : A → A' → Prop} {Q : T → T' → Prop} (sum : A' × ℕ → Bytes) (out : A' → T')
    (body : Span × Slice (Option A) × alloc.vec.Vec T × Strings → Result (ControlFlow _ (core.result.Result Strings glaze_lasting.error.Abort × Slice (Option A) × alloc.vec.Vec T)))
    (s₀ : Slice (Option A)) {P : List (Option A')} (hP : List.Forall₂ (Option.Rel R) s₀.val P) (t₀ : alloc.vec.Vec T) (z₀ : Strings) (e1 : t₀.val = []) (e2 : z₀.val = [])
    (hn : ∀ (i : Usize) it it' (s : Slice (Option A)) t z (hi : i.val < s.val.length), nextOf it = ok (some i, it') → s.val[i.val] = none →
      body (it, s, t, z) ⦃ r => ∃ y, r = .done y ∧ y.1 = .Err (.Engine .OutOfTurn) ⦄)
    (hs : ∀ (i : Usize) it it' (s : Slice (Option A)) (t : alloc.vec.Vec T) (z : Strings) (hi : i.val < s.val.length) x x', nextOf it = ok (some i, it') → i.val < P.length →
      t.val.length = i.val → z.val.length = i.val → s.val[i.val] = some x → R x x' → body (it, s, t, z) ⦃ r => ∃ s' t' z' a b, r = .cont (it', s', t', z') ∧
        s'.val = s.val.set i.val none ∧ t'.val = t.val ++ [a] ∧ Q a (out x') ∧ z'.val = z.val ++ [b] ∧ text b.val = sum (x', i.val) ⦄)
    (hd : ∀ it it' s t z, nextOf it = ok (none, it') → body (it, s, t, z) = ok (.done (.Ok z, s, t))) :
    loop body (⟨0#usize, s₀.len⟩, s₀, t₀, z₀) ⦃ r => match P.mapM id with
      | some X => ∃ z, r.1 = .Ok z ∧ z.val.map (text ·.val) = X.zipIdx.map sum ∧ List.Forall₂ Q r.2.2.val (X.map out) ∧ X.length = P.length
      | none => r.1 = .Err (.Engine .OutOfTurn) ⦄ := by
  have l0 := hP.length_eq
  refine leave_loop body (fun k q => q.1.val.length = P.length ∧ (∀ j, k ≤ j → q.1.val[j]? = s₀.val[j]?) ∧ ∃ X : List A', P.take k = X.map some ∧
    q.2.2.val.map (text ·.val) = X.zipIdx.map sum ∧ List.Forall₂ Q q.2.1.val (X.map out)) _ _ _ ⟨l0, fun _ _ => rfl, [], rfl, by simp [e2], e1 ▸ .nil⟩ ?_ ?_
  · rintro i it it' ⟨s, t, z⟩ hi e ⟨a1, a2, X, a3, a4, a5⟩
    dsimp only at a1 a2 a4 a5
    have hi' : i.val < P.length := by simpa [l0] using hi
    have lX : X.length = i.val := by have := congrArg List.length a3; simp at this; omega
    obtain ⟨lp, ep⟩ := List.getElem?_eq_some_iff.1 ((a2 i.val le_rfl).trans (List.getElem?_eq_getElem (by omega)))
    obtain ⟨u, u1, u2⟩ := all_get hP (i := i.val) (by omega)
    rw [← ep] at u2
    obtain ⟨x1, rfl⟩ | ⟨x, u, x1, rfl, hx⟩ := rel_cases u2
    · refine spec_mono (hn i it it' s t z lp e x1) ?_
      rintro _ ⟨y, rfl, q⟩
      exact .inr ⟨_, rfl, by rw [mapM_none (List.mem_of_getElem? u1)]; exact q⟩
    · refine spec_mono (hs i it it' s t z lp x u e hi' (by simpa [lX] using a5.length_eq) (by simpa [lX] using congrArg List.length a4) x1 hx) ?_
      rintro _ ⟨s', t', z', a, b, rfl, q1, q2, q3, q4, q5⟩
      refine .inl ⟨_, rfl, by simp [q1, a1], fun j hj => by dsimp only; rw [q1, List.getElem?_set_ne (by omega)]; exact a2 j (by omega), X ++ [u],
        by rw [List.take_add_one, a3, u1]; simp, by simp [q4, a4, q5, lX, List.zipIdx_append], by rw [q2, List.map_append]; exact List.rel_append a5 (.cons q3 .nil)⟩
  · rintro it it' ⟨s, t, z⟩ e ⟨-, -, X, a3, a4, a5⟩
    rw [List.take_of_length_le (by simp [l0])] at a3
    rw [hd it it' s t z e]; exact (spec_ok _).2 ⟨_, rfl, by rw [a3, mapM_some]; exact ⟨z, rfl, a4, a5, by simp⟩⟩
/-- A loop that pushes one string for each partner. -/
theorem string_loop {β : Type} (body : Span × Strings → Result (ControlFlow (Span × Strings) β)) (n : Usize) (K : List Bytes) (hK : K.length = n.val) (fin : Strings → β) (s₀ : Strings)
    (h0 : s₀.val = []) (hs : ∀ (i : Usize) it it' (s : Strings) (hi : i.val < K.length), nextOf it = ok (some i, it') → s.val.length = i.val →
      body (it, s) ⦃ r => ∃ s' a, r = .cont (it', s') ∧ s'.val = s.val ++ [a] ∧ text a.val = K[i.val] ⦄)
    (hd : ∀ it it' s, nextOf it = ok (none, it') → body (it, s) = ok (.done (fin s))) :
    loop body (⟨0#usize, n⟩, s₀) ⦃ r => ∃ s, r = fin s ∧ s.val.map (text ·.val) = K ⦄ := by
  refine index_loop body (fun k s => s.val.map (text ·.val) = K.take k) _ _ _ _ (by simp) (by simp [h0]) ?_ ?_
  · intro i it it' s hi nx h
    refine spec_mono (hs i it it' s (by omega) nx (by have := congrArg List.length h; simp at this; omega)) ?_
    rintro _ ⟨s', a, rfl, e, c⟩
    exact ⟨_, rfl, by rw [e, List.take_succ_eq_append_getElem (by omega), List.map_append, h, ← c]; rfl⟩
  · intro it it' s nx h
    rw [hd it it' s nx]
    exact (spec_ok _).2 ⟨_, rfl, s, rfl, by rwa [List.take_of_length_le (by omega)] at h⟩

theorem spans_spec {s a} (hs : ShapeIs s a) (w : Wide) (round own : Usize) (y : Slice U8) (c : Usize) (hc : c.val ≤ 2 ^ 62) : setup.spans s round own y c ⦃ r =>
    match spans a round.val own.val (bytes y.val) c.val with
    | some (S, last) => if y.val.length = last then ∃ v, r = .Ok v ∧ v.val.map (fun x => (x.1.val, x.2.val)) = S ∧ Spanned a round.val own.val y.val.length S ∧
        c.val ≤ y.val.length else r = .Err .Form
    | none => r = .Err .Form ⦄ := by
  unfold Wide at w
  have ⟨_, _, hN, _, _, h4, h32⟩ := hs
  have succ (k) : ∀ g : List (ℕ × ℕ) × ℕ → ℕ → Option (List (ℕ × ℕ) × ℕ), ∀ z, (List.range (k + 1)).foldlM g z = (List.range k).foldlM g z >>= (g · k) := fun g z => by
    rw [List.range_succ, List.foldlM_append]; simp
  unfold setup.spans setup.spans_loop spans
  generalize hg : (fun (x : List (ℕ × ℕ) × ℕ) k => match x with | (s, i) => (Shape.span round.val (partner own.val k) own.val (bytes y.val) i).map fun x => (s ++ [x], x.2)) = g
  have stop {k n} (hk : k < n) (e : (List.range (k + 1)).foldlM g ([], c.val) = none) : (List.range n).foldlM g ([], c.val) = none := by
    induction n with
    | zero => omega
    | succ n ih => by_cases q : k = n; exacts [q ▸ e, by rw [succ, ih (by omega)]; rfl]
  step as ⟨n, hn⟩
  rw [← hN, ← hn]
  refine leave_loop _ (fun k (q : Usize × alloc.vec.Vec (Usize × Usize)) => ∃ S, (List.range k).foldlM g ([], c.val) = some (S, q.1.val) ∧
    q.2.val.map (fun x => (x.1.val, x.2.val)) = S ∧ S.length = k ∧ c.val ≤ q.1.val ∧ q.1.val ≤ c.val + k * 2 ^ 20 ∧ ∀ i < k, S[i]!.1 ≤ S[i]!.2 ∧ S[i]!.2 ≤ y.val.length ∧
      S[i]!.1 + Shape.linked round.val (partner own.val i) own.val ≤ S[i]!.2 ∧ S[i]!.2 ≤ S[i]!.1 + 2 ^ 20) _ _ _ ⟨[], rfl, rfl, rfl, le_rfl, by simp, nofun⟩ ?_ ?_
  · rintro k it it' ⟨u, v⟩ hk e ⟨S, a1, a2, a3, a4, a5, a6⟩
    dsimp only at a1 a2 a4 a5
    simp only [setup.spans_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (partner_spec own k (by omega)) fun j hj => spec_bind (span_wide hs round j own y u (by omega)) fun o ho => ?_
    rw [hj] at ho
    have next : (List.range (k.val + 1)).foldlM g ([], c.val) = (o.map fun p => (p.1.val, p.2.val)).map fun x => (S ++ [x], x.2) := by rw [succ, a1, ← hg, ho]; rfl
    cases o with
    | none =>
      simp only [core.option.Option.ok_or, bind_tc_ok, branch_err, from_same]
      exact (spec_ok _).2 (.inr ⟨_, rfl, by rw [stop hk next]⟩)
    | some p =>
      obtain ⟨p, q⟩ := p
      have lv : v.val.length = k.val := by rw [← a3, ← a2, List.length_map]
      have fit : u.val ≤ p.val ∧ p.val + Shape.linked round.val (partner own.val k.val) own.val ≤ q.val ∧ q.val ≤ u.val + 2 ^ 20 ∧ q.val ≤ y.val.length := by
        have := linked_le round.val (partner own.val k.val) own.val
        have : number (((bytes y.val).drop u.val).take 2) < 2 ^ 16 := (Rust.number_lt _).trans_le (Nat.pow_le_pow_right (by norm_num) (List.length_take_le ..) |>.trans_eq (by norm_num))
        unfold Shape.span at ho
        simp only [bytes_length, Option.map_some] at ho
        split_ifs at ho <;> simp only [Option.some.injEq, Prod.mk.injEq] at ho <;> omega
      simp only [core.option.Option.ok_or, bind_tc_ok, branch_ok, uncurry_apply_pair]
      step as ⟨v', ev⟩
      refine .inl ⟨_, rfl, S ++ [(p.val, q.val)], next, by simp [ev, a2], by simp [a3], by dsimp only; omega, by dsimp only; omega, fun i hi => ?_⟩
      by_cases d : i = k.val
      · rw [getElem!_pos (S ++ _) i (by simp; omega), List.getElem_append_right (by omega)]; simp only [d, List.getElem_singleton]; omega
      · rw [getElem!_pos (S ++ _) i (by simp; omega), List.getElem_append_left (by omega), ← getElem!_pos S i (by omega)]; exact a6 i (by omega)
  · rintro it it' ⟨u, v⟩ e ⟨S, a1, a2, a3, a4, a5, a6⟩
    dsimp only at a1 a2 a4
    simp only [setup.spans_loop.body, e, bind_tc_ok, uncurry_apply_pair, check_eq, a1]
    by_cases d : y.val.length = u.val
    · rw [if_pos (by simpa [eq_iff_val] using d)]
      simp only [branch_ok, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rw [if_pos d]; exact ⟨v, rfl, a2, ⟨by omega, fun i hi => a6 i (by omega)⟩, by omega⟩⟩
    · rw [if_neg (by simpa [eq_iff_val] using d)]
      simp only [branch_err, from_same, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rw [if_neg d]⟩

variable [X : glaze_lasting_samples.Ext] [Arith.Laws]
theorem one_spec {x u} (h : IsZ x u) : setup.one x ⦃ z => text z.val = packZ [u] ⦄ := by
  unfold setup.one
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok, uncurry_apply_pair,
    core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFullSlice.index]
  have := big32
  exact spec_bind (Arith.Laws.pack _ _ (v := [u]) (.cons h .nil) (by simp; omega)) fun v e => (spec_ok _).2 (by simpa [text] using e)
attribute [local irreducible] Keys.listOf in
theorem joined_of [Tags.Joins] {s x} (h : PartIs s x) : samples.join_q s.table ⦃ j => Joined s.long.val j.val (shrunk x) ⦄ := by
  refine spec_mono (Tags.Joins.join_q (by norm_num) h.1.2.2.2) fun _ e => ?_
  unfold Joined shrunk
  dsimp only
  exact ⟨map_of h.2.1, all_of e, listOf_length, fit_of h.2.2, listOf_length⟩
theorem cut_loop {s a} (hs : ShapeIs s a) (p : alloc.vec.Vec samples.Toward) (v : alloc.vec.Vec samples.On) {P V}
    (hP : List.Forall₂ (fun (t : samples.Toward) => Joined t.long.val t.joined.val) p.val P) (hV : List.Forall₂ OnIs v.val V) (e : V.length = P.length) :
    setup.Run.store_loop ⟨0#usize, p.len⟩ p v s ⦃ r => r.2.2 = s ∧
      List.Forall₂ (fun (t : samples.Toward) (x : Side) => t.long.val.map (·.val) = x.long ∧ AreZ t.joined.val (x.joined.take 8192)) r.1.val P ∧
      List.Forall₂ (fun (o : samples.On) (x : List ℤ × Side) => o.digits.val.map (·.val) = x.1 ∧ o.long.val.map (·.val) = x.2.long ∧ AreZ o.joined.val (x.2.joined.take 8192)) r.2.1.val V ⦄ := by
  have l1 := hP.length_eq; have l2 := hV.length_eq
  unfold setup.Run.store_loop
  refine index_loop _ (fun k (q : alloc.vec.Vec samples.Toward × alloc.vec.Vec samples.On) => q.1.val.length = P.length ∧ q.2.val.length = V.length ∧
    (∀ i (h : i < q.1.val.length) (h' : i < P.length), q.1.val[i].long.val.map (·.val) = P[i].long ∧ P[i].joined.length = 8207 ∧
      AreZ q.1.val[i].joined.val (if i < k then P[i].joined.take 8192 else P[i].joined)) ∧
    ∀ i (h : i < q.2.val.length) (h' : i < V.length), q.2.val[i].digits.val.map (·.val) = V[i].1 ∧ q.2.val[i].long.val.map (·.val) = V[i].2.long ∧ V[i].2.joined.length = 8207 ∧
      AreZ q.2.val[i].joined.val (if i < k then V[i].2.joined.take 8192 else V[i].2.joined)) _ _ _ _ (by simp)
    ⟨l1, l2, fun i h _ => let q := forall_get hP h; ⟨q.1, q.2.2.2.2, q.2.1⟩, fun i h _ => let q := forall_get hV h; ⟨q.2.1, q.1.1, q.1.2.2.2.2, q.1.2.1⟩⟩ ?_ ?_
  · rintro k it it' ⟨p1, v1⟩ hk nx ⟨a1, a2, a3, a4⟩
    dsimp only at a1 a2 a3 a4
    have hk : k.val < P.length := by simpa [l1] using hk
    obtain ⟨b1, b2, b3⟩ := a3 k.val (by omega) hk
    obtain ⟨c1, c2, c3, c4⟩ := a4 k.val (by omega) (by omega)
    rw [if_neg (by omega)] at b3 c4
    have cut {x : alloc.vec.Vec glaze_lasting.zq.Zq} {u} (h : AreZ x.val u) (l : u.length = 8207) {β} {f : _ → Result β} {Q} (k : ∀ z : alloc.vec.Vec _, AreZ z.val (u.take 8192) → f z ⦃ Q ⦄) :
        (do let i ← params.Form.keyed s.form
            let t ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice glaze_lasting.zq.Zq) x { «end» := i }
            let z ← alloc.slice.Slice.to_vec glaze_lasting.zq.Zq.Insts.CoreCloneClone t
            f z) ⦃ Q ⦄ := by
      have := h.length_eq
      refine spec_bind (hs.1 ▸ keyed_spec) fun i hi => ?_
      step as ⟨t, ht, _⟩
      refine spec_bind (alloc.slice.Slice.to_vec_spec glaze_lasting.zq.Zq.Insts.CoreCloneClone t fun _ _ => rfl) fun z hz => k z ?_
      rw [show z.val = t.val by rw [hz]; rfl, ht, hi, List.slice_zero_j]; exact h.take _
    simp only [setup.Run.store_loop.body, nx, bind_tc_ok, uncurry_apply_pair, secret_deref, secret_new]
    refine spec_bind (GlazeJoined.Sign.vec_at _ k (by omega)) fun t et => cut (et ▸ b3) b2 fun z hz => spec_bind (at_mut p1 k (by omega)) ?_
    rintro ⟨_, back⟩ ⟨rfl, hb⟩
    refine spec_bind (GlazeJoined.Sign.vec_at _ k (by omega)) fun o eo => cut (eo ▸ c4) c3 fun z' hz' => spec_bind (at_mut v1 k (by omega)) ?_
    rintro ⟨_, back'⟩ ⟨rfl, hb'⟩
    dsimp only at hb hb'
    refine (spec_ok _).2 ⟨_, rfl, by simp [hb, a1], by simp [hb', a2], fun i h h' => ?_, fun i h h' => ?_⟩ <;> dsimp only at h ⊢
    · simp only [hb, List.getElem_set]
      split
      · next q => subst q; rw [if_pos (by omega)]; exact ⟨b1, b2, hz⟩
      · have := a3 i (by omega) h'; simpa only [show i < k.val + 1 ↔ i < k.val by omega] using this
    · simp only [hb', List.getElem_set]
      split
      · next q => subst q; rw [if_pos (by omega)]; exact ⟨c1, c2, c3, hz'⟩
      · have := a4 i (by omega) h'; simpa only [show i < k.val + 1 ↔ i < k.val by omega] using this
  · rintro it it' ⟨p1, v1⟩ nx ⟨a1, a2, a3, a4⟩
    simp only [setup.Run.store_loop.body, nx, bind_tc_ok, uncurry_apply_pair]
    have n : p.len.val = P.length := by simpa using l1
    refine (spec_ok _).2 ⟨_, rfl, rfl, List.forall₂_iff_get.2 ⟨a1, fun i h h' => ?_⟩, List.forall₂_iff_get.2 ⟨a2, fun i h h' => ?_⟩⟩
    · have := a3 i h h'; rw [if_pos (by omega)] at this; exact ⟨this.1, this.2.2⟩
    · have := a4 i h h'; rw [if_pos (by omega)] at this; exact ⟨this.1, this.2.1, this.2.2.2⟩
end Refine.GlazeSamples.Setup
