import Refine.OwnKeys.Proof.Board
/-! # The tables of the board -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.OwnKeys.Board
open Aeneas Aeneas.Std Result Rust Classical Finset Seed Seed.OwnKeys own_key_timelock
open Common (Bytes)
variable {F : Funs} {N : ℕ} [X : Ext]

theorem fits {p j salt items sig a} (v : Valid F p j salt items sig) (ha : a < p.views.val.length) :
    size salt * a + size salt ≤ items.length := by
  rw [v.1, Nat.mul_comm _ (size salt), ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ ha
theorem Keyed.holds {K} (s : Keyed F K) : K.keys.val.length = K.plan.epoch.n.val ∧ ∀ j < K.plan.epoch.n.val,
    K.keys.val[j]!.val = [] ∨ ∃ y, K.salt = some y ∧ ∃ sig, Valid F K.plan j (some y) (bytes K.keys.val[j]!.val) sig := by
  obtain ⟨p, _ | y, ks, seen⟩ := K
  · have c : Counted F p none ks.val := Blank.counted s.2.2
    refine ⟨c.1, fun j hj => .inl ?_⟩
    have hj : j < ks.val.length := c.1 ▸ hj
    have m : bytes ks.val[j].val ∈ owned ks.val := List.mem_map_of_mem (List.getElem_mem hj)
    have := List.eq_of_mem_replicate ((show owned ks.val = _ from s.2.2) ▸ m)
    rw [getElem!_pos _ j hj]
    exact List.length_eq_zero_iff.1 (by rw [← bytes_length, this]; rfl)
  · have c : Counted F p (some y) ks.val := s.2.2
    exact ⟨c.1, fun j hj => (c.2 j (c.1 ▸ hj)).imp_right fun v => ⟨y, rfl, v⟩⟩
theorem entry_spec {K} (s : Keyed F K) (j a : Usize) (hj : j.val < K.plan.epoch.n.val) (ha : a.val < K.plan.views.val.length) :
    board.Keys.entry K j a ⦃ o => if K.plan.digests.val[j.val]!.val = [] ∨ K.keys.val[j.val]!.val = [] then o = none else
      ∃ e ∈ o, e.key.val = item 1568 a.val K.keys.val[j.val]!.val ∧ e.digest.val = item 32 a.val K.plan.digests.val[j.val]!.val ⦄ := by
  have l1 := s.1.digests.1
  have l2 := s.holds.1
  unfold board.Keys.entry
  step as ⟨d, hd⟩
  step as ⟨y, hy⟩
  have hd : K.plan.digests.val[j.val]! = d := by rw [hd, getElem!_pos _ _ (by omega)]
  have hy : K.keys.val[j.val]! = y := by rw [hy, getElem!_pos _ _ (by omega)]
  have vd := s.1.digests.2 j.val (by omega)
  have vy := s.holds.2 j.val hj
  rw [hd] at vd ⊢
  rw [hy] at vy ⊢
  step as ⟨b, hb⟩
  split
  · exact (WP.spec_ok _).2 (by rw [if_pos (.inl (by simp_all))])
  have nd : d.val ≠ [] := by simp_all
  step as ⟨c, hc⟩
  split
  · exact (WP.spec_ok _).2 (by rw [if_pos (.inr (by simp_all))])
  have ny : y.val ≠ [] := by simp_all
  obtain ⟨_, vd⟩ := vd.resolve_left nd
  obtain ⟨_, -, _, vy⟩ := vy.resolve_left ny
  step with item_spec 1568#usize y.deref a (by simpa [size] using fits vy ha) as ⟨u, hu⟩
  step with item_spec 32#usize d.deref a (by simpa [size] using fits vd ha) as ⟨w, hw⟩
  rw [if_neg (not_or.2 ⟨nd, ny⟩)]
  exact ⟨_, rfl, by simpa using hu, by simpa using hw⟩
/-- What stands at place a of a closed board. -/
def At (K : board.Keys) (a : ℕ) (u : U64) (o : Option board.Planned) : Prop := match K.salt with
  | none => o = none
  | some s => ∃ an : Slice (Option table.Entry), Announced K a an.val ∧ table.Table.for_rule K.plan.epoch u s an = ok (o.map (·.table)) ∧
      ∀ t ∈ o, t.rule = K.plan.epoch.rule
theorem table_spec (h : F.Are X) {K} (s : Keyed F K) (a : Usize) (lt : a.val < K.plan.views.val.length) :
    board.Keys.table K a ⦃ At K a.val K.plan.views.val[a.val] ⦄ := by
  have few := s.1.parties.2.1
  have big := usize_big
  unfold board.Keys.table board.Keys.table_loop
  refine WP.spec_bind (index_loop _ (fun i (v : alloc.vec.Vec (Option table.Entry)) => v.val.length = i ∧ ∀ j < i,
    if K.plan.digests.val[j]!.val = [] ∨ K.keys.val[j]!.val = [] then v.val[j]! = none
    else ∃ e ∈ v.val[j]!, e.key.val = item 1568 a.val K.keys.val[j]!.val ∧ e.digest.val = item 32 a.val K.plan.digests.val[j]!.val)
    (fun v => Announced K a.val v.val) _ _ _ (by simp) (by simp) ?_ ?_) fun an han => ?_
  · rintro i it it' v hi e ⟨l, hv⟩
    simp only [board.Keys.table_loop.body, e, bind_tc_ok]
    step with entry_spec s i a hi lt as ⟨o, ho⟩
    step as ⟨w, hw⟩
    refine ⟨_, rfl, by simp [hw, l], fun j hj => ?_⟩
    rcases (by omega : j < i.val ∨ j = i.val) with c | rfl
    · rw [show w.val[j]! = v.val[j]! by rw [hw]; simp_lists]; exact hv j c
    · rw [show w.val[i.val]! = o by rw [hw, ← l]; simp]; exact ho
  · rintro it it' v e ⟨l, hv⟩
    simp only [board.Keys.table_loop.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, l, l ▸ hv⟩
  step as ⟨u, hu⟩
  subst hu
  unfold At
  cases K.salt <;> simp only [bind_tc_ok, branch_some, branch_none, from_residual_eq]
  · exact (WP.spec_ok _).2 rfl
  rename_i y
  obtain ⟨o, e, -⟩ := WP.spec_imp_exists (tables F.valid F.context F.table h.valid h.context h.table K.plan.epoch K.plan.views.val[a.val] y
    an.deref rfl)
  rw [e]
  cases o <;> simp only [bind_tc_ok, branch_some, branch_none, from_residual_eq] <;>
    exact (WP.spec_ok _).2 ⟨an.deref, by rw [deref_val]; exact han, e, by simp⟩

theorem announced_one {K K' : board.Keys} {a an an'} (n : K.plan.epoch.n = K'.plan.epoch.n)
    (d : ∀ j < K.plan.epoch.n.val, K.plan.digests.val[j]!.val = K'.plan.digests.val[j]!.val)
    (y : ∀ j < K.plan.epoch.n.val, K.keys.val[j]!.val = K'.keys.val[j]!.val) (p : Announced K a an) (q : Announced K' a an') : an = an' := by
  have l : an.length = an'.length := by rw [p.1, q.1, n]
  refine List.ext_getElem l fun j h1 h2 => ?_
  have p1 := p.2 j h1
  have q1 := q.2 j h2
  rw [← d j (p.1 ▸ h1), ← y j (p.1 ▸ h1)] at q1
  rw [getElem!_pos an j h1] at p1
  rw [getElem!_pos an' j h2] at q1
  split_ifs at p1 q1
  · rw [p1, q1]
  · obtain ⟨⟨k1, d1⟩, e1, a1, b1⟩ := p1
    obtain ⟨⟨k2, d2⟩, e2, a2, b2⟩ := q1
    rw [show an[j] = _ from e1, show an'[j] = _ from e2, (array_val_inj k1 k2).1 (a1.trans a2.symm), (array_val_inj d1 d2).1 (b1.trans b2.symm)]
theorem one_table {K K' : board.Keys} {B B'} (ep : K.plan.epoch = K'.plan.epoch) (v : K.plan.views = K'.plan.views) (s : K.salt = K'.salt)
    (d : ∀ j < K.plan.epoch.n.val, K.plan.digests.val[j]!.val = K'.plan.digests.val[j]!.val)
    (y : ∀ j < K.plan.epoch.n.val, K.keys.val[j]!.val = K'.keys.val[j]!.val) (c : Closed K B) (c' : Closed K' B') (u : U64) :
    tableAt B u = tableAt B' u := by
  obtain ⟨-, -, c1, c2, -, c3⟩ := c
  obtain ⟨-, -, d1, d2, -, d3⟩ := c'
  have vv : B.views = B'.views := by rw [c1, d1, v]
  have : B.tables.val = B'.tables.val := by
    refine List.ext_getElem (by rw [c2, d2, vv]) fun a h1 h2 => ?_
    have lt : a < K.plan.views.val.length := by rw [← c1, ← c2]; exact h1
    obtain ⟨o, ho, q⟩ := c3 a _ (List.getElem?_eq_getElem lt)
    obtain ⟨o', ho', q'⟩ := d3 a K.plan.views.val[a] (by rw [← v]; exact List.getElem?_eq_getElem lt)
    rw [Option.mem_def, List.getElem?_eq_getElem h1, Option.some.injEq] at ho
    rw [Option.mem_def, List.getElem?_eq_getElem h2, Option.some.injEq] at ho'
    rw [ho, ho']
    rw [← s] at q'
    cases es : K.salt <;> rw [es] at q q'
    · rw [q, q']
    · obtain ⟨an, p, q, r⟩ := q
      obtain ⟨an', p', q', r'⟩ := q'
      obtain rfl : an = an' := Slice.ext _ _ (announced_one (congrArg (·.n) ep) d y p p')
      rw [← ep, q] at q'
      have := Result.ok_injective q'
      cases o <;> cases o' <;> simp_all
      rename_i t t'
      cases t; cases t'; simp_all
  rw [tableAt, tableAt, this, vv]
variable (F)
theorem lists : Lists F := fun h => ⟨fun K s => by
  have few := s.1.plan.2.2.1
  have big := usize_big
  unfold board.Keys.close board.Keys.close_loop
  refine WP.spec_bind (index_loop _ (fun i (v : alloc.vec.Vec (Option board.Planned)) => v.val.length = i ∧
    ∀ a u, a < i → K.plan.views.val[a]? = some u → ∃ o ∈ v.val[a]?, At K a u o) (fun v => v.val.length = K.plan.views.val.length ∧
    ∀ a u, K.plan.views.val[a]? = some u → ∃ o ∈ v.val[a]?, At K a u o) _ _ _ (by simp) (by simp) ?_ ?_)
    fun v hv => (WP.spec_ok _).2 ⟨rfl, rfl, rfl, hv.1, rfl, hv.2⟩
  · rintro i it it' v hi e ⟨l, hv⟩
    have hi : i.val < K.plan.views.val.length := by simpa [nums] using hi
    simp only [board.Keys.close_loop.body, e, bind_tc_ok]
    step with table_spec h s i hi as ⟨o, ho⟩
    step as ⟨w, hw⟩
    refine ⟨_, rfl, by simp [hw, l], fun a u ha q => ?_⟩
    rcases (by omega : a < i.val ∨ a = i.val) with c | rfl
    · rw [hw, List.getElem?_append_left (by omega)]; exact hv a u c q
    · exact ⟨o, by rw [hw, ← l]; simp, (List.getElem?_eq_some_iff.1 q).2 ▸ ho⟩
  · rintro it it' v e ⟨l, hv⟩
    simp only [board.Keys.close_loop.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, by simpa using l, fun a u q => hv a u (by simpa using (List.getElem?_eq_some_iff.1 q).1) q⟩,
  fun B e u l => by unfold board.Board.table; split; exacts [table_eq B u l, rfl], fun _ _ _ _ => one_table⟩

omit F in
theorem ridden (B : board.Board) (vote view) (l : B.tables.val.length = B.views.val.length) :
    ∃ o, Rides B vote view o ∧ B.ridden vote view = ok o := by
  obtain ⟨c, e⟩ : ∃ c, table.carried B.rule vote view = ok c := by
    cases B.rule
    exacts [(WP.spec_imp_exists (carries (N := 0) vote view).1).imp fun _ => And.left,
      (WP.spec_imp_exists (carries (N := 0) vote view).2).imp fun _ => And.left]
  refine ⟨_, ⟨c, e, rfl⟩, ?_⟩
  unfold board.Board.ridden
  rw [e, bind_tc_ok]
  cases c
  exacts [rfl, table_eq B _ l]
omit F in
theorem calls : Calls := fun t => by
  refine ⟨fun label M fresh least => ?_, fun _ _ _ _ => rfl, rfl, rfl, rfl⟩
  obtain ⟨b, e, hb⟩ := WP.spec_imp_exists (erased_spec fresh.to_slice)
  unfold board.Planned.seal board.seal_to
  rw [to_slice_val] at hb
  have rule : table.Rule.Insts.CoreCmpPartialEqRule.eq t.rule .InView = ok (decide (t.rule = .InView)) := by
    cases t.rule <;> simp [table.Rule.Insts.CoreCmpPartialEqRule.eq, read_discriminant, table.Rule.read_discriminant]
  simp only [rule, show board.Planned.threshold t = ok t.table.t from rfl, lift, bind_tc_ok, e, decide_eq_true_eq]
  by_cases c : t.rule = .InView
  · rw [if_pos c]
    split
    · rw [if_pos (.inl ⟨c, ‹_›⟩)]
    · exact if_congr (hb.trans (or_iff_right fun q => ‹¬ _› q.2).symm) rfl rfl
  · rw [if_neg c]
    exact if_congr (hb.trans (or_iff_right fun q => c q.1).symm) rfl rfl
omit F in
theorem board_reads : Reads := fun B e u label given x reading l => by
  unfold board.Board.open board.Board.table
  by_cases c : e = B.number
  · subst c
    rw [if_pos rfl, table_eq B u l, bind_tc_ok, if_neg (not_not.2 rfl)]
    cases tableAt B u
    exacts [if_pos rfl, rfl]
  · rw [if_neg c, bind_tc_ok, if_pos c]
    exact if_neg (Ne.symm c)
variable (k : MlKem) (H : Oracles N)
theorem votes : Votes F k H := fun h B i root r vote view l => by
  obtain ⟨o, ride, e⟩ := ridden B vote view l
  unfold board.Board.field board.Board.check board.Board.meets
  refine ⟨rfl, fun x ne => ⟨if_pos (by simpa using ne), if_pos (by simpa using ne.symm), ?_⟩, o, ride, ?_⟩
  · cases o <;> simp only [e, bind_tc_ok, if_neg ne]
  cases o <;> simp only [e, bind_tc_ok, bne_self_eq_false, Bool.false_eq_true, if_false, if_true]
  · refine ⟨by split_ifs <;> first | rfl | scalar_tac, ?_, trivial⟩
    split
    · obtain ⟨b, eb, hb⟩ := WP.spec_imp_exists (same_spec r.to_slice (Array.repeat 32#usize 0#u8).to_slice)
      simp only [lift, bind_tc_ok, eb, hb, to_slice_val, array_val_inj]
      exact congrArg ok (decide_eq_decide.2 (and_iff_right (by scalar_tac)).symm)
    · exact congrArg ok (decide_eq_false fun q => by have := q.1; scalar_tac).symm
  rename_i t
  refine fun g run => ⟨?_, (fields t.table i r g run).1, ?_⟩
  · unfold board.Planned.shown
    step with release_spec h as ⟨x, hx⟩
    step with (fields t.table i x g run).2 as ⟨y, hy⟩
    step
    intro z
    rw [hy]
    exact exists_congr fun j => and_congr_right fun e => by rw [hx, e]
  · have := g.size
    unfold board.Planned.meets
    dsimp only
    split
    · exact (WP.spec_ok _).2 (iff_of_false (by simp) fun ⟨j, q, _⟩ => by have := j.2; scalar_tac)
    have hi : i.val < N := by scalar_tac
    step as ⟨o, ho⟩
    have en (j : Fin N) (q : j = i.val) : (model N t.table).entry j = o.map fun e => (e.key, e.digest) := by
      show Option.map _ _ = _
      rw [q, ho, getElem!_pos _ _ (by omega)]
    cases o
    · exact (WP.spec_ok _).2 (iff_of_false (by simp) fun ⟨j, q, x, m, _⟩ => by rw [en j q] at m; cases m)
    rename_i x
    step with (announces t.table.cx t.table.salt i ⟨i.val, hi⟩ r run rfl).1 as ⟨d, hd⟩
    simp only [lift, bind_tc_ok]
    step as ⟨b, hb⟩
    rw [hb, decide_eq_true_eq, to_slice_val, to_slice_val, array_val_inj, hd]
    refine ⟨fun q => ⟨⟨i.val, hi⟩, rfl, _, en _ rfl, q.symm⟩, fun ⟨j, q, y, m, c⟩ => ?_⟩
    rw [en j q] at m
    cases m
    obtain rfl : j = ⟨i.val, hi⟩ := Fin.ext q
    exact c.symm

omit k H
theorem made (h : F.Are X) {K B u t} (n : K.plan.epoch.n.val = N) (c : Closed K B) (e : tableAt B u = some t) :
    Good N t.table ∧ t.table.cx = F.context (epochBytes K.plan.epoch) u ∧ K.salt = some t.table.salt ∧ ∃ a, K.plan.views.val[a]? = some u ∧
      ∀ j : Fin N, ∀ x ∈ (model N t.table).entry j, K.plan.digests.val[j.val]!.val ≠ [] ∧ K.keys.val[j.val]!.val ≠ [] ∧
        x.1.val = item 1568 a K.keys.val[j.val]!.val ∧ x.2.val = item 32 a K.plan.digests.val[j.val]!.val := by
  obtain ⟨-, -, c1, c2, -, c3⟩ := c
  replace e := Option.join_eq_some_iff.1 e
  have lt : B.views.val.idxOf u < B.views.val.length := c2 ▸ (List.getElem?_eq_some_iff.1 e).1
  have ha : K.plan.views.val[B.views.val.idxOf u]? = some u := by rw [← c1, List.getElem?_eq_getElem lt, List.getElem_idxOf]
  obtain ⟨o, ho, q⟩ := c3 _ u ha
  obtain rfl := Option.some.inj (e.symm.trans ho)
  cases es : K.salt <;> rw [es] at q
  · cases q
  obtain ⟨an, han, q, -⟩ := q
  have g := tables F.valid F.context F.table h.valid h.context h.table K.plan.epoch u ‹_› an (han.1.trans n)
  dsimp only at g
  rw [q, WP.spec_ok] at g
  obtain ⟨-, -, -, g1, -, g2, g3, g4, -⟩ := g
  refine ⟨g1, g3, congrArg some g2.symm, _, ha, fun j x hx => ?_⟩
  rw [Option.mem_def, g4] at hx
  replace hx : entries an.val j = some x := by split_ifs at hx <;> first | exact hx | cases hx
  have := han.2 j.val (by rw [han.1, n]; exact j.2)
  unfold entries at hx
  split_ifs at this with c
  · rw [this] at hx; cases hx
  · obtain ⟨y, hy, a1, a2⟩ := this
    rw [show an.val[j.val]! = some y from hy] at hx
    cases hx
    exact ⟨(not_or.1 c).1, (not_or.1 c).2, a1, a2⟩
theorem bytes_item (n a l) : bytes (item n a l) = item n a (bytes l) := by rw [item, item, bytes_take, bytes_drop]
omit X in
theorem owned_get {l : Batches} {j : ℕ} {x} (h : (owned l)[j]? = some x) : bytes l[j]!.val = x := by
  obtain ⟨y, a, rfl⟩ := Option.map_eq_some_iff.1 (List.getElem?_map.symm.trans h)
  rw [List.getElem!_eq_getElem?_getD, a]; rfl
theorem tied : Tied F (N := N) := fun h K B u t L L' seen n c e f f' => by
  obtain ⟨g1, g2, g3, a, ha, g⟩ := made F h n c e
  refine ⟨g1, g2, g3, a, ha, fun j z hz => ?_⟩
  obtain ⟨nd, ny, a1, a2⟩ := g j z hz
  have nil {v : List U8} (q : bytes v = []) : v = [] := List.length_eq_zero_iff.1 (by rw [← bytes_length, q]; rfl)
  obtain ⟨q, -⟩ | ⟨x, cx, ex, -⟩ := f j (n ▸ j.2)
  · exact (nd (nil (owned_get q))).elim
  obtain ⟨q, -⟩ | ⟨y, cy, ey, -⟩ := f' j (n ▸ j.2)
  · exact (ny (nil (owned_get q))).elim
  exact ⟨x, cx.1, y, cy.1, cx.2.1, cy.2.1, cx.2.2.1, cy.2.2.1, by rw [a1, bytes_item, owned_get ey], by rw [a2, bytes_item, owned_get ex]⟩
omit X in
theorem bind_ok {α β : Type} {x : Result α} {f : α → Result β} {y} (h : x >>= f = ok y) : ∃ a, x = ok a ∧ f a = ok y := by
  cases x <;> simp_all [bind_tc_ok]
theorem shown : Shown F (N := N) := fun h B i j root vote x view z b l late pos e => by
  obtain ⟨o, ⟨c, ec, ho⟩, er⟩ := ridden B vote view l
  unfold board.Board.field at e
  split at e
  · cases Result.ok_injective e
  cases o <;> simp only [er, bind_tc_ok] at e
  · split at e <;> cases Result.ok_injective e
    exact .inl rfl
  rename_i t
  obtain ⟨u, rfl, q⟩ := Option.bind_eq_some_iff.1 ho.symm
  have car := (carries (N := N) vote view).2
  rw [← late, ec, WP.spec_ok] at car
  obtain ⟨x, ex, rfl⟩ := WP.spec_imp_exists (release_spec h root t.table.cx i)
  suffices z = (0 : Word) ∨ z = F.release root t.table.cx i.val from this.imp_right fun g => ⟨u, t, q, g, (car.2 j b u pos).1 rfl⟩
  unfold board.Planned.shown at e
  rw [ex, bind_tc_ok] at e
  obtain ⟨y, ef, e⟩ := bind_ok e
  obtain ⟨_, -, e⟩ := bind_ok e
  cases Result.ok_injective e
  unfold table.Table.field at ef
  dsimp only at ef
  split at ef
  · cases Result.ok_injective ef
  obtain ⟨_, -, ef⟩ := bind_ok ef
  split at ef
  · cases Result.ok_injective ef; exact .inl rfl
  obtain ⟨_, -, ef⟩ := bind_ok ef
  simp only [bind_tc_ok, ct.open] at ef
  split at ef <;> cases Result.ok_injective ef
  exact .inr rfl

variable (k : MlKem) (H : Oracles N)
theorem missed_passes (h : F.Are X) {K B} (i : Usize) (root vote view) (n : K.plan.epoch.n.val = N) (hi : i.val < N) (c : Closed K B)
    (run : ∀ t, Rides B vote view (some t) → Runs X t.table.cx k H)
    (miss : K.plan.digests.val[i.val]!.val = [] ∨ K.keys.val[i.val]!.val = []) :
    B.field i root vote B.number view = ok (some (0 : Word)) ∧ B.check i vote B.number view (0 : Word) = ok true := by
  obtain ⟨-, -, o, ride, v⟩ := votes F k H h B i root 0 vote view c.2.2.2.1
  have hn : i.val < B.n.val := by rw [c.2.1, n]; exact hi
  cases o
  · exact ⟨v.1.trans (by rw [if_pos hn]), v.2.1.trans (congrArg ok (decide_eq_true ⟨hn, rfl⟩))⟩
  rename_i t
  have r := run t ride
  obtain ⟨_, -, ho⟩ := id ride
  obtain ⟨u, -, e⟩ := Option.bind_eq_some_iff.1 ho.symm
  obtain ⟨g1, -, -, a, -, g⟩ := made F h n c e
  let j : Fin N := ⟨i.val, hi⟩
  have no : ¬ ((model N t.table).entry j).isSome := fun q => by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 q
    obtain ⟨a1, a2, -⟩ := g j x hx
    exact miss.elim a1 a2
  obtain ⟨y, ey, hy⟩ := WP.spec_imp_exists (v g1 r).1
  obtain ⟨b, eb, hb⟩ := WP.spec_imp_exists (v g1 r).2.1
  exact ⟨ey.trans (congrArg ok ((hy _).2 ⟨j, rfl, by rw [if_neg no]⟩)), by rw [eb, hb.2 ⟨j, rfl, by rw [if_neg no]⟩]⟩
theorem honest : Honest F k H := fun h K B i root vote view n hi c run => by
  refine ⟨fun hd hk => ?_, missed_passes F k H h i root vote view n hi c run⟩
  obtain ⟨-, -, o, ride, v⟩ := votes F k H h B i root 0 vote view c.2.2.2.1
  have again (z) := (votes F k H h B i root z vote view c.2.2.2.1).2.2
  have one {o'} (q : Rides B vote view o') : o' = o := by
    obtain ⟨_, a, rfl⟩ := q
    obtain ⟨_, b, rfl⟩ := ride
    rw [Result.ok_injective (a.symm.trans b)]
  have hn : i.val < B.n.val := by rw [c.2.1, n]; exact hi
  cases o
  · exact ⟨_, v.1.trans (by rw [if_pos hn]), v.2.1.trans (congrArg ok (decide_eq_true ⟨hn, rfl⟩))⟩
  rename_i t
  have r := run t ride
  obtain ⟨_, -, ho⟩ := id ride
  obtain ⟨u, -, e⟩ := Option.bind_eq_some_iff.1 ho.symm
  obtain ⟨g1, g2, g3, a, ha, g⟩ := made F h n c e
  obtain ⟨y, ey, hy⟩ := WP.spec_imp_exists (v g1 r).1
  let j : Fin N := ⟨i.val, hi⟩
  have check (z) (q : if ((model N t.table).entry j).isSome then Passes k H (model N t.table) j z else z = (0 : Word)) :
      B.check i vote B.number view z = ok true := by
    obtain ⟨_, a, w⟩ := again z
    obtain rfl := one a
    obtain ⟨b, eb, hb⟩ := WP.spec_imp_exists (w g1 r).2.1
    rw [eb, hb.2 ⟨j, rfl, q⟩]
  by_cases c : ((model N t.table).entry j).isSome
  swap
  · exact ⟨_, ey.trans (congrArg ok ((hy _).2 ⟨j, rfl, by rw [if_neg c]⟩)), check _ (by rw [if_neg c])⟩
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 c
  obtain ⟨-, -, a1, a2⟩ := g j x hx
  have cast : (UScalar.cast .U64 i).val = i.val := usize_cast_u64 i
  have pass : Passes k H (model N t.table) j (F.release root t.table.cx j) := by
    have b1 := congrArg bytes a1
    have b2 := congrArg bytes a2
    rw [bytes_item, hk _ g3, keysOf] at b1
    rw [bytes_item, hd, digestsOf] at b2
    replace b1 := (array_val_inj _ _).1 (bytes_inj.1 (b1.trans (item_flat (n := 1568#usize) _ _ a u ha)))
    replace b2 := (array_val_inj _ _).1 (bytes_inj.1 (b2.trans (item_flat (n := 32#usize) _ _ a u ha)))
    obtain ⟨seed, e1, e2⟩ := h.key t.table.cx t.table.salt (UScalar.cast .U64 i) (F.release root t.table.cx j)
    obtain rfl := Result.ok_injective (e1.symm.trans (r.seed _ _ j _ cast))
    have k1 := Result.ok_injective (e2.symm.trans (r.key _))
    have k2 := Result.ok_injective ((h.announce ..).symm.trans (r.announce _ j (F.release root t.table.cx j) cast))
    rw [cast] at k1 k2
    exact hx.trans (congrArg some (Prod.ext (b1.trans (by rw [releaseOf, ← g2]; exact k1)) (b2.trans (by rw [releaseOf, ← g2]; exact k2))))
  exact ⟨_, ey.trans (congrArg ok ((hy _).2 ⟨j, rfl, by rw [if_pos c]; exact ⟨pass, rfl⟩⟩)), check _ (by rw [if_pos c]; exact pass)⟩
end Refine.OwnKeys.Board
