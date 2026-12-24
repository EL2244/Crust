import Refine.SeedEngineFirm.Proof.Probe.Narrow
/-! # The calls give the lanes that the engine draws -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Pass
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Classical Finset
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.firm.sweep (Logs Table Job Drawn Units)
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (read)
open seed_engine.firm.probe (Group Found)
variable {k : keys.Keys} {aes : Cipher} {P : Plan} {names : Slice (Array U8 64#usize)} {wanted : Slice (Wire × Usize × Usize)}

/-- The names of the streams as bytes. -/
def namesOf (names : Slice (Array U8 64#usize)) : List Bytes := names.val.map (bytes ·.val)
theorem name_get (l : Slice (Array U8 64#usize)) {i : ℕ} (h : i < l.val.length) : (namesOf l)[i]! = bytes (l.val[i]!).val := by
  rw [namesOf, getElem!_pos _ i (by simpa using h), List.getElem_map, getElem!_pos l.val i h]
theorem nothing_spec (n : Usize) : firm.probe.nothing n ⦃ r => r.val.length = n.val ∧ ∀ i < n.val, r.val[i]! = .None ⦄ := by
  have := n.hBounds
  unfold firm.probe.nothing firm.probe.nothing_loop
  refine fill_list _ (fun _ d => d = store.Data.None) _ _ rfl ?_ ?_
  · intro i it it' y hi nx l
    simp only [firm.probe.nothing_loop.body, nx, bind_tc_ok]
    step as ⟨y', hy⟩
    exact ⟨_, _, rfl, hy, rfl⟩
  · intro it it' y nx
    simp only [firm.probe.nothing_loop.body, nx, bind_tc_ok]; rfl
/-- The stream and the number of the name of a region. -/
def keyOf (G : Region) : Use × Usize := (G.stream, G.«name».1)
theorem strike_spec (l : Slice Region) (a : Usize) (left : Slice Bool) (h : left.val.length = l.val.length) (ha : a.val < l.val.length) : firm.probe.strike l a left
    ⦃ r => r.val.length = l.val.length ∧ ∀ j, a.val ≤ j → j < l.val.length → (r.val[j]! = false ↔ left.val[j]! = false ∨ keyOf l.val[j]! = keyOf l.val[a.val]!) ⦄ := by
  unfold firm.probe.strike firm.probe.strike_loop
  refine spec_bind (at_slice l a ha) fun G eG => spec_bind (at_slice l a ha) fun G' eG' => ?_
  subst eG eG'
  refine spec_mono (set_loop (·.val) _ (fun j b => b = false ↔ left.val[j]! = false ∨ keyOf l.val[j]! = keyOf l.val[a.val]!) (fun _ => True) _ _ left
    (by simp; omega) le_rfl trivial ?_ ?_) fun r g => ⟨g.1.trans h, fun j h1 h2 => g.2.2.1 j h1 (show j < left.val.length by omega)⟩
  · intro j it it' y _ hj nx ly _ g
    have hj : j.val < left.val.length := hj
    simp only [firm.probe.strike_loop.body, nx, bind_tc_ok]
    refine spec_bind (at_slice l j (by omega)) fun G eG => spec_bind (at_slice l j (by omega)) fun G' eG' => ?_
    subst eG eG'
    refine spec_bind (Pₘ := fun b : Bool => b = false ↔ keyOf l.val[j.val]! = keyOf l.val[a.val]!) ?_ fun b hb => spec_bind (at_slice y j (by omega)) fun c hc => ?_
    · simp only [Pair.Insts.CoreCmpPartialEqPair.ne, core.cmp.PartialEq.ne.default, After.use_eq, After.is, keyOf, bind_tc_ok, Prod.mk.injEq]
      generalize l.val[j.val]! = G, l.val[a.val]! = G'
      by_cases d : G.stream = G'.stream <;> simp [d, UScalar.eq_equiv]
    step as ⟨s, hs⟩
    exact ⟨_, _, rfl, by rw [hs, Slice.set_val_eq], by rw [Bool.and_eq_false_iff, hb, hc, g]⟩
  · intro it it' y nx
    simp only [firm.probe.strike_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 rfl
/-- The runs that are done are right, and the others are absent. -/
def Filled (aes : Cipher) (P : Plan) (k : keys.Keys) (nm : List Bytes) (l : List (Wire × Usize × Usize)) (D : ℕ → Prop) (out : List (store.Data × store.Data)) : Prop :=
  out.length = l.length ∧ ∀ i < l.length, (D i → IsRun aes P k nm l[i]!.1.val l[i]!.2.1.val l[i]!.2.2.val out[i]!) ∧ (¬ D i → out[i]! = (.None, .None))
variable [X : Ext]
theorem draw_all (W : Words64) (A : Aes X aes) (L : Aligns X) (hk : Keyed k) (ek : k.terms = P.terms) (hP : Drawable P) (hl : wanted.val.length < cap)
    (hw : ∀ t ∈ wanted.val, RunOk P names.val.length t.1.val t.2.1.val t.2.2.val) {g} (h : Narrowed P wanted.val wanted.val.length g) (out : Slice (store.Data × store.Data))
    (ho : Filled aes P k (namesOf names) wanted.val (fun _ => False) out.val) : firm.probe.draw_all k (smallOf P g) names g.«from».deref out
      ⦃ r => Filled aes P k (namesOf names) wanted.val (· ∈ nats g.«from».val) r.val ⦄ := by
  obtain ⟨l1, l2, l3⟩ := h.lengths
  have hQ := small_drawable hP hl hw h
  have ef : g.from.deref.len.val = g.from.val.length := by simp
  have facts (j) (hj : j < g.from.val.length) : (∃ r a, (node (smallOf P g) j).op = .Drawn r a ∧ r.val = j) ∧ (region (smallOf P g) j).copy = none ∧
      (region (smallOf P g) j).name.1.val < names.val.length ∧ (g.from.val[j]!).val < wanted.val.length := by
    have lt := h.order.2 _ (Gr.nats_at g.from.val j ▸ get_of_all (l := nats g.from.val) (fun _ h => h) (by simpa using hj))
    obtain ⟨r, a, -, -, -, r', a', p, -, -, -, -, e, e', -, eG, -⟩ := h.runs j hj
    exact ⟨⟨r', a', by rw [node, smallOf, e], e'⟩, by rw [region, smallOf, eG], by rw [region, smallOf, eG]; exact (run_facts hP (get_of_all hw lt) p).1.2.2.2.2.2.1, lt⟩
  unfold firm.probe.draw_all
  refine spec_bind (nothing_spec _) fun pts ⟨lp, gp⟩ => spec_bind (nothing_spec _) fun vals ⟨lv, gv⟩ => spec_bind (fromElem_spec _ _ rfl _) fun left hl' => ?_
  unfold firm.probe.draw_all_loop
  refine index_loop _ (fun n (y : Slice (store.Data × store.Data) × alloc.vec.Vec Bool × alloc.vec.Vec store.Data × alloc.vec.Vec store.Data × alloc.vec.Vec store.Data ×
    alloc.vec.Vec store.Data × alloc.vec.Vec ((Wire × Wire) × store.Data)) => Filled aes P k (namesOf names) wanted.val (· ∈ (nats g.from.val).take n) y.1.val ∧
      y.2.1.val.length = g.from.val.length ∧ ∃ x, Stands (smallOf P g) ⟨y.2.2.1, y.2.2.2.1, y.2.2.2.2.1, y.2.2.2.2.2.1, y.2.2.2.2.2.2⟩ x ∧ ∀ j, n ≤ j →
        j < g.from.val.length → (y.2.1.val[j]! = false ↔ ∃ i < n, keyOf (region (smallOf P g) i) = keyOf (region (smallOf P g) j)) ∧
          (y.2.1.val[j]! = false → x.points j = (allDrawn aes (smallOf P g) k (namesOf names)).points j)) _ _ _ _ (by simp)
    ⟨by simpa using ho, by simp [hl'], ⟨fun _ => .none, fun _ => .none, fun _ => .none, fun _ => .none, []⟩, ⟨⟨by simp [smallOf, lp, l2], fun w p => by
      rw [← getElem!_pos pts.val w p, gp w (lp ▸ p)]; trivial⟩, ⟨by simp [smallOf, lv, l2], fun w p => by rw [← getElem!_pos vals.val w p, gv w (lv ▸ p)]; trivial⟩,
      by simp [Shows, smallOf], by simp [smallOf], by simp, by simp⟩, fun j _ hj => by simp [hl', hj]⟩ ?_ ?_
  · rintro n it it' ⟨o, left, s1, s2, s3, s4, s5⟩ hn nx ⟨g1, g2, x, g3, g4⟩
    have hn : n.val < g.from.val.length := ef ▸ hn
    dsimp only at *
    simp only [firm.probe.draw_all_loop.body, nx, bind_tc_ok]
    refine spec_bind (Pₘ := fun s : store.Store => ∃ x', Stands (smallOf P g) s x' ∧ ∀ j, n.val ≤ j → j < g.from.val.length → left.val[j]! = false ∨
      keyOf (region (smallOf P g) j) = keyOf (region (smallOf P g) n.val) → x'.points j = (allDrawn aes (smallOf P g) k (namesOf names)).points j) ?_
      fun s ⟨x', p1, p2⟩ => ?_
    · unfold firm.probe.draw_once
      refine spec_bind (cell_spec _ n (l1 ▸ hn)) fun G eG => spec_bind (cell_spec _ n (l1 ▸ hn)) fun G' eG' => ?_
      obtain rfl : G = region (smallOf P g) n.val := eG
      obtain rfl : G' = region (smallOf P g) n.val := eG'
      refine spec_bind (at_slice _ n (by simp; omega)) fun b eb => ?_
      rw [deref_val] at eb
      split <;> rename_i c
      · refine spec_bind (at_slice names _ (facts _ hn).2.2.1) fun rid er => spec_mono (drawsAmong_holds W X aes A L _ k _ x _ _ _ _ rid hQ hk ek g3
          (by simp [smallOf]; omega) fun r _ hr _ _ => by simp [(facts r (by simp at hr; omega)).2.1]) fun s hs => ⟨_, hs, fun j h1 h2 d => ?_⟩
        obtain ⟨r, a, e, rfl⟩ := (facts j h2).1
        by_cases f : keyOf (region (smallOf P g) r.val) = keyOf (region (smallOf P g) n.val)
        · simp only [keyOf, Prod.mk.injEq] at f
          rw [drawn_points e, f.2, name_get _ (facts _ hn).2.2.1, ← er]
          simp only [drawnOn, e]
          exact if_pos ⟨by simp, by simp; omega, f⟩
        · simp only [drawnOn, e]
          rw [if_neg fun q => f (Prod.ext q.2.2.1 q.2.2.2)]
          exact (g4 _ h1 h2).2 (d.resolve_right f)
      · refine (spec_ok _).2 ⟨x, g3, fun j h1 h2 d => (g4 j h1 h2).2 (d.elim id fun f => ?_)⟩
        obtain ⟨i, hi, e⟩ := (g4 _ le_rfl hn).1.1 (by simpa [← eb] using c)
        exact (g4 j h1 h2).1.2 ⟨i, hi, e.trans f.symm⟩
    refine spec_bind (Polys.lend_vec _) fun ⟨u, back⟩ ⟨gu, hb⟩ => spec_bind (strike_spec (smallOf P g).regions.deref n u (by simp [gu, smallOf]; omega)
      (by simp [smallOf]; omega)) fun u' ⟨lu, hu⟩ => spec_bind (at_slice _ n (by simpa using hn)) fun i ei => ?_
    rw [deref_val] at ei lu hu
    have li : i.val < wanted.val.length := ei ▸ (facts _ hn).2.2.2
    have := g1.1
    have lpts : s.points.val.length = g.from.val.length := p1.points.1.trans l2
    have hn' : n.val < (nats g.from.val).length := by simpa using hn
    have tk : (nats g.from.val).take (n.val + 1) = (nats g.from.val).take n.val ++ [i.val] := by
      rw [List.take_succ_eq_append_getElem hn', ← getElem!_pos _ n.val hn', Gr.nats_at, ei]
    have new : i.val ∉ (nats g.from.val).take n.val := fun c =>
      lt_irrefl _ ((List.pairwise_append.1 (tk ▸ h.order.1.sublist (List.take_sublist ..))).2.2 _ c _ (by simp))
    have old := (g1.2 _ li).2 new
    step as ⟨d, d1, bo, eo, hbo⟩
    rw [← getElem!_pos o.val i.val (by omega), old] at eo
    cases eo
    step as ⟨d2, bp, e2, hbp⟩
    refine ⟨_, rfl, ⟨by simp [hbo, this], fun a ha => ?_⟩, by rw [hb, lu]; exact l1, { x' with points := Function.update x'.points n.val .none },
      ⟨⟨by simp [hbp, p1.points.1], fun w hw => ?_⟩, p1.values, p1.publics, p1.handed, p1.stars, fun w hw a l e => ?_⟩, fun j h1 h2 => ?_⟩ <;> dsimp only at *
    · rw [hbo, Slice.set_val_eq, get_set _ (by omega), tk]
      by_cases c : a = i.val
      · rw [if_pos c, c]
        exact ⟨fun _ => ei ▸ small_points ek hP hw h hn (by rw [← p2 _ le_rfl hn (.inr rfl), e2]; exact p1.points.2 _ _), fun d => absurd (by simp) d⟩
      · simpa only [List.mem_append, List.mem_singleton, c, or_false, if_false] using g1.2 a ha
    · simp only [hbp, alloc.vec.Vec.set_val_eq, List.getElem_set, Function.update_apply, eq_comm (a := w)]
      split
      · trivial
      · exact p1.points.2 _ _
    · rw [Function.update_apply] at e
      split at e
      · cases e
      · exact p1.held w hw a l e
    · have := hu j (by omega) (l1 ▸ h2)
      rw [hb, this, gu, Function.update_of_ne (by omega)]
      refine ⟨by rw [(g4 j (by omega) h2).1, Nat.exists_lt_succ_right, eq_comm]; rfl, p2 j (by omega) h2⟩
  · rintro it it' ⟨o, _⟩ nx ⟨g1, _⟩
    simp only [firm.probe.draw_all_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at g1⟩
/-- The runs that are marked as done are right. Runs of numbers are done. -/
def Good (aes : Cipher) (P : Plan) (k : keys.Keys) (nm : List Bytes) (l : List (Wire × Usize × Usize)) (f : Found) : Prop :=
  f.done.val.length = l.length ∧ Filled aes P k nm l (f.done.val[·]! = true) f.out.val ∧ ∀ i < l.length, Numbered' P l[i]! → f.done.val[i]! = true
omit X in
theorem Filled.congr {nm l D D' o} (h : Filled aes P k nm l D o) (e : ∀ i < l.length, D' i ↔ D i) : Filled aes P k nm l D' o :=
  ⟨h.1, fun i hi => by simpa only [e i hi] using h.2 i hi⟩
theorem numbers_found (W : Words64) (A : Aes X aes) (L : Aligns X) (hk : Keyed k) (ek : k.terms = P.terms) (hP : Drawable P) (hl : wanted.val.length < cap)
    (hw : ∀ t ∈ wanted.val, RunOk P names.val.length t.1.val t.2.1.val t.2.2.val) (f : Found) (h1 : f.done.val = List.replicate wanted.val.length false)
    (h2 : Filled aes P k (namesOf names) wanted.val (fun _ => False) f.out.val) :
    firm.probe.numbers k P names wanted f ⦃ Good aes P k (namesOf names) wanted.val ⦄ := by
  unfold firm.probe.numbers
  refine spec_bind (Polys.lend_vec _) fun ⟨s, back⟩ ⟨gs, hb⟩ => spec_bind (narrow_of W hP hl hw s (gs.trans h1)) fun ⟨g, d⟩ ⟨p1, p2, p3⟩ => ?_
  simp only [uncurry_apply_pair, alloc.vec.Vec.is_empty, bind_tc_ok, Clone.plan]
  split <;> rename_i c
  · exact (spec_ok _).2 ⟨by simp [hb, p2], h2.congr fun i hi => by rw [hb, (p3 i hi).1, List.isEmpty_iff.1 c]; simp [nats], fun i hi => hb d ▸ (p3 i hi).2⟩
  · exact spec_bind (Polys.lend_vec _) fun ⟨o, bo⟩ ⟨go, hbo⟩ => spec_bind (draw_all W A L hk ek hP hl hw p1 o (go ▸ h2)) fun o' ho =>
      (spec_ok _).2 ⟨by simp [hb, p2], hbo o' ▸ ho.congr fun i hi => hb d ▸ (p3 i hi).1, fun i hi => hb d ▸ (p3 i hi).2⟩
omit X in
theorem group_jobs (hk : Seeded k) (hP : Drawable P) {n} {l : List (Wire × Usize × Usize)} (hw : ∀ t ∈ l, RunOk P n t.1.val t.2.1.val t.2.2.val) {u id g}
    (h : Grouped k P u id l g) {j} (hj : j < g.jobs.val.length) : g.jobs.val[j]!.table.val < g.tables.val.length ∧
      JobOk k 0 g.jobs.val[j]! (phiFactor k (g.slots.val[g.jobs.val[j]!.table.val]!).val) 1 := by
  obtain ⟨⟨t1, t2, t3⟩, p0, p1⟩ := h
  obtain ⟨q0, r', a', q1, -, -, q2, q3, q4, q5, q6, -⟩ := p1 j hj
  obtain ⟨⟨f1, f2, f3, -, f4, -, -, f5, f6⟩, f7, -, f8, f9, f10⟩ := run_facts hP (get_of_all hw q0) q1
  obtain ⟨-, -, s3, -⟩ := swept_of f8 f10 q2
  generalize l[(g.from.val[j]!).val]! = t at *
  generalize (node P t.1.val).ring = ring at *
  obtain ⟨u1, u2, u3⟩ := rowUnits_bounds (degree_of hk.1.valid).1 ring (skipped ring t.2.1.val + t.2.2.val) false
  have u4 := (rowUnits_bounds (degree_of hk.1.valid).1 ring (t.2.1.val - skipped ring t.2.1.val) false).1
  have := Nat.mul_le_mul_right (region P r'.val).start.val (perBlock_bounds u3).2
  have : skipped ring t.2.1.val < 64 := by unfold skipped; split <;> omega
  refine ⟨by omega, q3.ok hk u3 ⟨u2 (by omega), by omega⟩ (by omega) (t3 _ q6).1 (q4 ▸ f7) fun c => by_contra fun d => ?_⟩
  have := q5.1 c
  rw [f9 (by simp [s3 (by omega)]) (by simp [s3 (by omega)]) (by simp [s3 (by omega)])] at this
  exact this
omit X in
theorem group_take (W : Words64) (hk : Seeded k) (ek : k.terms = P.terms) (hP : Drawable P) {e} (he : IsSmall e (degreeOf k.terms)) {n nm}
    (hw : ∀ t ∈ wanted.val, RunOk P n t.1.val t.2.1.val t.2.2.val) {u id g} (h : Grouped k P u id wanted.val g) (D : Slice Drawn) (lD : D.val.length = g.jobs.val.length)
    (hD : ∀ j < g.jobs.val.length, let J := g.jobs.val[j]!; HoldsSums (degreeOf k.terms) J.«class».val (nats J.lens.val)[0]! J.own D.val[j]! (rowsOf k 0 J)
      (fun x => prodOn (members (nats k.sets.val)[x.1]!) (phiFactor k (g.slots.val[J.table.val]!).val) * 1 ^ x.2) (rowUnit aes (useLabel u) k nm[id.val]! 0 J))
    {A : ℕ → Prop} (o : Slice (store.Data × store.Data)) (ho : Filled aes P k nm wanted.val A o.val) :
    Group.take g e P wanted D o ⦃ r => Filled aes P k nm wanted.val (fun i => A i ∨ i ∈ nats g.«from».val) r.val ⦄ := by
  obtain ⟨-, p0, p1⟩ := h
  unfold Group.take Group.take_loop
  refine index_loop _ (fun n (y : Slice (store.Data × store.Data)) => Filled aes P k nm wanted.val (fun i => A i ∨ i ∈ (nats g.from.val).take n) y.val) _ _ _ _
    (by simp) (ho.congr (by simp)) ?_ ?_
  · intro j it it' y hj nx g1
    have hj : j.val < g.jobs.val.length := hj
    obtain ⟨q0, q1⟩ := p1 _ hj
    have := g1.1
    simp only [Group.take_loop.body, nx, bind_tc_ok]
    refine spec_bind (cell_spec g.from j (by omega)) fun i ei => spec_bind (cell_spec g.jobs j hj) fun J eJ => spec_bind (at_slice wanted i (ei ▸ q0))
      fun ⟨w', lane', count'⟩ et => spec_bind (at_slice _ j (by omega)) fun S eS => ?_
    rw [← ei] at q0
    have hr' := get_of_all hw q0
    rw [← ei, ← et, ← eJ] at q1
    rw [← et] at hr'
    refine spec_bind (cell_spec P.nodes w' hr'.1) ?_
    rintro _ rfl
    step as ⟨old, by1, eo, hby⟩
    rw [← getElem!_pos y.val i.val (by omega)] at eo
    have := hD _ hj
    rw [← eJ, ← eS] at this
    have o1 := g1.2 _ q0
    rw [← et, ← eo] at o1
    refine spec_bind (put_spec W hk ek hP he q1 hr' S this old (if c : _ then .inr (o1.1 c) else .inl (by rw [o1.2 c]))) fun p hp =>
      (spec_ok _).2 ⟨_, rfl, by simp [hby, g1.1], fun a ha => ?_⟩
    have hn' : j.val < (nats g.from.val).length := by simp; omega
    rw [hby, Slice.set_val_eq, get_set _ (by omega), List.take_succ_eq_append_getElem hn', ← getElem!_pos _ j.val hn', Gr.nats_at, ← ei]
    by_cases c : a = i.val
    · rw [if_pos c, c, ← et]; exact ⟨fun _ => hp, fun d => absurd (by simp) d⟩
    · simpa only [List.mem_append, List.mem_singleton, c, or_false, if_false] using g1.2 a ha
  · intro it it' y nx g1
    simp only [Group.take_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp; omega)] at g1⟩
theorem group_found (W : Words64) (A : Aes X aes) (hk : Seeded k) (ek : k.terms = P.terms) (hP : Drawable P) {L} (hL : IsLogs (degreeOf k.terms) L)
    (hl : wanted.val.length < cap) (hw : ∀ t ∈ wanted.val, RunOk P names.val.length t.1.val t.2.1.val t.2.2.val) (f : Found)
    (h : Good aes P k (namesOf names) wanted.val f) (first : Usize) (hf : first.val < wanted.val.length) : Found.group f (k, L) P names wanted first
      ⦃ f' => Good aes P k (namesOf names) wanted.val f' ∧ (∀ i < wanted.val.length, f.done.val[i]! = true → f'.done.val[i]! = true) ∧
        ∀ r a, (node P wanted.val[first.val]!.1.val).op = .Drawn r a → f'.done.val[first.val]! = true ⦄ := by
  unfold Found.group
  refine spec_bind (at_slice wanted first hf) fun ⟨w, lane, count⟩ e => ?_
  have hr := get_of_all hw hf
  rw [← e] at hr ⊢
  refine spec_bind (drawn_at P w hr.1) fun o ho => ?_
  rcases o with _ | ⟨r, a⟩
  · exact (spec_ok _).2 ⟨h, fun _ _ => id, fun r a c => absurd c (ho r a)⟩
  obtain ⟨⟨-, -, -, f1, -, f2, -⟩, -⟩ := run_facts hP hr ho
  refine spec_bind (cell_spec P.regions r f1) fun G eG => spec_bind (cell_spec P.regions r f1) fun G' eG' => ?_
  obtain rfl : G = region P r.val := eG
  obtain rfl : G' = region P r.val := eG'
  refine spec_bind (Polys.lend_vec _) fun ⟨s, back⟩ ⟨gs, hb⟩ => spec_bind (group_of W hk.1 ek hP hL _ _ first hl hw hf.le s (gs ▸ h.1) (gs ▸ h.2.2))
    fun ⟨g, d⟩ ⟨hg, p2, p3, p4, p5, p6⟩ => ?_
  obtain ⟨⟨t1, t2, t3⟩, p0, -⟩ := id hg
  rw [gs] at p3 p4
  have fin (o : alloc.vec.Vec (store.Data × store.Data)) (ho' : Filled aes P k (namesOf names) wanted.val
      (fun i => f.done.val[i]! = true ∨ i ∈ nats g.from.val) o.val) : Good aes P k (namesOf names) wanted.val ⟨o, back d⟩ ∧
      (∀ i < wanted.val.length, f.done.val[i]! = true → (back d).val[i]! = true) ∧ ∀ r a, (node P w.val).op = .Drawn r a → (back d).val[first.val]! = true := by
    simp only [Good, hb]
    exact ⟨⟨p2, ho'.congr p3, fun i hi c => (p3 i hi).2 (.inl (h.2.2 i hi c))⟩, fun i hi c => (p3 i hi).2 (.inl c), fun _ _ _ => p5 _ hf le_rfl r a (e ▸ ho) rfl rfl⟩
  simp only [uncurry_apply_pair, alloc.vec.Vec.is_empty, bind_tc_ok]
  split <;> rename_i c
  · exact (spec_ok _).2 (fin _ (h.2.1.congr fun i _ => by simp [List.eq_nil_of_length_eq_zero (l := g.from.val) (by simp [p0, List.isEmpty_iff.1 c]), nats]))
  refine spec_bind (Reader.use_prefix _) fun st hst => spec_bind (at_slice names _ f2) fun rid er => ?_
  rw [show kmacName = text "KMAC" by decide +kernel] at hst
  refine spec_bind (sweeps W X aes A k _ st rid 0#u32 g.tables.deref g.jobs.deref (fun a : ℕ => phiFactor k (g.slots.val[a]!).val) (fun _ => 1) hk hst
    (by rw [deref_val, t1]; omega) (fun a h => ?_) fun j hj => ?_) fun D ⟨lD, hD⟩ => ?_
  · have := (t3 a (by simpa [t1] using h)).2
    rwa [← deref_val g.tables, getElem!_pos g.tables.deref.val a h] at this
  · simp only [deref_val] at hj ⊢
    exact getElem!_pos g.jobs.val j hj ▸ group_jobs hk hP hw hg hj
  simp only [deref_val] at lD hD
  refine spec_bind (small_spec _ hk.1.valid) fun e he => spec_bind (Polys.lend_vec _) fun ⟨o, bo⟩ ⟨go, hbo⟩ => spec_bind (group_take W hk ek hP he hw hg D.deref
    (by rwa [deref_val]) (fun j hj => ?_) o (go ▸ h.2.1)) fun o' ho' => (spec_ok _).2 (fin _ (hbo o' ▸ ho'))
  have := hD j hj (lD ▸ hj)
  rwa [← getElem!_pos g.jobs.val _ hj, ← getElem!_pos D.val _ (lD ▸ hj), ← deref_val D, er, ← name_get _ f2] at this
theorem lanes_spec (W : Words64) (A : Aes X aes) (L : Aligns X) (hk : Seeded k) (ek : k.terms = P.terms) (hP : Drawable P) (hl : wanted.val.length < cap)
    (hw : ∀ t ∈ wanted.val, RunOk P names.val.length t.1.val t.2.1.val t.2.2.val) : firm.probe.lanes k P names wanted
      ⦃ r => Filled aes P k (namesOf names) wanted.val (fun _ => True) r.val ⦄ := by
  have := wanted.property
  unfold firm.probe.lanes
  refine spec_bind (Pₘ := fun f : Found => f.done.val = List.replicate wanted.val.length false ∧
    Filled aes P k (namesOf names) wanted.val (fun _ => False) f.out.val) ?_ fun f ⟨h1, h2⟩ => spec_bind (numbers_found W A L hk.1 ek hP hl hw f h1 h2)
      fun f1 g => spec_bind (Pₘ := fun f : Found => Filled aes P k (namesOf names) wanted.val (fun _ => True) f.out.val) ?_ fun _ h => (spec_ok _).2 h
  · unfold Found.new Found.new_loop
    refine spec_bind (fill_list _ (fun _ d => d = (store.Data.None, store.Data.None)) _ _ rfl ?_ ?_) fun o ho => spec_bind (fromElem_spec _ _ rfl _) fun v hv =>
      (spec_ok _).2 ⟨hv, ho.1, by simpa using ho.2⟩
    · intro i it it' y hi nx l
      have hi : i.val < wanted.val.length := hi
      simp only [Found.new_loop.body, nx, bind_tc_ok]
      step as ⟨y', hy⟩
      exact ⟨_, _, rfl, hy, rfl⟩
    · intro it it' y nx
      simp only [Found.new_loop.body, nx, bind_tc_ok]; rfl
  unfold Found.groups Found.groups_loop
  refine spec_bind (small_spec _ hk.1.valid) fun e he => spec_bind (logs_spec he) fun Lg hL => index_loop _ (fun n (f : Found) =>
    Good aes P k (namesOf names) wanted.val f ∧ ∀ i < n, ∀ r a, (node P wanted.val[i]!.1.val).op = .Drawn r a → f.done.val[i]! = true)
    _ _ _ _ (by simp) ⟨g, by simp⟩ ?_ ?_
  · rintro i it it' f hi nx ⟨g1, g2⟩
    have hi : i.val < wanted.val.length := hi
    simp only [Found.groups_loop.body, nx, bind_tc_ok]
    exact spec_bind (group_found W A hk ek hP hL hl hw f g1 i hi) fun f' ⟨p1, p2, p3⟩ => (spec_ok _).2 ⟨_, rfl, p1, fun j hj r a c =>
      if d : j = i.val then d ▸ p3 r a (d ▸ c) else p2 j (by omega) (g2 j (by omega) r a c)⟩
  · rintro it it' f nx ⟨⟨_, g1, _⟩, g2⟩
    simp only [Found.groups_loop.body, nx, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, g1.1, fun i hi => ?_⟩
    refine ⟨fun _ => if c : _ then (g1.2 i hi).1 c else ?_, fun d => absurd trivial d⟩
    obtain ⟨e1, e2⟩ := not_drawn (aes := aes) (k := k) (nm := namesOf names) fun r a d => c (g2 i hi r a d)
    rw [IsRun, (g1.2 i hi).2 c, e1, e2]
    exact ⟨trivial, trivial⟩

end Refine.SeedEngineFirm.Proof.Pass
