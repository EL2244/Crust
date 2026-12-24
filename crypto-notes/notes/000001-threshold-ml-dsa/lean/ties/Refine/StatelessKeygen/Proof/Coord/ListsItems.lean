import Refine.StatelessKeygen.Proof.Coord.Goes
import Refine.StatelessKeygen.Proof.Coord.Reads1
import Refine.StatelessKeygen.Proof.Coord.Reads2
import Refine.StatelessKeygen.Proof.Coord.Reads3
import Refine.StatelessKeygen.Proof.SeedsMake
/-! # Items, hellos and deals at the coordinator -/
noncomputable section
namespace Refine.StatelessKeygen.Coord
open Aeneas Aeneas.Std Result ControlFlow Common Rust Classical nunatak_stateless keygen.coordinator Aeneas.Std.WP
open Refine.Stateless (Words64)

abbrev Deal := keygen.seeds.Header × keygen.seeds.Item
def GoodDeal (x : Deal) : Prop := (toHeader x.1).Fits ∧ (toItem x.2).Fits
def Cell (B : ℕ) (v : alloc.vec.Vec Deal) : Prop := v.val.length ≤ B ∧ ∀ x ∈ v.val, GoodDeal x
abbrev Items := Std.Array (Std.Array (alloc.vec.Vec Deal) 4#usize) 4#usize
def Grid (B : ℕ) (g : Items) : Prop := ∀ a ∈ g.val, ∀ v ∈ a.val, Cell B v
theorem all_at {α : Type} {l : List α} {P : α → Prop} (h : ∀ x ∈ l, P x) {i : ℕ} {hi : i < l.length} {x : α} (e : x = l[i]) :
    P x := e ▸ h _ (List.getElem_mem hi)
theorem Grid.mono {B B' g} (h : Grid B g) (hB : B ≤ B') : Grid B' g := fun a ha v hv => ⟨(h a ha v hv).1.trans hB, (h a ha v hv).2⟩
/-- The writes by which the translated code sets cell (i, j). -/
theorem set_cell {B : ℕ} {β : Type} {g : Items} (h : Grid B g) (i j : Usize) (hi : i.val < 4) (hj : j.val < 4) {v} (hv : Cell B v)
    (f : Std.Array (alloc.vec.Vec Deal) 4#usize → (Std.Array (alloc.vec.Vec Deal) 4#usize → Items) → Result β) {post : β → Prop}
    (hf : ∀ (a) (back : _ → Items), Grid B (back a) → f a back ⦃ post ⦄) :
    (do let (a1, back) ← Array.index_mut_usize g i
        let (v1, back1) ← Array.index_mut_usize a1 j
        let (a4, back2) ← Array.index_mut_usize (back (back1 v1)) i
        let a5 ← Array.update a4 j v
        f a5 back2) ⦃ post ⦄ := by
  step as ⟨a1, back, e1, eb⟩
  have r1 := all_at h e1
  step as ⟨v1, back1, ev, eb1⟩
  have g3 : Grid B (back (back1 v1)) := by rw [eb, eb1]; exact all_set h (all_set r1 (all_at r1 ev) j) i
  step as ⟨a4, back2, e4, eb2⟩
  step as ⟨a5, e5⟩
  exact hf _ _ (by rw [eb2, e5]; exact all_set g3 (all_set (all_at g3 e4) hv j) i)
theorem cell_eq {B : ℕ} {g : Items} (h : Grid B g) (i j : Usize) (hi : i.val < 4) (hj : j.val < 4) :
    ∃ a v, g.index_usize i = ok a ∧ a.index_usize j = ok v ∧ Cell B v := by
  obtain ⟨a, ea, ha⟩ := spec_imp_exists (Array.index_usize_spec g i (by simpa using hi))
  obtain ⟨v, ev, hv⟩ := spec_imp_exists (Array.index_usize_spec a j (by simpa using hj))
  exact ⟨a, v, ea, ev, all_at (all_at h ha) hv⟩
theorem vec_eq {T : Type} (v : alloc.vec.Vec T) (k : Usize) (h : k.val < v.len.val) :
    ∃ z ∈ v.val, alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v k = ok z := by
  have : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v k ⦃ z => z ∈ v.val ⦄ := by
    step as ⟨z, e⟩
    exact e ▸ List.getElem_mem _
  obtain ⟨z, e, m⟩ := spec_imp_exists this
  exact ⟨z, m, e⟩
theorem builtin_copy {T : Type} (x : T) : (BuiltinClone T).clone x = ok x := rfl
/-- The turn of keep_loop that appends x. -/
theorem kept {T β : Type} {P : T → Prop} {x : T} (hx : P x) (o : alloc.vec.Vec T) {n i : Usize} (ho : o.val.length ≤ i.val)
    (hi : i.val < n.val) (it' : Span) : (do let o' ← o.push x; ok (cont (it', o') : ControlFlow _ β)) ⦃ r =>
      r = cont (it', o) ∨ ∃ x o', P x ∧ o'.val = o.val ++ [x] ∧ r = cont (it', o') ⦄ := by
  step as ⟨o', e⟩
  exact .inr ⟨x, o', hx, e, rfl⟩
theorem len_le {T : Type} {v : alloc.vec.Vec T} {n B : ℕ} (h : n ≤ v.len.val) (hv : v.val.length ≤ B) : n ≤ B :=
  h.trans (by simpa using hv)
theorem either {α : Type} {p : Prop} {inst : Decidable p} {a b : Result α} {post : α → Prop} (ha : p → a ⦃ post ⦄)
    (hb : ¬ p → b ⦃ post ⦄) : (@ite _ p inst a b) ⦃ post ⦄ := by
  split
  exacts [ha ‹_›, hb ‹_›]

variable [Outside] {C : Calls} (law : Laws C) (w : Words64) {B : ℕ} {S : keygen.seeds.Certificate → Prop} {c : Coordinator}
include law w

theorem keep_all_given_spec (h : Shape B c) (hB : B + 12 < 2 ^ 32) (j : Usize) (g : Slice keygen.wire.Given) (hj : j.val < 4)
    (hg : GoodGiven g.val) : ending.Coordinator.keep_all_given c j g ⦃ c' =>
      c' = { c with ending := { c.ending with given := c'.ending.given } } ∧ Shape (B + 12) c' ⦄ := by
  unfold ending.Coordinator.keep_all_given ending.Coordinator.keep_all_given_loop
  have hl : g.len.val ≤ 12 := by have := hg.1; scalar_tac
  refine spec_mono (index_loop _ (fun k x => x = { c with ending := { c.ending with given := x.ending.given } } ∧
    GivenUpTo (B + k) x) (fun x => x = { c with ending := { c.ending with given := x.ending.given } } ∧
    GivenUpTo (B + 12) x) _ _ c (by simp) ⟨rfl, h.ending.given⟩ ?_ ?_) fun x e => ⟨e.1, h.given (by omega) e.1 e.2⟩
  · rintro i it it' x hi e ⟨hx, gx⟩
    have same : ∃ s', (cont (it', x) : ControlFlow _ Coordinator) = cont (it', s') ∧
        s' = { c with ending := { c.ending with given := s'.ending.given } } ∧ GivenUpTo (B + (i.val + 1)) s' :=
      ⟨x, rfl, hx, gx.1.trans (by omega), gx.2⟩
    simp only [ending.Coordinator.keep_all_given_loop.body, e, bind_tc_ok]
    step as ⟨y, ey⟩
    have fy := all_at hg.2 ey
    step as ⟨b⟩
    split
    · step as ⟨y1, ey1⟩
      have : y1.to.val < 4 := (all_at hg.2 ey1).2.1
      step as ⟨b1⟩
      split
      · exact (spec_ok _).2 same
      · step as ⟨y2, ey2⟩
        simp only [given_copy, bind_tc_ok]
        step with keep_given_spec x y2 gx (by omega) (all_at hg.2 ey2) as ⟨x', e1, g1⟩
        exact ⟨x', rfl, by rw [e1, hx], g1⟩
    · exact (spec_ok _).2 same
  · rintro it it' x e ⟨hx, gx⟩
    simp only [ending.Coordinator.keep_all_given_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨x, rfl, hx, gx.1.trans (by omega), gx.2⟩
theorem keep_item_spec (h : Shape B c) (hB : B + 1 < 2 ^ 32) (x y) (hx : (toHeader x).Fits) (hy : (toItem y).Fits) :
    lists.Coordinator.keep_item c x y ⦃ c' => Shape (B + 1) c' ∧ c' = { c with
      dealt := { c.dealt with items := c'.dealt.items, fresh := c'.dealt.fresh, unseen := c'.dealt.unseen },
      chosen := { c.chosen with missing := c'.chosen.missing } } ⦄ := by
  have big := usize_big
  have hi : x.from.val < 4 := hx.1
  have hj : y.to.val < 4 := hy.1
  have g : Grid B c.dealt.items := h.dealt.items
  unfold lists.Coordinator.keep_item lists.Coordinator.keep_item_loop
  step as ⟨listed⟩
  obtain ⟨a, v, ea, ev, cv⟩ := cell_eq g _ _ hi hj
  simp only [ea, ev, bind_tc_ok]
  refine spec_bind (index_loop _ (fun k s => s.1.val.length ≤ k ∧ ∀ z ∈ s.1.val, GoodDeal z) (fun s => Cell B s.1) _ v.len _
    (by simp) (by simp) ?_ ?_) ?_
  · rintro i it it' ⟨o, t⟩ hi e ⟨h1, h2⟩
    dsimp only at h1 h2
    obtain ⟨z, mz, ez⟩ := vec_eq v i hi
    simp only [lists.Coordinator.keep_item_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, ea, ev, ez, builtin_copy]
    obtain ⟨old, z2⟩ := z
    simp only [Std.uncurry_apply_pair]
    step as ⟨b4⟩
    step as ⟨stands⟩
    have push (t : Bool) : (do let k ← o.push (old, z2); ok (cont (it', k, t) : ControlFlow _ (alloc.vec.Vec Deal × Bool))) ⦃ r =>
        ∃ s', r = cont (it', s') ∧ s'.1.val.length ≤ i.val + 1 ∧ ∀ z ∈ s'.1.val, GoodDeal z ⦄ := by
      step as ⟨k, ek⟩
      refine ⟨_, rfl, by simp [ek, h1], ?_⟩
      simp only [ek, List.mem_append, List.mem_singleton]; rintro z (m | rfl); exacts [h2 z m, cv.2 _ mz]
    cases t <;> simp only [if_true, if_false, Bool.false_eq_true, bind_tc_ok] <;> split_ifs <;>
      first | exact push _ | exact (spec_ok _).2 ⟨_, rfl, by dsimp only; omega, h2⟩
  · rintro it it' ⟨o, t⟩ e ⟨h1, h2⟩
    simp only [lists.Coordinator.keep_item_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1.trans (by have := cv.1; scalar_tac), h2⟩
  · rintro ⟨keep, take⟩ ck
    simp only [Std.uncurry_apply_pair]
    dsimp only at ck
    split
    · simp only [header_copy, item_copy, bind_tc_ok]
      have := ck.1
      step as ⟨keep1, ek⟩
      have c1 : Cell (B + 1) keep1 := ⟨by simp [ek]; omega, by
        simp only [ek, List.mem_append, List.mem_singleton]; rintro z (m | rfl); exacts [ck.2 z m, ⟨hx, hy⟩]⟩
      step as ⟨_⟩
      refine set_cell (g.mono (Nat.le_succ B)) _ _ hi hj c1 _ fun a5 back2 g9 => ?_
      have h' := h.mono (Nat.le_succ B)
      step as ⟨a6, e6⟩
      step as ⟨a7, back3, e7, eb3⟩
      step as ⟨a8, e8⟩
      refine spec_bind (still_missing_spec (B := B) _ _ hj (by exact h.chosen)) fun b _ => ?_
      step as ⟨a11, e11⟩
      exact { h' with dealt := { h'.dealt with items := g9 }, chosen := { h'.chosen with } }
    · exact (spec_ok _).2 ⟨h.mono (by omega), rfl⟩
theorem thin_items_spec (h : Shape B c) (hB : B < 2 ^ 32) (i j : Usize) (hi : i.val < 4) (hj : j.val < 4) :
    lists.Coordinator.thin_items c i j ⦃ c' => Shape B c' ∧ c' = { c with dealt := { c.dealt with items := c'.dealt.items } } ⦄ := by
  have g : Grid B c.dealt.items := h.dealt.items
  obtain ⟨a, v, ea, ev, cv⟩ := cell_eq g _ _ hi hj
  unfold lists.Coordinator.thin_items lists.Coordinator.thin_items_loop0 lists.Coordinator.thin_items_loop1
  simp only [ea, ev, bind_tc_ok]
  refine spec_bind (index_loop _ (fun _ _ => True) (fun _ => True) _ v.len _ (by simp) trivial ?_ ?_) fun top _ => ?_
  · intro k it it' t hk e _
    obtain ⟨⟨z1, z2⟩, mz, ez⟩ := vec_eq v k hk
    simp only [lists.Coordinator.thin_items_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, ea, ev, ez]
    rcases t with _ | ⟨t1, t2⟩ <;> simp only [bind_tc_ok, Std.uncurry_apply_pair] <;> step*
  · intro it it' t e _
    simp [lists.Coordinator.thin_items_loop0.body, e]
  refine spec_bind (keep_loop _ GoodDeal id v.len ?_ ?_) ?_
  · intro k it it' o hk e ho
    obtain ⟨⟨z1, z2⟩, mz, ez⟩ := vec_eq v k hk
    simp only [lists.Coordinator.thin_items_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, ea, ev, ez, builtin_copy]
    step as ⟨b⟩
    split
    · exact kept (cv.2 _ mz) o ho hk it'
    · have : ∃ b, core.option.Option.Insts.CoreCmpPartialEqOption.eq
          (Pair.Insts.CoreCmpPartialEqPair core.cmp.PartialEqUsize core.cmp.PartialEqU8) top (some (k, z1.draw)) = ok b := by
        rcases top with _ | ⟨t1, t2⟩
        · exact ⟨_, rfl⟩
        · by_cases h1 : t1 = k <;>
            simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq, Pair.Insts.CoreCmpPartialEqPair.eq, h1, -ok.injEq]
      obtain ⟨b5, e5⟩ := this
      simp only [e5, bind_tc_ok]
      split
      · exact kept (cv.2 _ mz) o ho hk it'
      · exact (spec_ok _).2 (.inl rfl)
  · intro it it' o e
    simp [lists.Coordinator.thin_items_loop1.body, e]
  · rintro o ⟨o', eo, ho, po⟩
    obtain rfl : o = o' := eo
    step as ⟨_⟩
    refine set_cell g _ _ hi hj (v := o) ⟨len_le ho cv.1, po⟩ _ fun a5 back2 g9 => ?_
    exact (spec_ok _).2 ⟨{ h with dealt := { h.dealt with items := g9 } }, rfl⟩
theorem forget_hello_spec (h : Shape B c) (hB : B + 1 < 2 ^ 32) (j : Usize) (hj : j.val < 4) :
    lists.Coordinator.forget_hello c j ⦃ c' => Shape (B + 1) c' ∧ Once S c c' ∧ Quiet c c' ⦄ := by
  have big := usize_big
  unfold lists.Coordinator.forget_hello lists.Coordinator.forget_hello_loop0
  step with drop_given_spec c j h.ending.given as ⟨x, ex, gx⟩
  have hx : Shape B x := h.given le_rfl ex gx
  have ox : Once S c x := by rw [ex]; exact Once.of_eq rfl rfl rfl rfl rfl
  have qx : Quiet c x := by rw [ex]; exact ⟨rfl, rfl⟩
  have h' := hx.mono (Nat.le_succ B)
  step as ⟨i, ei⟩
  have := all_at hx.dealt.version ei
  step as ⟨i1, ei1⟩
  step as ⟨a, ea⟩
  step as ⟨o, back, eo, eb⟩
  step as ⟨a2, ea2⟩
  step as ⟨_⟩
  step as ⟨v, back1, ev, eb1⟩
  step as ⟨a4, ea4⟩
  step as ⟨a5, ea5⟩
  step as ⟨a6, ea6⟩
  refine spec_bind (index_loop _ (fun _ (s : Items × _) => Grid B s.1) (fun (s : Items × _) => Grid B s.1) _ _ _ (by simp [parties]) (by exact hx.dealt.items) ?_ ?_) ?_
  · rintro k it it' ⟨g, f⟩ hk e (hg : Grid B g)
    rw [parties] at hk
    simp only [lists.Coordinator.forget_hello_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨_, _⟩
    step as ⟨_⟩
    refine set_cell hg _ _ hk hj (v := .new _) ⟨by simp, by simp⟩ _ fun a36 back2 g39 => ?_
    step as ⟨a37, back3, e37, eb3⟩
    step as ⟨a38, e38⟩
    obtain ⟨a40, v7, e40, e7, cv⟩ := cell_eq g39 _ _ hj hk
    simp only [e40, e7, bind_tc_ok, lists.Coordinator.forget_hello_loop0_loop0]
    refine spec_bind (keep_loop _ GoodDeal id v7.len ?_ ?_) ?_
    · intro m it it' o hm e ho
      obtain ⟨⟨z1, z2⟩, mz, ez⟩ := vec_eq v7 m hm
      simp only [lists.Coordinator.forget_hello_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, e40, e7, ez, builtin_copy]
      step as ⟨b⟩
      split
      · exact kept (cv.2 _ mz) o ho hm it'
      · exact (spec_ok _).2 (.inl rfl)
    · intro it it' o e
      simp [lists.Coordinator.forget_hello_loop0_loop0.body, e]
    · rintro o ⟨o', eo, ho, po⟩
      obtain rfl : o = o' := eo
      step as ⟨_⟩
      refine set_cell g39 _ _ hj hk (v := o) ⟨len_le ho cv.1, po⟩ _ fun a46 back6 g47 => ?_
      exact (spec_ok _).2 ⟨_, rfl, g47⟩
  · rintro it it' ⟨g, f⟩ e hg
    simp only [lists.Coordinator.forget_hello_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hg⟩
  rintro ⟨g, f⟩ (hg : Grid B g)
  simp only [Std.uncurry_apply_pair]
  refine (spec_ok _).2 ⟨{ h' with
    dealt := ⟨h'.dealt.hellos, ?_, ?_, hg.mono (Nat.le_succ B)⟩, chosen := { h'.chosen with forwards := ?_ } },
    ox.trans (Once.of_eq rfl rfl rfl rfl rfl), qx⟩
  · rw [eb]; exact all_set h'.dealt.headers (by simp) j
  · rw [ea]; exact all_set h'.dealt.version (by omega) j
  · rw [ea4, eb1]; exact all_set (all_set h'.chosen.forwards (all_at h'.chosen.forwards ev) j) (by simp) j
theorem take_hello_quiet (h : Shape B c) (hB : B + 1 < 2 ^ 32) (j : Usize) (x) (hj : j.val < 4) (hx : (toHello x).Fits) :
    lists.Coordinator.take_hello c j x ⦃ _ c' => Shape (B + 1) c' ∧ Once S c c' ∧ Quiet c c' ⦄ := by
  have big := usize_big
  have same : Shape (B + 1) c ∧ Once S c c ∧ Quiet c c := ⟨h.mono (by omega), Once.refl _ _, rfl, rfl⟩
  have count (d : Dealt) : lists.Coordinator.take_hello_loop ⟨0#usize, params.PARTIES⟩ d 0#usize ⦃ d1 _ => d1 = d ⦄ := by
    unfold lists.Coordinator.take_hello_loop
    refine index_loop _ (fun k n => n.val ≤ k) _ _ _ _ (by simp [parties]) (by simp) ?_ ?_
    · intro k it it' n hk e hn
      rw [parties] at hk
      simp only [lists.Coordinator.take_hello_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      step as ⟨o, _⟩
      refine either (fun _ => ?_) fun _ => ?_
      · step as ⟨m, em⟩
        exact ⟨_, rfl, by omega⟩
      · exact (spec_ok _).2 ⟨_, rfl, by omega⟩
    · intro it it' n e hn
      simp [lists.Coordinator.take_hello_loop.body, e]
  have opens (b : Bool) (n : Usize) : (if b = true then ok true else do
      let i1 ← params.PARTIES - keygen.seeds.FAULTS; ok (decide (n ≥ i1)) : Result Bool) ⦃ _ => True ⦄ := by
    rw [parties_eq, faults]; step*
  unfold lists.Coordinator.take_hello
  split
  · exact (spec_ok _).2 same
  refine spec_bind (hello_valid_spec (E := ⟨C, _, _⟩) law _ _ _ rfl rfl hx) fun b _ => ?_
  split
  swap
  · exact (spec_ok _).2 same
  step as ⟨o, eo⟩
  refine spec_bind (Pₘ := fun _ => True) (by cases o <;> simp) ?_
  rintro ⟨newer, sm⟩ -
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (Pₘ := fun _ => True) (by cases newer <;> cases sm <;> simp only [if_true, if_false, Bool.false_eq_true] <;> step*) ?_
  rintro ⟨sm1, b1⟩ -
  simp only [Std.uncurry_apply_pair]
  step as ⟨_, back, _, eb⟩
  cases newer
  · simp only [if_false, Bool.false_eq_true]
    step as ⟨_⟩
    step with count as ⟨d1, n, e1⟩
    step with opens as ⟨b5⟩
    rw [e1]
    exact ⟨{ same.1 with dealt := { same.1.dealt with } }, Once.of_eq rfl rfl rfl rfl rfl, rfl, rfl⟩
  · simp only [if_true, bind_assoc_eq]
    step as ⟨_⟩
    step as ⟨y, eo1, eb1⟩
    obtain ⟨o1, back1⟩ := y
    simp only [Std.uncurry_apply_pair, bind_assoc_eq]
    dsimp only at eo1 eb1
    step as ⟨a18, e18⟩
    have hh : ∀ y ∈ a18.val, ∀ g ∈ y, (toHello g).Fits := by
      rw [e18, eb1]; exact all_set (all_set h.dealt.hellos (all_at h.dealt.hellos eo1) j) (by rintro _ ⟨⟩; exact hx) j
    refine spec_bind (forget_hello_spec (S := S) law w (B := B) ?_ hB j hj) ?_
    · exact { h with dealt := { h.dealt with hellos := hh } }
    rintro x1 ⟨h1, o1, q1⟩
    step with count as ⟨d1, n, e1⟩
    step with opens as ⟨b5⟩
    rw [e1]
    exact ⟨{ h1 with dealt := { h1.dealt with } },
      ((Once.of_eq rfl rfl rfl rfl rfl).trans o1).trans (Once.of_eq rfl rfl rfl rfl rfl), q1⟩
theorem take_hello_spec (h : Shape B c) (hB : B + 1 < 2 ^ 32) (j : Usize) (x) (hj : j.val < 4) (hx : (toHello x).Fits) :
    lists.Coordinator.take_hello c j x ⦃ _ c' => Shape (B + 1) c' ∧ Once S c c' ⦄ :=
  spec_mono (take_hello_quiet law w h hB j x hj hx) fun _ g => ⟨g.1, g.2.1⟩
theorem take_deal_spec (h : Shape B c) (hB : B + 3 < 2 ^ 32) (i : Usize) (d : keygen.seeds.Dealing) (hi : i.val < 4)
    (hd : GoodReply (.Deal d)) : lists.Coordinator.take_deal c i d ⦃ _ c' => Shape (B + 3) c' ∧ Once S c c' ⦄ := by
  unfold lists.Coordinator.take_deal lists.Coordinator.take_deal_loop0 lists.Coordinator.take_deal_loop1
  obtain ⟨fh, hn, fi⟩ := hd
  split
  · exact (spec_ok _).2 ⟨h.mono (by omega), Once.refl _ _⟩
  refine spec_bind (header_valid_spec (E := ⟨C, _, _⟩) law _ _ _ rfl rfl) fun b _ => ?_
  split
  swap
  · exact (spec_ok _).2 ⟨h.mono (by omega), Once.refl _ _⟩
  have hl : d.items.len.val ≤ 3 := by scalar_tac
  refine spec_bind (spec_mono (party_loop (B := B) (c := c) 1 (fun D x => Shape D x ∧ Once S c x) _ d.items.len ⟨h, Once.refl _ _⟩ ?_ ?_)
    fun x (e : Shape _ x ∧ _) => (⟨e.1.mono (by omega), e.2⟩ : Shape (B + 3) x ∧ Once S c x)) ?_
  · rintro k it it' x D hk e hD ⟨hx, ox⟩
    obtain ⟨y, my, ey⟩ := vec_eq d.items k hk
    simp only [lists.Coordinator.take_deal_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, ey]
    refine spec_bind (item_fits_spec law x d.header y fh.1 (fi y my) hx.dealt) fun b _ => ?_
    split
    · refine spec_bind (keep_item_spec law w hx (by omega) d.header y fh (fi y my)) fun x' ⟨h1, e1⟩ => ?_
      exact (spec_ok _).2 ⟨_, rfl, h1, ox.trans (by rw [e1]; exact Once.of_eq rfl rfl rfl rfl rfl)⟩
    · exact (spec_ok _).2 ⟨_, rfl, hx.mono (by omega), ox⟩
  · intro it it' x e
    simp [lists.Coordinator.take_deal_loop0.body, e]
  rintro x ⟨hx, ox⟩
  refine spec_bind (index_loop _ (fun _ y => y = { x.dealt with served := y.served }) (fun y => y = { x.dealt with served := y.served })
    _ x.shown.len _ (by simp) rfl ?_ ?_) fun d1 e1 => ?_
  · intro k it it' y hk e hy
    obtain ⟨g, mg, eg⟩ := vec_eq x.shown k hk
    have : g.from.val < 4 := (hx.shown.2 g mg).1
    simp only [lists.Coordinator.take_deal_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, eg]
    step*
  · intro it it' y e hy
    simp only [lists.Coordinator.take_deal_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hy⟩
  step as ⟨_⟩
  step as ⟨o, back, eo, eb⟩
  step as ⟨a1, ea⟩
  have hh : ∀ y ∈ d1.headers.val, ∀ g ∈ y, (toHeader g).Fits := by rw [e1]; exact hx.dealt.headers
  have : ∀ y ∈ a1.val, ∀ g ∈ y, (toHeader g).Fits := by
    rw [ea, eb]; exact all_set (all_set hh (all_at hh eo) i) (by rintro _ ⟨⟩; exact fh) i
  rw [e1]
  exact ⟨{ hx with dealt := { hx.dealt with headers := this } }, ox.trans (Once.of_eq rfl rfl rfl rfl rfl)⟩

end Refine.StatelessKeygen.Coord
