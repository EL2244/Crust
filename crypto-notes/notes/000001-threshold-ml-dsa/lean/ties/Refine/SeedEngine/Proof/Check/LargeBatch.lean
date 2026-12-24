import Refine.SeedEngine.Proof.Check.LargeRows
/-! # The claim over the large prime from the rows -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngine.Batch.Check.Proof.Big
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof (inverse_eq)
open Refine.SeedEngine.Large
open seed_engine.program hiding Ring Unit
open Finset hiding fold
open Refine.Mldsa (Gives read)

variable {P : Plan} {s : store.Store} {x : Mem} {f : Folds} {w : List Large.Six}

theorem levelsLarge (W : Words64) : LevelLaws checkLarge Red6 Large.elSix large.Six.Insts.Seed_engineCheckBig where
  whole := wholeLarge W
  pairs := rfl
  pack := ⟨⟨_, rfl, by simp [large.Six.Insts.Seed_engineCheckBig.PACK, checkLarge]⟩, by decide, by decide, nofun⟩
  cross _ _ _ _ _ _ h := absurd rfl h.grouping
  fold _ _ _ _ _ _ h := absurd rfl h.grouping
  second _ _ _ _ _ _ h := absurd rfl h.grouping

/-- All lines lie in slot 0. -/
theorem slot_zero (hf : FoldsOk checkLarge P f) {k : ℕ} (hk : k < f.small.val.length) : ∃ a, (line P (order f)[k]!).slot = some a ∧ a.val = 0 := by
  have r : (line P (order f)[k]!).ring = .Large := (small_at hf hk).2
  have o := (hf.lines _ (order_mem (k := k) (by rw [order_length]; omega))).2.2
  unfold RowOk at o
  split at o
  · next a e => exact ⟨a, e, o.2.1 (.inr (.inr r))⟩
  · exact nomatch r.symm.trans o.1
theorem no_dot (hf : FoldsOk checkLarge P f) {k : ℕ} (hk : k < f.small.val.length) : (line P (order f)[k]!).dot = none :=
  Option.eq_none_iff_forall_not_mem.2 fun d m => by
    have := ((hf.lines _ (order_mem (k := k) (by rw [order_length]; omega))).1 d m).2.1.1
    rw [show (line P (order f)[k]!).ring = .Large from (small_at hf hk).2] at this
    rcases this with e | e <;> cases e
theorem small_large (hf : FoldsOk checkLarge P f) (ht : RowsThere P f x) {k : ℕ} (hk : k < f.small.val.length) :
    Small checkLarge P x (line P (order f)[k]!) := by
  have m := order_mem (f := f) (k := k) (by rw [order_length]; omega)
  have r : (line P (order f)[k]!).ring = checkLarge.small := (small_at hf hk).2
  have o := (hf.lines _ m).2.2
  obtain ⟨t1, t2, t3⟩ := ht.1 _ m
  obtain ⟨a, e, -⟩ := slot_zero hf hk
  have lt := (List.le_sum_of_mem (List.mem_map_of_mem (f := fun i => (line P i).count.val * ((line P i).form.products.val.length + 1) +
    starLanes P i + joined P i) m)).trans_lt hf.size
  rw [RowOk, e] at o
  obtain ⟨-, -, o2, o3, o4⟩ := o
  exact ⟨r, by rw [Nat.mul_succ] at lt; omega, ⟨r ▸ o2, fun w h => t1 w (List.mem_append_left _ h)⟩, fun a h => ⟨r ▸ o3 a h, t2 a h⟩,
    fun a h => ⟨r ▸ o4 a h, t3 a h⟩, fun w h => t1 w (List.mem_append_right _ h)⟩
/-- The weighted rows of a line, or their linear parts. -/
def rowsOf (x : Mem) (products : Bool) (l : Line × List Large.Six) : Large.Six :=
  ∑ i ∈ range l.1.count.val, rowWeight checkLarge l i * if products then row checkLarge x l.1 i else plain checkLarge x l.1 i
theorem linear_eq (hf : FoldsOk checkLarge P f) : (smalls checkLarge P f w).map (linearIn checkLarge x 0) =
    (smalls checkLarge P f w).map (rowsOf x false) := List.map_congr_left fun l hl => by
  obtain ⟨k, hk, e⟩ := mem_smalls hl
  obtain ⟨a, ea, z⟩ := slot_zero hf hk
  rw [← e] at ea
  simp [linearIn, rowsOf, ea, z]
theorem weighs_whole (hf : FoldsOk checkLarge P f) (hs : Stands P s x) (ht : RowsThere P f x) : WeighsWhole checkLarge P f x := fun w => by
  have z : ∀ (l : List (Wire × Place)) (g : Wire × Place → Large.Six), dot (l.map g) (l.map fun _ => 0) = 0 := fun l g => by
    rw [dot_getD _ _ le_rfl]
    refine sum_eq_zero fun k _ => ?_
    rw [show (l.map fun _ => (0 : Large.Six)).getD k 0 = 0 by rw [List.getD_eq_getElem?_getD, List.getElem?_map]; cases l[k]? <;> rfl, mul_zero]
  have len : ∀ l, (lefts checkLarge x.points l ++ starLefts checkLarge x.points l).length =
      (rights checkLarge x.points l ++ starRights checkLarge x.points l).length := fun l => by
    rw [List.length_append, List.length_append, lefts_length, rights_length, stars_length]
  rw [error_eq _ (by simp [wholeClaim])]
  simp only [wholeClaim]
  rw [dot_append (by simp only [List.length_flatMap, len]), z, add_zero, dot_flatMap _ _ _ len, linear_eq hf, sub_neg_eq_add,
    show dot ([] : List Large.Six) [] = 0 from rfl, zero_add, ← List.sum_map_add]
  refine congrArg _ (List.map_congr_left fun l hl => ?_)
  obtain ⟨k, hk, e⟩ := mem_smalls hl
  have h := (small_large hf ht hk)
  rw [← e] at h
  have := dot_small (x := x) (l := l) (by decide) h.ring fun p hp => by
    have i := h.form.1.2.2 _ (formWires_mem hp).1
    have v := hs.point i.1
    rw [i.2.1, i.2.2] at v
    exact (lanesLarge _ _ _ _ _ v).1
  rw [dot_append (by rw [lefts_length, rights_length]), dot_star ringsLarge lanesLarge hs h, add_right_comm,
    show rowsOf x false l = rowSum checkLarge x false l by simp [rowsOf, rowSum], this, rowSum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by simp only [row, productsAt, if_true]; ring

/-- The entries of the first k lines. -/
def entriesIn (P : Plan) (f : Folds) (k : ℕ) : ℕ := ((List.range k).map fun k => cost checkLarge P (order f)[k]! + starLanes P (order f)[k]!).sum
theorem entriesIn_succ (k : ℕ) : entriesIn P f (k + 1) = entriesIn P f k + (cost checkLarge P (order f)[k]! + starLanes P (order f)[k]!) := by
  rw [entriesIn, List.range_succ, List.map_append, List.sum_append]; simp [entriesIn]
theorem singles_large (hf : FoldsOk checkLarge P f) (h : f.whole.val = []) : singles checkLarge P f = entriesIn P f f.small.val.length := by
  have z : ((nats f.small.val).map (joined P)).sum = 0 := by
    rw [← small_map, List.map_map]
    exact List.sum_eq_zero fun y hy => by obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hy; rw [Function.comp, joined, no_dot hf (List.mem_range.1 hk)]; rfl
  rw [singles, z, if_pos (show checkLarge.small = .Large from rfl), products_eq, h, entriesIn, List.sum_map_add, ← small_map, List.map_map, Nat.add_comm]; simp [nats, Function.comp_def]
theorem cost_eq (hf : FoldsOk checkLarge P f) {k : ℕ} (hk : k < f.small.val.length) : takes checkLarge P (order f)[k]! =
    (line P (order f)[k]!).count.val := by rw [takes, no_dot hf hk, Option.elim_none, if_pos (small_at hf hk).2]; exact upto_one _
theorem ends_whole (hf : FoldsOk checkLarge P f) (h : f.whole.val = []) : EndsWhole checkLarge P f := fun h0 x t i j σ hx e0 step => by
  refine ends_from (by decide) hf h0 ?_ step
  obtain ⟨⟨w, j'⟩, -, e⟩ := Option.map_eq_some_iff.1 e0
  rw [← (Prod.mk.inj e).1, singles_large hf h]
  have last : f.last.toList.length = 1 := by
    have := hf.last
    split at this
    · exact absurd this h0
    · next e => simp [e]
  refine fun now => ⟨by simp [wholeClaim, groups, checkLarge], ?_⟩
  simp only [wholeClaim, List.length_append, List.length_map, last, List.length_flatMap, lefts_length, smalls, List.map_map, entriesIn]
  refine congrArg (· + 1) (congrArg _ (List.map_congr_left fun k hk => ?_))
  have hk := List.mem_range.1 hk
  have := hx (order f)[k]! (by rw [order_small hk]; exact List.mem_map_of_mem (List.getElem_mem hk))
  simp only [Function.comp, stars_length, starRights, starLanes, weighed, cost, cost_eq hf hk, width_eq (small_at hf hk).2]
  cases c : (line P (order f)[k]!).form.star with
  | none => rfl
  | some a => simpa using this a c

theorem lefts_take {L : Line} (r : L.ring = .Large) (w : List Large.Six) :
    lefts checkLarge x.points (L, w.take L.count.val) ++ starLefts checkLarge x.points (L, w.take L.count.val) =
      lefts checkLarge x.points (L, w) ++ starLefts checkLarge x.points (L, w) := by
  simp only [lefts, starLefts, width_eq r, weight_at r]
  refine congrArg₂ _ (List.flatMap_congr fun p _ => List.map_congr_left fun i hi => ?_)
    (List.flatMap_congr fun p _ => List.map_congr_left fun b _ => sum_congr rfl fun i hi => ?_)
  · rw [getD_take, if_pos (List.mem_range.1 hi)]
  · rw [getD_take, if_pos (mem_range.1 hi)]
theorem entries_spec (W : Words64) (hf : FoldsOk checkLarge P f) (ft : All.Fits checkLarge P f) (h : f.whole.val = []) (ht : RowsThere P f x) {k : ℕ}
    (hk : k < f.small.val.length) : check.large.entries P (line P (order f)[k]!) ⦃ r =>
      r.val = cost checkLarge P (order f)[k]! + starLanes P (order f)[k]! ⦄ := by
  have um := umax W
  have hc := cap_eq
  have cs := costs_lt ft (by decide)
  have n2 : entriesIn P f (k + 1) ≤ entriesIn P f f.small.val.length := sum_range_le _ hk
  rw [entriesIn_succ, ← singles_large hf h, cost, cost_eq hf hk] at n2
  have ok := (small_large hf ht hk).form.1.1
  unfold check.large.entries
  refine spec_bind (Pₘ := fun r => r.val = starLanes P (order f)[k]!) ?_ fun a ea => ?_
  · unfold starLanes
    cases c : (line P (order f)[k]!).form.star with
    | none => exact (spec_ok _).2 rfl
    | some a =>
      obtain ⟨_, ⟨lt, -⟩, -⟩ := ok a c
      exact spec_mono (count_spec P a.2 lt) fun i ei => by rw [ei]; rfl
  rw [cost, cost_eq hf hk]
  step as ⟨b, eb⟩
  step as ⟨c, ec⟩
  rw [ec, eb, ea]; simp
theorem room_spec (W : Words64) (hf : FoldsOk checkLarge P f) (ft : All.Fits checkLarge P f) (h : f.whole.val = []) (ht : RowsThere P f x) (n : Usize)
    (hn : n.val ≤ f.small.val.length) : check.large.batch_loop0 ⟨0#usize, n⟩ P f.small 1#usize ⦃ r => r.1 = P ⦄ := by
  have um := umax W
  have hc := cap_eq
  have cs := costs_lt ft (by decide)
  rw [singles_large hf h] at cs
  unfold check.large.batch_loop0
  refine index_loop _ (fun k (r : Usize) => r.val = 1 + entriesIn P f k) _ _ _ _ (by simp) rfl ?_ ?_
  · intro k it it' r hk ek hr
    have hk : k.val < f.small.val.length := by omega
    have n2 : entriesIn P f (k.val + 1) ≤ entriesIn P f f.small.val.length := sum_range_le _ hk
    rw [entriesIn_succ] at n2 ⊢
    simp only [check.large.batch_loop0.body, ek, bind_tc_ok, alloc.vec.Vec.index_slice_index]
    refine bind_two (small_line ft k hk) fun L eL => ?_
    subst eL
    refine spec_bind (entries_spec W hf ft h ht hk) fun c ec => ?_
    step as ⟨d, ed⟩
    exact ⟨_, rfl, by omega⟩
  · intro it it' r ek _
    simp only [check.large.batch_loop0.body, ek, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl⟩
theorem line_weights (W : Words64) (L : Line) (hL : L.count.val < cap) {st t i l j} (g : Gives st t i)
    (e : checkLarge.draw t L.count.val i = some (l, j)) (without : U64) :
    check.large.weights L st without ⦃ r st' => Sixes r.val l ∧ Gives st' t j ⦄ := by
  unfold check.large.weights
  refine spec_bind (draw_many_spec W st L.count _ (hL.trans (by decide)) (by simp) g e) ?_
  rintro ⟨st', r⟩ ⟨h, g'⟩
  simp only [uncurry_apply_pair]
  step with row_weights
  step
  step as ⟨o, eo⟩
  simp only [eo, Bool.false_eq_true, if_false]
  exact (spec_ok _).2 ⟨h.sixes, g'⟩

theorem lines_spec (W : Words64) (hf : FoldsOk checkLarge P f) (ft : All.Fits checkLarge P f) (h : f.whole.val = []) (hs : Stands P s x) (ht : RowsThere P f x) {st t i j}
    (g : Gives st t i) (e : checkLarge.draw t (every checkLarge P f) i = some (w, j)) (without : U64) (folded : Bool) (sum : large.Six)
    (hz : Large.IsSix sum 0) (u v : alloc.vec.Vec large.Six) (hu : u.val = []) (hv : v.val = []) :
    check.large.batch_loop1 ⟨0#usize, f.small.len⟩ P f.small s st without folded sum u v ⦃ r => Gives r.1 t j ∧
      Large.IsSix r.2.1 ((smalls checkLarge P f w).map (rowsOf x (!folded))).sum ∧
      Sixes r.2.2.1.val (if folded then (smalls checkLarge P f w).flatMap fun l =>
        lefts checkLarge x.points l ++ starLefts checkLarge x.points l else []) ∧
      Sixes r.2.2.2.val (if folded then (smalls checkLarge P f w).flatMap fun l =>
        rights checkLarge x.points l ++ starRights checkLarge x.points l else []) ∧
      r.2.2.1.val.length = r.2.2.2.val.length ∧ r.2.2.1.val.length < cap ⦄ := by
  have hc := cap_eq
  have cs := costs_lt ft (by decide)
  have ol : (order f).length = f.small.val.length := by rw [order_length, h]; rfl
  rw [singles_large hf h] at cs
  unfold check.large.batch_loop1
  refine index_loop _ (fun k (r : mldsa.keccak.Stream × Bool × large.Six × alloc.vec.Vec large.Six × alloc.vec.Vec large.Six) =>
    let l := (List.range k).map (weighed checkLarge P f w)
    (∃ p, Gives r.1 t p ∧ checkLarge.draw t (every checkLarge P f - start checkLarge P f k) p = some (w.drop (start checkLarge P f k), j)) ∧
      r.2.1 = folded ∧ Large.IsSix r.2.2.1 (l.map (rowsOf x (!folded))).sum ∧
      Sixes r.2.2.2.1.val (if folded then l.flatMap fun l => lefts checkLarge x.points l ++ starLefts checkLarge x.points l else []) ∧
      Sixes r.2.2.2.2.val (if folded then l.flatMap fun l => rights checkLarge x.points l ++ starRights checkLarge x.points l else []) ∧
      r.2.2.2.1.val.length = r.2.2.2.2.val.length ∧ r.2.2.2.1.val.length ≤ entriesIn P f k) _ _ _ _ (by simp)
    ⟨⟨i, g, by simpa [start] using e⟩, rfl, by simpa using hz, by simpa [hu] using are_nil, by simpa [hv] using are_nil, by simp [hu, hv],
      by simp [hu]⟩ ?_ ?_
  · rintro k it it' ⟨c, fo, sm, a, b⟩ hk ek ⟨⟨p, gp, dp⟩, ef, h1, h2, h3, h4, h5⟩
    obtain rfl : folded = fo := ef.symm
    dsimp only at gp dp h1 h2 h3 h4 h5
    have hk : k.val < f.small.val.length := by simpa using hk
    have s1 := start_succ (C := checkLarge) (P := P) (ol ▸ hk : k.val < (order f).length)
    have s2 := start_le (C := checkLarge) (P := P) (f := f) (k.val + 1)
    have n2 : entriesIn P f (k.val + 1) ≤ entriesIn P f f.small.val.length := sum_range_le _ hk
    have n1 := entriesIn_succ (P := P) (f := f) k.val
    have f1 := (small_large hf ht hk)
    have r : (line P (order f)[k.val]!).ring = .Large := f1.ring
    rw [show every checkLarge P f - start checkLarge P f k.val = takes checkLarge P (order f)[k.val]! +
      (every checkLarge P f - start checkLarge P f (k.val + 1)) by omega] at dp
    obtain ⟨lw, p', d1, d2⟩ := draws_split dp
    rw [List.drop_drop, ← s1] at d2
    rw [cost, cost_eq hf hk] at n1
    rw [cost_eq hf hk] at d1 lw
    simp only [check.large.batch_loop1.body, ek, bind_tc_ok, alloc.vec.Vec.index_slice_index]
    refine bind_two (small_line ft k hk) fun L eL => ?_
    subst eL
    refine spec_bind (line_weights W _ f1.count gp d1 without) ?_
    rintro ⟨ws, c'⟩ ⟨hw, g'⟩
    have lws : ws.val.length = (line P (order f)[k.val]!).count.val := by rw [hw.length, List.length_take]; omega
    simp only [uncurry_apply_pair]
    rw [← deref_val ws] at hw lws
    refine spec_bind (rows_spec hs f1 ws.deref hw lws.ge _) fun y hy => spec_bind (Large.plusSix sm y h1 hy) fun sm' hsm => ?_
    have hsm' : Large.IsSix sm' (((List.range (k.val + 1)).map (weighed checkLarge P f w)).map (rowsOf x (!folded))).sum := by
      rw [List.range_succ, List.map_append, List.map_append, List.sum_append]
      refine ⟨hsm.1, hsm.2.trans (congrArg _ ?_)⟩
      simp only [List.map_singleton, List.sum_singleton, rowsOf, weighed, weight_at r]
      exact sum_congr rfl fun i hi => by rw [getD_take, if_pos (mem_range.1 hi)]; cases folded <;> rfl
    cases folded
    · exact (spec_ok _).2 ⟨_, rfl, ⟨p', g', d2⟩, rfl, hsm', h2, h3, h4, by dsimp only; omega⟩
    simp only [if_true] at h2 h3 ⊢
    refine spec_bind (joined_spec' W hs f1 ws.deref hw lws a b (by omega) (by omega)) ?_
    rintro ⟨_, a', b'⟩ ⟨g1, g2⟩
    rw [lefts_take r] at g1
    have l1 := g1.length
    have l2 := g2.length
    rw [List.length_append, lefts_length, stars_length, star_length lanesLarge hs f1, width_eq r] at l1
    rw [List.length_append, rights_length, star_length lanesLarge hs f1, width_eq r] at l2
    dsimp only at l1 l2
    refine (spec_ok _).2 ⟨_, rfl, ⟨p', g', d2⟩, rfl, hsm', ?_, ?_, by dsimp only; omega, by dsimp only; omega⟩
    · rw [List.range_succ, List.map_append, List.flatMap_append, List.map_singleton, List.flatMap_singleton]
      exact Grows.are g1 h2
    · rw [List.range_succ, List.map_append, List.flatMap_append, List.map_singleton, List.flatMap_singleton]
      exact Grows.are g2 h3
  · rintro it it' ⟨c, _, sm, a, b⟩ ek ⟨⟨p, gp, dp⟩, rfl, h1, h2, h3, h4, h5⟩
    simp only [check.large.batch_loop1.body, ek, bind_tc_ok]
    rw [vec_len_val] at dp h1 h2 h3 h5
    rw [← ol, start_end, Nat.sub_self] at dp
    obtain rfl : p = j := (Prod.mk.inj (Option.some.inj dp)).2
    exact (spec_ok _).2 ⟨_, rfl, gp, h1, h2, h3, h4, by dsimp only at h5 ⊢; omega⟩

theorem batch_large (W : Words64) (hf : FoldsOk checkLarge P f) (ft : All.Fits checkLarge P f) (h0 : f.further.val = []) (h : f.whole.val = []) (hs : Stands P s x)
    (ht : RowsThere P f x) {st t i σ j} (g : Gives st t i) (e : Side.batchWhole checkLarge P f x t i = some (σ, j)) (without : U64) :
    check.large.batch P f s st without ⦃ c st' => Sides checkLarge P f Red6 Large.elSix 0 c σ ∧ Gives st' t j ⦄ := by
  obtain ⟨⟨w, j'⟩, ew, e⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  have um := umax W
  have hc := cap_eq
  unfold check.large.batch
  step as ⟨b, eb⟩
  refine spec_bind Large.defaultSix_spec fun z hz => ?_
  refine spec_bind (Pₘ := fun r : Bool × Usize => (r.1 = true ↔ f.blocks.val ≠ []) ∧ r.2.val ≤ f.small.val.length) ?_ ?_
  · rw [eb]; cases f.blocks.val <;> simp
  rintro ⟨folded, n⟩ ⟨ef, hn⟩
  refine spec_bind (room_spec W hf ft h ht n hn) ?_
  rintro ⟨P1, room⟩ e1
  obtain rfl : P = P1 := e1.symm
  refine spec_bind (lines_spec W hf ft h hs ht g ew without folded z hz _ _ rfl rfl) ?_
  rintro ⟨st', sm, u, v⟩ ⟨g', h1, h2, h3, h4, h5⟩
  dsimp only at ef g' h1 h2 h3 h4 h5
  simp only [uncurry_apply_pair]
  refine spec_bind (Pₘ := fun r : alloc.vec.Vec large.Six × alloc.vec.Vec large.Six =>
    Grown u.val r.1.val (f.last.toList.map fun a => (checkLarge.values (x.points a.1.val)).getD 0 0) ∧
      Grown v.val r.2.val (f.last.toList.map fun _ => 0)) ?_ ?_
  · have l := hf.last
    have t := ht.2.1
    cases m : f.last with
    | none => exact (spec_ok _).2 ⟨grown_self _, grown_self _⟩
    | some a =>
      obtain ⟨a, p⟩ := a
      rw [m] at l t
      simp only [uncurry_apply_pair, check.large.last, bind_assoc]
      step with last_mask
      step as ⟨o, eo⟩
      simp only [eo, Bool.false_eq_true, if_false, bind_assoc]
      step with point_is hs a l.2.1.1 as ⟨d, ed⟩
      rw [l.2.1.2.1, l.2.1.2.2] at ed
      step with of_spec ed (t _ rfl) as ⟨q, q1, q2⟩
      step with slice_is q1 0#usize (by simp [q2]) as ⟨y, hy⟩
      step as ⟨u', eu⟩
      refine spec_bind Large.defaultSix_spec fun z' hz' => ?_
      step as ⟨v', ev⟩
      exact ⟨⟨[y], eu, are_nil.push hy⟩, ⟨[z'], ev, are_nil.push hz'⟩⟩
  rintro ⟨u', v'⟩ ⟨g1, g2⟩
  have l1 := g1.length
  have l2 := g2.length
  have a1 := Grows.are g1 h2
  have a2 := Grows.are g2 h3
  have ll : f.last.toList.length ≤ 1 := by cases f.last <;> simp
  simp only [List.length_map] at l1 l2
  refine spec_bind Large.defaultSix_spec fun z' hz' => spec_bind (Large.minusSix z' sm hz' h1) fun y hy =>
    spec_bind ((wholeLarge W).wipe sm) fun _ _ => (spec_ok _).2 ⟨⟨?_, ⟨by dsimp only; omega, by simp; omega⟩,
      ⟨⟨by simp, by simp [upto, cap], by simp⟩, by simp [groups, checkLarge], by simp⟩, by simp, ⟨rfl, by simp [h0]⟩, fun now => ?_⟩, g'⟩
  · simp only [List.cons_append, List.mem_cons, List.mem_append]
    rintro a (rfl | ((m | m) | m) | m)
    exacts [hy.1, a1.1 a m, a2.1 a m, by simp at m, by simp at m]
  · have l := hf.last
    rw [zero_sub] at hy
    dsimp only
    split
    · next k =>
      obtain rfl : folded = false := by simpa [k] using ef
      have : f.last = none := by
        cases m : f.last with
        | none => rfl
        | some a => rw [m] at l; exact absurd k l.1
      rw [weighs_whole hf hs ht w, a1.2, a2.2, hy.2, this]
      simp [dot]; rfl
    · next k =>
      obtain rfl : folded = true := ef.2 k
      refine ⟨fun e => ?_, a1.2.symm, a2.2.symm, by rw [hy.2, Bool.not_true, ← linear_eq hf]; rfl, rfl, rfl⟩
      cases m : f.last with
      | none => rw [m] at l; exact k l
      | some a => rw [e, m] at l1; simp at l1

end Refine.SeedEngine.Batch.Check.Proof.Big
