import Refine.GlazeJoined.Proof.Gates.Defs
/-! # Places, forms and the order of openings -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.JoinedGates.Prog
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result _root_.Moulin Rust moulin_mpc glaze_joined Finset
open Refine.MoulinUnaided Refine.MoulinUnaided.Prog
open Refine.MoulinUnaided.Wire (Abort Wide)
open _root_.Glaze.Game.Joined.OnEngine
open _root_.Glaze.Game.Joined.OnEngine.Sign _root_.Glaze.Game.Joined.OnEngine.Fresh

variable {r : Request} {V : ℕ → Fp} {k s : ℕ} {x y m : Fresh} {ls : List (Fresh × ℕ)}
theorem few (h : Fits r) : r.A ≤ 147456 := by
  have : 2 * r.A ≤ (r.n - 1) * r.A := Nat.mul_le_mul_right _ (by have := h.2.1; omega)
  have := h.2.2.2
  simp only [Request.length_pairs, Request.groups, Kind.units] at this
  split_ifs at this <;> omega
theorem root_sq {c : Fp} (h : root c ≠ 0) : root c ^ 2 = c := by
  unfold Glaze.Game.Joined.OnEngine.root Glaze.Game.anyOf at h ⊢
  split_ifs at h ⊢ with e
  exacts [e.choose_spec.1, absurd rfl h]
theorem shown_few (_ : Fits r) : (shownSlots r).length ≤ 2 ^ 22 := 
  (List.length_filter_le ..).trans ((List.length_product ..).trans_le (by rw [List.length_finRange, List.length_finRange]; norm_num))
theorem line_length : (line r m).length = r.A := by simp [line]
theorem round_length : (round r s).length = (Glaze.Game.Joined.OnEngine.opens r.n r.w s).length * r.A := by
  rw [round, List.length_product, List.length_range]
theorem order_length (h : Fits r) : (order r).length = (r.n + 6 + 8 * r.w.toNat) * r.A := by
  rw [← sum_opens h.2.1, order, Request.R, before, List.length_flatMap, sum_mul, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  exact sum_congr rfl fun _ _ => round_length
theorem order_few (h : Fits r) : (order r).length ≤ 2 ^ 21 := by
  have := Request.opened_le h.2.1 h.2.2.2
  rw [order_length h]; omega
theorem slot_lt : (r.place k x).2 < 16384 := Nat.mod_lt _ (by decide)
theorem addr_lt (h : Fits r) (hk : k < r.A) (hx : x.Used r.n r.w) : addr r k x < 16384 * cts r := by
  have := Request.place_lt h.2.1 hk hx; have := slot_lt (r := r) (k := k) (x := x)
  unfold addr cts; omega
theorem addr_inj (h : Fits r) {k'} (hk : k < r.A) (hk' : k' < r.A) (hx : x.Used r.n r.w) (hy : y.Used r.n r.w) (e : addr r k x = addr r k' y) :
    k = k' ∧ x = y := by
  have := slot_lt (r := r) (k := k) (x := x); have := slot_lt (r := r) (k := k') (x := y)
  unfold addr at e
  exact Request.place_inj h.2.1 hk hk' hx hy (Prod.ext (by omega) (by omega))
theorem joined (h : Fits r) (hp : Paired r.n r.w x y) : Joined (cts r) r.pairs r.A (addr r · x) (addr r · y) (prodAt r · x y) := fun i hi => by
  obtain ⟨m, s⟩ := Request.place_pair h.2.1 hi hp
  have a := slot_lt (r := r) (k := i) (x := x); have b := slot_lt (r := r) (k := i) (x := y)
  have e₁ : addr r i x / 16384 = (r.place i x).1 := by unfold addr; omega
  have e₂ : addr r i y / 16384 = (r.place i y).1 := by unfold addr; omega
  refine ⟨r.pairs.idxOf ((r.place i x).1, (r.place i y).1), ⟨by simp only [addr]; omega, .inl ?_⟩,
    by simp only [addr, prodAt]; omega⟩
  rw [e₁, e₂, List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem m), List.getElem_idxOf]
theorem val_unit : val r 1 = cell (oneOf r) := funext fun _ => onWith_unit ..
theorem val_one {v} (hv : Inside r v) : val r (Moulin.Engine.one v) = cell (placeOf r v) :=
  funext fun _ => (onWith_one ..).trans (if_pos hv)
theorem spot_at (h : Fits r) (hk : k < r.A) (hx : x.Used r.n r.w) : Inside r (.inl (r.spot k x)) ∧ placeOf r (.inl (r.spot k x)) = addr r k x := by
  have a := Request.place_lt h.2.1 hk hx
  have e : (r.spot k x).1.val = (r.place k x).1 := Nat.mod_eq_of_lt (a.trans_le h.2.2.1)
  have e' : (r.spot k x).2.val = (r.place k x).2 := Nat.mod_eq_of_lt slot_lt
  exact ⟨e.trans_lt a, by rw [placeOf, e, e', addr]⟩
theorem product_at (h : Fits r) (hk : k < r.A) (hp : Paired r.n r.w x y) :
    Inside r (.inr (r.product k x y)) ∧ placeOf r (.inr (r.product k x y)) = prodAt r k x y := by
  have l := List.idxOf_lt_length_of_mem (Request.place_pair h.2.1 hk hp).1
  have e : (r.product k x y).1.val = r.pairs.idxOf ((r.place k x).1, (r.place k y).1) := Nat.mod_eq_of_lt (l.trans_le h.2.2.2)
  have e' : (r.product k x y).2.val = (r.place k x).2 := Nat.mod_eq_of_lt slot_lt
  exact ⟨e.trans_lt l, by rw [placeOf, e, e', prodAt]⟩
theorem val_x (h : Fits r) (hk : k < r.A) (hx : x.Used r.n r.w) : val r ((wires r V k).x x) = cell (addr r k x) := 
  (val_one (spot_at h hk hx).1).trans (congrArg cell (spot_at h hk hx).2)
theorem val_xx (h : Fits r) (hk : k < r.A) (hp : Paired r.n r.w x y) : val r ((wires r V k).xx x y) = cell (prodAt r k x y) := 
  (val_one (product_at h hk hp).1).trans (congrArg cell (product_at h hk hp).2)
theorem mem_shown {z} : z ∈ shownSlots r ↔ ∃ k < r.A, ∃ s ∈ signs r.n r.w, z = r.square k s := by
  rw [shownSlots, List.mem_filter, decide_eq_true_eq]
  exact and_iff_right (List.mem_product.2 ⟨List.mem_finRange _, List.mem_finRange _⟩)
/-- The two texts take the same root. -/
theorem root_inv (c : Fp) : (root c)⁻¹ = invRoot c := by
  unfold invRoot
  split_ifs with q
  swap
  · by_contra ne
    have z : root c ≠ 0 := fun e => ne (by rw [e, inv_zero])
    exact q ⟨⟨root c, by rw [← sq, root_sq z]⟩, fun e => z (pow_eq_zero_iff two_ne_zero |>.1 ((root_sq z).trans e))⟩
  obtain ⟨⟨a, ha⟩, ne⟩ := q
  have low {b : Fp} (hb : b ≠ 0) : 2 * b.val < Moulin.P ↔ ¬ 2 * (-b).val < Moulin.P := by
    have : NeZero b := ⟨hb⟩
    have := b.val_lt
    rw [ZMod.val_neg_of_ne_zero]
    simp only [Moulin.P] at *
    omega
  have ex : ∃ s : Fp, 2 * s.val < Moulin.P ∧ s * s = c := by
    by_cases lt : 2 * (-a).val < Moulin.P
    exacts [⟨-a, lt, by rw [neg_mul_neg, ha]⟩, ⟨a, (low fun z => ne (by rw [ha, z, mul_zero])).2 lt, ha.symm⟩]
  obtain ⟨l₁, e₁⟩ : 2 * (MoulinUnaided.Box.root c).val < Moulin.P ∧ MoulinUnaided.Box.root c * MoulinUnaided.Box.root c = c := epsilon_spec ex
  have ex' : ∃ s : Fp, s ^ 2 = c ∧ 2 * s.val < Moulin.P := ⟨_, (sq _).trans e₁, l₁⟩
  obtain ⟨e₂, l₂⟩ : root c ^ 2 = c ∧ 2 * (root c).val < Moulin.P := by
    rw [Glaze.Game.Joined.OnEngine.root, Glaze.Game.anyOf, dif_pos ex']; exact ex'.choose_spec
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (e₂.trans ((sq _).trans e₁).symm) with e | e
  · rw [e]
  · exact absurd (e ▸ l₂) ((low fun z => ne (by rw [← e₁, z, mul_zero])).1 l₁)
/-- The square of a source has its place among the opened products, and the program reads its inverse root there. -/
theorem square_at (h : Fits r) (hk : k < r.A) {a : Sign} (ha : a ∈ signs r.n r.w) : ∃ i, (shownAt r)[i]? = some (prodAt r k (source a) (source a)) ∧
    (wires r V k).inv a = invRoot (V i) ∧ (root (Function.uncurry (squares r V) (r.square k a)) ≠ 0 ↔ invRoot (V i) ≠ 0) := by
  have m : r.square k a ∈ shownSlots r := mem_shown.2 ⟨k, hk, a, ha, rfl⟩
  have e : Function.uncurry (squares r V) (r.square k a) = V ((shownSlots r).idxOf (r.square k a)) := by
    simp only [Function.uncurry, squares]; exact if_pos m
  refine ⟨(shownSlots r).idxOf (r.square k a), ?_, by rw [← root_inv, ← e]; rfl, by rw [e, ← root_inv, Ne, Ne, inv_eq_zero]⟩
  rw [shownAt, List.getElem?_map, List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem m), List.getElem_idxOf]
  exact congrArg some (product_at h hk (paired_self ha)).2
theorem place_lt {v} (hv : Inside r v) : placeOf r v < oneOf r := by
  rcases v with v | v <;> have := v.2.2 <;> simp only [Inside, placeOf, oneOf] at hv ⊢ <;> omega
theorem share_eq (mine : Mine) (f : Form) : (holder r mine).share f = val r f (shares r mine) := by
  show _ = f.on _ + f.2 * _
  rcases mine with _ | ⟨a, b, least⟩
  · simp [holder, Holder.share, shares, Moulin.Engine.Form.on]
  · simp only [holder, Holder.share, shares, lt_irrefl, if_false, if_true]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine congrArg f.on (funext fun v => ?_)
      by_cases hv : Inside r v
      · simp only [if_pos hv, if_pos (place_lt hv)]
      · simp only [if_neg hv]
    · cases least <;> simp
theorem round_eq : round r s = (Glaze.Game.Joined.OnEngine.opens r.n r.w s).flatMap (line r) := rfl
theorem before_succ : before r (s + 1) = before r s ++ round r s := by rw [before, List.range_succ, List.flatMap_append, List.flatMap_singleton, before]
theorem before_prefix (hs : s ≤ r.R) : before r s <+: order r := by
  obtain ⟨t, e⟩ := Nat.exists_eq_add_of_le hs
  rw [order, e, before, before, List.range_add, List.flatMap_append]
  exact List.prefix_append ..
theorem mem_round {z} : z ∈ round r s ↔ z.1 ∈ Glaze.Game.Joined.OnEngine.opens r.n r.w s ∧ z.2 < r.A :=
  List.mem_product.trans (and_congr_right fun _ => List.mem_range)
theorem mem_before {z} : z ∈ before r s ↔ ∃ t < s, z.1 ∈ Glaze.Game.Joined.OnEngine.opens r.n r.w t ∧ z.2 < r.A := by
  simp only [before, List.mem_flatMap, List.mem_range, mem_round]
theorem mem_order (_ : Fits r) {z} : z ∈ order r ↔ (∃ t, Masks r.n r.w t z.1) ∧ z.2 < r.A := by
  simp only [order, mem_before, Request.R, Masks, ← and_assoc, exists_and_right]
theorem order_nodup (_ : Fits r) : (order r).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun _ _ => opens_nodup.product List.nodup_range,
    List.nodup_range.pairwise_of_forall_ne fun a ha b hb ne z hz hz' => ne ?_⟩
  rw [List.mem_range] at ha hb
  exact Masks.round ⟨ha, (mem_round.1 hz).1⟩ ⟨hb, (mem_round.1 hz').1⟩
theorem order_used (h : Fits r) {z} (hz : z ∈ order r) : z.2 < r.A ∧ z.1.Used r.n r.w := 
  ⟨((mem_order h).1 hz).2, ((mem_order h).1 hz).1.elim fun _ m => m.used⟩
/-- A line that comes next has its values at the count so far, and its masks are unused. -/
theorem line_at (h : Fits r) (hp : ls ++ line r m <+: order r) (hk : k < r.A) :
    number r (m, k) = (shownSlots r).length + ls.length + k ∧ told r V (m, k) = V ((shownSlots r).length + ls.length + k) ∧
      m.Used r.n r.w ∧ ∀ z ∈ ls, addr r z.2 z.1 ≠ addr r k m := by
  have own : (m, k) ∈ line r m := List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩
  have mem : (m, k) ∈ order r := hp.subset (List.mem_append_right _ own)
  have lt : ls.length + k < (ls ++ line r m).length := by rw [List.length_append, line_length]; omega
  have e : (order r).idxOf (m, k) = ls.length + k := by
    rw [← (order_nodup h).idxOf_getElem _ (lt.trans_le hp.length_le), ← hp.getElem lt, List.getElem_append_right (by omega)]
    simp [line]
  have n : number r (m, k) = (shownSlots r).length + ls.length + k := by rw [number, e, Nat.add_assoc]
  refine ⟨n, by rw [told, if_pos mem, n], (order_used h mem).2, fun z hz eq => ?_⟩
  have u := order_used h (hp.subset (List.mem_append_left _ hz))
  obtain ⟨a, b⟩ := addr_inj h u.1 hk u.2 (order_used h mem).2 eq
  exact (List.nodup_append.1 ((order_nodup h).sublist hp.sublist)).2.2 z hz _ own (Prod.ext b a)

variable {R : Prog.Run} {p p' p'' : program.Program} {ms ns : List (Fresh × ℕ)} {h c d e : ℕ}
theorem St.count (st : St r R p ls h c) : p.count.val = (shownSlots r).length + ls.length := by
  rw [← st.good.opens_length, st.opens, List.length_append, List.length_map, List.length_map, shownAt, List.length_map]
theorem St.one (st : St r R p ls h c) : oneAt p = oneOf r := by rw [oneAt, st.layout.cts_eq, st.layout.pairs_len, oneOf]
theorem St.quiet (st : St r R p ls h c) (q : Quiet R p p' d) : Go r R p p' ls [] h c d := 
  ⟨q.toLater, q.good, q.layout ▸ st.layout, by rw [q.opens, List.append_nil, List.append_nil, st.opens],
    fun s u => by rw [List.append_nil]; exact (q.used s u).elim (st.used s) nofun, q.same ▸ st.heard,
    by have := q.size; have := st.size; omega⟩
/-- A step that opens the line of the mask m. -/
theorem St.step (st : St r R p ls h c) (q : Step R p p' d ((line r m).map (val r ∘ masked r R.vals)) (upTo r.A (addr r · m))) :
    Go r R p p' ls (line r m) h c d := 
  ⟨q.toLater, q.good, q.layout ▸ st.layout, by rw [q.opens, st.opens, List.map_append, List.append_assoc],
    fun s u => (q.used s u).elim (fun u => (st.used s u).imp fun _ a => ⟨List.mem_append_left _ a.1, a.2⟩) fun ⟨i, hi, e⟩ =>
      ⟨(m, i), List.mem_append_right _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩), e.symm⟩,
    q.same ▸ st.heard, by have := q.size; have := st.size; omega⟩
theorem Go.trans (a : Go r R p p' ls ms h c d) (b : Go r R p' p'' (ls ++ ms) ns h (c + d) e) : Go r R p p'' ls (ms ++ ns) h c (d + e) := 
  ⟨a.later.trans b.later, by rw [← List.append_assoc, ← Nat.add_assoc]; exact b.st⟩
theorem Go.weaken (a : Go r R p p' ls ms h c d) (le : d ≤ e) : Go r R p p' ls ms h c e := 
  ⟨a.later, a.st.good, a.st.layout, a.st.opens, a.st.used, a.st.heard, a.st.size.trans (by omega)⟩
theorem Roots.mono {g n} (a : Roots r R p g n) (l : Later R p p') : Roots r R p' g n := 
  ⟨a.lengths, fun s hs lt => ⟨(a.each s hs lt).1, (a.each s hs lt).2.imp fun _ x => ⟨x.1, x.2.mono l⟩⟩⟩
theorem Kept.mono {g} (a : Kept r R p g) (l : Later R p p') : Kept r R p' g := fun s hs => (a s hs).imp fun _ x => ⟨x.1, x.2.mono l⟩
theorem Both.mono {x s t} (a : Both r R p x s t) (l : Later R p p') : Both r R p' x s t :=
  ⟨a.1.mono l, a.2.1.mono a.1.valid l, a.2.2.mono l⟩
theorem Chain.mono {g} (a : Chain r R p g d) (l : Later R p p') : Chain r R p' g d := ⟨a.next, a.value.mono l⟩
theorem Three.mono {g} (a : Three r R p g) (l : Later R p p') : Three r R p' g :=
  ⟨let ⟨x, y, z, e, h₁, h₂, h₃⟩ := a.pairs; ⟨x, y, z, e, h₁.mono l, h₂.mono l, h₃.mono l⟩, a.triple.mono l⟩
theorem Level.mono {v n F} (a : Level r R p v n F) (l : Later R p p') : Level r R p' v n F := ⟨a.1, fun i hi => (a.2 i hi).mono l⟩
theorem Levels.mono {v} (a : Levels r R p s v) (l : Later R p p') : Levels r R p' s v :=
  ⟨fun h => (a.1 h).mono l, fun h => (a.2.1 h).mono l, fun h => (a.2.2.1 h).mono l, fun h => (a.2.2.2 h).mono l⟩
theorem Inv.mono {g} (a : Inv r R p s g) (l : Later R p p') : Inv r R p' s g :=
  ⟨a.core, a.stage, fun h => (a.roots h).mono l, fun h => (a.kept h).mono l, fun h => (a.chain h).mono l, fun h => (a.three h).mono l, a.levels.mono l⟩
end Refine.JoinedGates.Prog
