import Refine.GlazeLasting.Proof.Setup.Row
import Refine.MoulinUnaided.Proof.Program.Placed
/-! # The links of the MAC row, and what it keeps -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GlazeLasting.Setup.Prg
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust moulin_mpc Classical
open MoulinUnaided MoulinUnaided.Prog MoulinUnaided.Prog.Pl
open _root_.Moulin (Fp coords)
variable [moulin_unaided.Ext] {S : mac.Placed} {R : Run} {p : program.Program} {ss : Slice mac.Placed}

/-- The places from 1 to below n hold their entries, and the others none. -/
def Entered (t : List Triple) (n : ℕ) : Prop := t.length = 16384 ∧ ∀ v < 16384,
  if 1 ≤ v ∧ v < n then nats t[v]!.val = [0, 0, v] else t[v]!.val[0]!.val = 2 ^ 32 - 1
theorem enter_row (a : Row S) {t : Slice Triple} (ht : Entered t.val 0) {z : Usize} (hz : z.val = 0) : S.enter_later z t ⦃ y => Entered y.val 8204 ⦄ := by
  unfold mac.Placed.enter_later mac.Placed.enter_later_loop0
  refine range_loop _ 1 (fun r (y : Slice Triple) => Entered y.val (8204 * r)) _ _ _ a.rows (by simp) ht ?_ ?_
  · rintro r it it' t1 hr e b
    have r0 : r.val = 0 := by omega
    rw [r0] at b ⊢
    simp only [mac.Placed.enter_later_loop0.body, e, bind_tc_ok]
    refine spec_bind (nats_vec_at a.starts (by omega)) fun i hi => spec_bind (U32.add_spec (by scalar_tac)) fun i1 h1 => ?_
    refine spec_bind (add_is (n := 1) (by simp; omega) (by omega)) fun i2 h2 => spec_bind (nats_vec_at a.starts (by omega)) fun i3 h3 => ?_
    replace h1 : i1.val = 1 := by rw [h1, hi, r0]; rfl
    unfold mac.Placed.enter_later_loop0_loop0
    refine spec_bind (span_loop steps32 _ (fun o (y : Slice Triple) => Entered y.val o) (fun y => Entered y.val 8204) _ _ _
      ⟨b.1, fun v hv => by have := b.2 v hv; rwa [if_neg (by omega)] at this ⊢⟩ ?_ ?_) fun y hy => spec.ret ⟨y, rfl, hy⟩
    · intro o jt jt' t2 lo hi' e' b2
      simp only [mac.Placed.enter_later_loop0_loop0.body, e', bind_tc_ok, Std.lift]
      refine spec_bind (nats_vec_at a.places (by rw [castSize]; omega)) fun x hx => ?_
      rw [castSize, id] at hx
      refine spec_bind (Slice.update_spec _ _ _ (show _ < t2.val.length by rw [castSize, b2.1]; omega)) fun t3 h4 => spec.ret (.inl ⟨t3, rfl, ?_⟩)
      rw [h4, Slice.set_val_eq, castSize, hx]
      refine ⟨by rw [List.length_set, b2.1], fun v hv => ?_⟩
      rw [bang_set (by rw [b2.1]; omega)]
      have := b2.2 v hv
      by_cases c : v = o.val
      · rw [if_pos c, if_pos (by omega), c]
        show [(UScalar.cast .U32 z).val, (UScalar.cast .U32 r).val, o.val] = _
        rw [cast32 (by omega), cast32 (by omega), hz, r0]
      · rw [if_neg c]; simpa only [show (1 ≤ v ∧ v < o.val + 1) ↔ (1 ≤ v ∧ v < o.val) by omega] using this
    · intro jt jt' t2 e' b2
      simp only [mac.Placed.enter_later_loop0_loop0.body, e', bind_tc_ok]
      exact spec.ret ⟨_, rfl, by rwa [show max i1.val i3.val = 8204 by omega] at b2⟩
  · rintro it t1 e b
    simp only [mac.Placed.enter_later_loop0.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, b⟩
theorem Entered.at {t : List Triple} (h : Entered t 8204) {v : ℕ} (h1 : 1 ≤ v) (h2 : v < 8204) :
    t[v]!.val[0]!.val = 0 ∧ t[v]!.val[1]!.val = 0 ∧ t[v]!.val[2]!.val = v := by
  have := h.2 v (by omega)
  rw [if_pos ⟨h1, h2⟩] at this
  obtain ⟨x, y, z, e⟩ := List.length_eq_three.1 (show t[v]!.val.length = 3 by simp)
  rw [e] at this ⊢
  simpa [nats] using this

omit [moulin_unaided.Ext] in
theorem min_step (v n : ℕ) (h : 1 ≤ n) : (1 ≤ v ∧ v < n → min (v + 1) n - 1 = min v n - 1 + 1 ∧ v = min v n - 1 + 1) ∧
    (¬ (1 ≤ v ∧ v < n) → min (v + 1) n - 1 = min v n - 1) ∧ min v n - 1 < n := by omega
theorem row_links (a : Row S) (hs : ss.val = [S]) (hl : S.links.val.length = 8204) (g : Good R p) (cts : 4 ≤ p.layout.ciphertexts.val)
    (fresh : ∀ s < 16384 * 3, ¬ Used p s) (room : Room p (2 ^ 17)) : mac.link_keys p ss ⦃ y =>
      Step R p y.1 (2 ^ 17) ((List.range (3 * 8203)).map fun x => cell (16384 * (x % 3)) - cell (16384 * (x % 3) + (x / 3 + 1))) {s | s < 16384 * 3} ∧
      ∃ S', y.2.val = [S'] ∧ Row S' ∧ S'.carried = S.carried ∧ S'.links.val.length = 8204 ∧
        ∀ k, 1 ≤ k → k < 8204 → S'.links.val[k]!.val = p.count.val + 3 * (k - 1) ⦄ := by
  have small := g.toFormed.count_lt; have k3 := kv
  have first {ss : Slice mac.Placed} {S} (hs : ss.val = [S]) {z : Usize} (hz : z.val = 0) : Slice.index_usize ss z = ok S := by
    obtain ⟨x, e, hx⟩ := spec_imp_exists (Slice.index_usize_spec ss z (by simp [Slice.length, hs, hz]))
    rw [e, hx]; simp [hs, hz]
  unfold mac.link_keys mac.Stacks.count
  simp only [first hs (z := 0#usize) rfl, bind_tc_ok]
  refine spec_bind (mul_is (n := 16384) (by simp [Pl.slots_val, a.one.1]) (by omega)) fun n hn => ?_
  obtain ⟨y0, e1, e2⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU32 (Array.repeat 3#usize mac.NONE) fun _ _ => rfl)
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ (e2 ▸ e1)) fun t0 ⟨h0, _⟩ => ?_
  unfold mac.link_keys_loop0 mac.link_keys_loop1 mac.link_keys_loop2
  refine spec_bind (range_loop _ 1 (fun r (y : alloc.vec.Vec Triple) => Entered y.val (8204 * r)) (fun y => Entered y.val 8204) _ _ (by simp [hs]) (by simp)
    ⟨by rw [h0, List.length_replicate, hn], fun v hv => by
      rw [if_neg (by simp), h0, getElem!_pos _ v (by rw [List.length_replicate]; omega), List.getElem_replicate]; exact none_val⟩ ?_ ?_) fun t ht => ?_
  · rintro r it it' t1 hr e b
    have r0 : r.val = 0 := by omega
    rw [r0] at b ⊢
    simp only [mac.link_keys_loop0.body, e, bind_tc_ok, lift, alloc.vec.Vec.deref_mut, Std.uncurry_apply_pair]
    rw [first hs r0, bind_tc_ok]
    exact spec_bind (enter_row a (t := t1.slice) b r0) fun y hy => spec.ret ⟨_, rfl, hy⟩
  · rintro it t1 e b
    simp only [mac.link_keys_loop0.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, b⟩
  refine spec_bind (range_loop _ 16384 (fun v (y : alloc.vec.Vec Usize) => nats y.val = (List.range (min v 8204 - 1)).map (· + 1))
    (fun y => nats y.val = (List.range 8203).map (· + 1)) _ _ (by simpa using ht.1) (by simp) rfl ?_ ?_) fun later hla => ?_
  · rintro v it it' y hv e b
    obtain ⟨m1, m2, m3⟩ := min_step v.val 8204 (by decide)
    replace m3 : y.val.length < 2 ^ 31 := by rw [Pl.nats_len b]; exact m3.trans (by decide)
    simp only [mac.link_keys_loop1.body, e, bind_tc_ok]
    refine spec_bind (vec_at _ (by rw [ht.1]; exact hv)) fun x hx => spec_bind (array_at _ (by simp)) fun i hi => ?_
    have := ht.2 v hv
    replace hi : i.val = t.val[v.val]!.val[0]!.val := by rw [hi, hx]; rfl
    by_cases c : 1 ≤ v.val ∧ v.val < 8204
    · rw [(ht.at c.1 c.2).1] at hi
      rw [if_pos (by simp [UScalar.eq_equiv, none_val, hi])]
      refine spec_bind (push_is _ _ m3) fun y' hy' => spec.ret ⟨_, rfl, ?_⟩
      rw [hy', (m1 c).1]
      exact nats_push b (m1 c).2
    · rw [if_neg c] at this
      rw [this] at hi
      rw [if_neg (by simp [UScalar.eq_equiv, none_val, hi])]
      exact spec.ret ⟨_, rfl, by rwa [m2 c]⟩
  · rintro it y e b
    simp only [mac.link_keys_loop1.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, b⟩
  have ll := Pl.nats_len hla
  refine spec_bind (mul_is (n := 3 * 8203) (by simp [k3, ll]) (by omega)) fun m hm => ?_
  refine spec_bind (range_loop _ (3 * 8203) (fun x (y : alloc.vec.Vec U32 × alloc.vec.Vec U32) => nats y.1.val = (List.range x).map (fun x => 16384 * (x % 3)) ∧
    nats y.2.val = (List.range x).map fun x => 16384 * (x % 3) + (x / 3 + 1)) (fun y => nats y.1.val = (List.range (3 * 8203)).map (fun x => 16384 * (x % 3)) ∧
    nats y.2.val = (List.range (3 * 8203)).map fun x => 16384 * (x % 3) + (x / 3 + 1)) _ _ hm (by simp) ⟨rfl, rfl⟩ ?_ ?_) ?_
  · rintro x it it' ⟨u, w⟩ hx e ⟨b1, b2⟩
    simp only [mac.link_keys_loop2.body, e, bind_tc_ok]
    refine spec_bind (div_is k3 (by decide)) fun i hi => spec_bind (nats_vec_at hla (by omega)) fun v hv => spec_bind (rem_is k3 (by decide)) fun l hl => ?_
    obtain ⟨e0, e1, -⟩ := ht.at (v := v.val) (by omega) (by omega)
    refine spec_bind (vec_at _ (by rw [ht.1]; omega)) fun c hc => spec_bind (array_at _ (by simp)) fun j hj => spec_bind (to_usize _) fun j' hj' => ?_
    rw [first hs (z := j') (by rw [hj', hj, hc]; exact e0), first hs (z := 0#usize) rfl, bind_tc_ok]
    refine spec_bind (vec_at _ (by rw [ht.1]; omega)) fun c' hc' => spec_bind (array_at _ (by simp)) fun r hr => spec_bind (to_usize _) fun r' hr' => ?_
    refine spec_bind (a.key (by rw [hr', hr, hc']; exact e1) (by omega)) fun y hy => spec_bind (push_is _ _ (by rw [Pl.nats_len b1]; omega)) fun u' hu' => ?_
    rw [bind_tc_ok]
    refine spec_bind (single_key a.one (by omega) (by omega)) fun z hz => spec_bind (slot_spec (by omega)) fun y' hy' => ?_
    exact spec_bind (push_is _ _ (by rw [Pl.nats_len b2]; omega)) fun w' hw' => spec.ret ⟨_, rfl, hu' ▸ nats_push b1 (by omega), hw' ▸ nats_push b2 (by omega)⟩
  · rintro it ⟨u, w⟩ e b
    simp only [mac.link_keys_loop2.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, b⟩
  rintro ⟨u, w⟩ ⟨hu, hw⟩
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (list_slots g hu (fun i hi => by unfold oneAt; omega) (by unfold Room at *; omega)) ?_
  rintro ⟨m1, p1⟩ ⟨q1, a1⟩
  have s1 := q1.size; have c1 := q1.count_eq g; have l1 := q1.layout
  refine spec_bind (list_slots q1.good hw (fun i hi => by unfold oneAt; rw [l1]; omega) (by unfold Room at *; dsimp only at *; omega)) ?_
  rintro ⟨m2, p2⟩ ⟨q2, a2⟩
  have s2 := q2.size; have c2 := q2.count_eq q1.good; have l2 := q2.layout
  have b1 := (a1.mono q2.toLater).base q2.good.toFormed fun i hi => by unfold oneAt; rw [l2, l1]; omega
  refine spec_bind (open_masked_spec q2.good b1.1 b1.2 ⟨a2, fun i hi => by rw [l2, l1]; omega,
    fun i hi x => (q2.used _ x).elim (fun x => (q1.used _ x).elim (fresh _ (by omega)) id) id, fun i _ j _ e => by omega⟩ (by unfold Room at *; dsimp only at *; omega)) ?_
  rintro ⟨o, p3⟩ ⟨q3, o1, -⟩
  simp only [Std.uncurry_apply_pair]
  replace o1 : o.first.val = p.count.val := by dsimp only at o1 c1 c2; rw [o1, c2, c1]; rfl
  unfold mac.set_links mac.set_links_loop
  refine spec_bind (range_loop _ 8203 (fun i (y : Slice mac.Placed) => ∃ S', y.val = [S'] ∧ Row S' ∧ S'.carried = S.carried ∧ S'.links.val.length = 8204 ∧
    ∀ k, 1 ≤ k → k < i + 1 → S'.links.val[k]!.val = p.count.val + 3 * (k - 1)) _ _ _ (by simpa using ll) (by simp) ⟨S, hs, a, rfl, hl, fun k _ _ => by simp at *; omega⟩ ?_ ?_)
    fun y hy => spec.ret ⟨(quiet_then q1 (quiet_then q2 q3)).weaken (by omega) (by rintro s ⟨i, hi, rfl⟩; simp only [Set.mem_setOf_eq]; omega), hy⟩
  · rintro i it it' y hi e ⟨S', y1, y2, y3, y4, y5⟩
    have la : nats later.deref.val = (List.range 8203).map (· + 1) := by rwa [deref_val]
    simp only [mac.set_links_loop.body, mac.Placed.set_link, e, bind_tc_ok]
    refine spec_bind (nats_slice_at la hi) fun v hv => ?_
    obtain ⟨e0, -, e2⟩ := ht.at (v := v.val) (by omega) (by omega)
    refine spec_bind (slice_at _ (by rw [deref_val, ht.1]; omega)) fun c hc => spec_bind (array_at _ (by simp)) fun j hj => spec_bind (to_usize _) fun j' hj' => ?_
    refine spec_bind (nats_slice_at la hi) fun v' hv' => spec_bind (slice_at _ (by rw [deref_val, ht.1]; omega)) fun c' hc' => ?_
    refine spec_bind (array_at _ (by simp)) fun w hw => spec_bind (to_usize _) fun own ho => ?_
    have j0 : j'.val = 0 := by rw [hj', hj, hc, deref_val]; exact e0
    have ov : own.val = i.val + 1 := by rw [ho, hw, hc', deref_val, hv', ← hv]; exact e2
    refine set_at (by rw [y1, j0]; simp) fun back hb => ?_
    rw [y1, j0] at hb ⊢
    simp only [Std.uncurry_apply_pair, List.getElem!_cons_zero, bind_assoc_eq]
    refine spec_bind (mul_is (n := 3 * i.val) (by rw [k3]) (by omega)) fun x hx => spec_bind (Usize.add_spec (by have := usize_big; omega)) fun z hz => ?_
    refine spec_bind (vec_put _ (by omega)) ?_
    rintro ⟨_, put⟩ hp
    simp only [Std.uncurry_apply_pair, lift, bind_tc_ok]
    refine spec.ret ⟨_, rfl, _, hb _, ⟨y2.one, y2.rows, y2.masks, y2.places, y2.starts⟩, y3, by dsimp only at hp ⊢; rw [hp, List.length_set, y4], fun k k1 k2 => ?_⟩
    dsimp only at hp ⊢
    rw [hp, bang_set (by omega)]
    split_ifs with c
    · rw [cast32 (by omega)]; omega
    · exact y5 k k1 (by omega)
  · rintro it y e b
    simp only [mac.set_links_loop.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, b⟩

theorem row_keep (a : Row S) (g : Good R p) {cts pairs shown} (hL : LayoutIs p.layout cts pairs shown) (three : ∀ l < 3, pairs[l]? = some (l, 3)) {c d : ℕ}
    (hc : nats S.carried.val = (List.range 8204).map fun k => if k < 8192 then c + k else 2 ^ 32 - 1) (ll : S.links.val.length = 8204)
    (hl : ∀ k, 1 ≤ k → k < 8204 → S.links.val[k]!.val = d + 3 * (k - 1)) (back : c + 8192 ≤ p.values.val.length ∧ d + 3 * 8203 ≤ p.values.val.length)
    {least : Bool} (one : R.σ (oneAt p) = least.toNat) {X : RowsOf 1 8204} (key : ∀ r l, coords (X.key r) l = R.σ (16384 * l.val))
    (mask : ∀ r k, X.mask r k = R.σ (16384 * 3 + k.val)) (tie : ∀ r k, X.tie r k = if k.val < 8192 then R.vals (c + k.val) else 0)
    (hm : ∀ r k l, coords (X.mac r k) l = R.σ (16384 * (cts + l.val) + k.val) + (if k.val = 0 then 0 else R.vals (d + 3 * (k.val - 1) + l.val)) * R.σ (16384 * 3 + k.val)) :
    S.keep p ⦃ y => Stores y least X ⦄ := by
  have rows := a.rows; have wide := a.masks; have big := usize_big
  have few : p.values.val.length < 2 ^ 31 := by
    have := g.toFormed.count_lt; have r := g.toFormed.returned.2; have n := g.toFormed.count
    have := (List.take_sublist p.returned.val p.opening.val).map (·.len.val) |>.sum_le_sum (by simp); omega
  have four : 3 < cts ∧ 2 < pairs.length := ⟨(hL.inside _ (List.mem_of_getElem? (three 0 (by omega)))).2, (List.getElem?_eq_some_iff.1 (three 2 (by omega))).1⟩
  have top : oneAt p = 16384 * (cts + pairs.length) := by rw [oneAt, hL.cts_eq, hL.pairs_len]
  have small := hL.small
  have macs {r k l : Usize} (hr : r.val = 0) (hk : k.val < 8204) (h3 : l.val < 3) : S.mac p r k l ⦃ y =>
      Word y (R.σ (16384 * (cts + l.val) + k.val) + (if k.val = 0 then 0 else R.vals (d + 3 * (k.val - 1) + l.val)) * R.σ (16384 * 3 + k.val)) ⦄ := by
    unfold mac.Placed.mac mac.Placed.held mac.Placed.link
    simp only [bind_assoc_eq]
    refine spec_bind (a.beside hr hk h3) fun x hx => spec_bind (to_usize _) fun x' hx' => spec_bind (a.mask hr hk) fun y hy => spec_bind (to_usize _) fun y' hy' => ?_
    refine spec_bind (Prog.product_spec hL (show Joins pairs l.val x'.val y'.val from ⟨by omega, .inl (by rw [three _ h3]; congr 2 <;> omega)⟩)) fun z hz => spec_bind (slot_spec (by omega)) fun w hw => ?_
    refine spec_bind (share_base g (by omega)) fun f hf => spec_bind (a.width hr) fun i hi => ?_
    refine spec_bind (Pₘ := fun f1 => Word f1 (if k.val = 0 then 0 else R.vals (d + 3 * (k.val - 1) + l.val))) ?_ fun f1 h1 => ?_
    · refine ite_spec (fun c => spec.ret ?_) fun c => ?_
      · rw [if_pos (by have : k.val < i.val := c; omega)]; exact fp_zero
      · have c : ¬ k.val < i.val := c
        refine spec_bind (a.slot hr hk) fun j hj => spec_bind (vec_at _ (by omega)) fun u hu => spec_bind (to_usize _) fun u' hu' => ?_
        have := hl k.val (by omega) hk
        rw [hu, hj, this] at hu'
        refine spec_bind (add_is rfl (by omega)) fun t ht => spec_mono (Prog.opened_spec g.toFormed (by omega)) fun y hy => ?_
        rwa [if_neg (by omega), ← hu', ← ht]
    refine spec_bind (a.mask hr hk) fun m hm' => spec_bind (share_base g (by omega)) fun f2 h2 => spec_bind (fp_mul h1 h2) fun f3 h3 => spec_mono (fp_add hf h3) fun y hy => ?_
    rwa [hm', show w.val = 16384 * (cts + l.val) + k.val by omega] at hy
  unfold mac.Placed.keep mac.Placed.keep_loop0 mac.Placed.keep_loop1
  refine spec_bind (mul_is (n := 1 * 8204) (by rw [rows, wide]) (by omega)) fun count hn => ?_
  simp only [secret_new, bind_tc_ok]
  refine spec_bind (push_loop Elt (fun u : alloc.vec.Vec moulin_core.field.F3 => u.val) X.key _ rows rfl (fun r it it' u hr e hu => ?_) fun it it' u e => ?_) fun keys hk => ?_
  · have r0 : r.val = 0 := by omega
    simp only [mac.Placed.keep_loop0.body, e, bind_tc_ok]
    refine spec_bind (a.key r0 (by decide)) fun x0 h0 => spec_bind (share_base g (by simp at h0; omega)) fun f0 g0 => ?_
    refine spec_bind (a.key r0 (by decide)) fun x1 h1 => spec_bind (share_base g (by simp at h1; omega)) fun f1 g1 => ?_
    refine spec_bind (a.key r0 (by decide)) fun x2 h2 => spec_bind (share_base g (by simp at h2; omega)) fun f2 g2 => ?_
    refine spec_bind (secret_push _ _ _ (by omega)) fun u' h' => spec.ret ⟨u', _, rfl, h', Elt.make ?_ ?_ ?_⟩
    · rw [key]; rwa [h0] at g0
    · rw [key]; rwa [h1] at g1
    · rw [key]; rwa [h2] at g2
  · simp only [mac.Placed.keep_loop0.body, e, bind_tc_ok]; rfl
  refine spec_bind (index_loop _ (fun t (z : alloc.vec.Vec U64 × alloc.vec.Vec moulin_core.field.F3 × alloc.vec.Vec U64) =>
      Upto Word t z.1.val (flat X.mask) ∧ Upto Elt t z.2.1.val (flat X.mac) ∧ Upto Word t z.2.2.val (flat X.tie))
    (fun z => Upto Word (1 * 8204) z.1.val (flat X.mask) ∧ Upto Elt (1 * 8204) z.2.1.val (flat X.mac) ∧ Upto Word (1 * 8204) z.2.2.val (flat X.tie))
    _ _ _ (by simp) ⟨.nil, .nil, .nil⟩ ?_ ?_) ?_
  · rintro t it it' ⟨u0, u1, u2⟩ ht e ⟨b0, b1, b2⟩
    rw [hn] at ht
    have l0 := b0.1; have l1 := b1.1; have l2 := b2.1
    dsimp only at b0 b1 b2 l0 l1 l2
    simp only [mac.Placed.keep_loop1.body, e, bind_tc_ok]
    refine spec_bind (div_is wide (by decide)) fun r hr => spec_bind (rem_is wide (by decide)) fun i hi => ?_
    have r0 : r.val = 0 := by omega
    have i_lt : i.val < 8204 := by omega
    have at' {α : Type} (f : Fin 1 → Fin 8204 → α) : flat f ⟨t, ht⟩ = f 0 ⟨i, i_lt⟩ := flat_eq f ht _ _ (by simp; omega)
    refine spec_bind (a.mask r0 i_lt) fun x hx => spec_bind (share_base g (by omega)) fun f hf => spec_bind (secret_push _ _ _ (by omega)) fun v0 e0 => ?_
    refine spec_bind (macs r0 i_lt (by decide)) fun f0 g0 => spec_bind (macs r0 i_lt (by decide)) fun f1 g1 => spec_bind (macs r0 i_lt (by decide)) fun f2 g2 => ?_
    refine spec_bind (secret_push _ _ _ (by omega)) fun v1 e1 => ?_
    refine spec_bind (Pₘ := fun f4 => Word f4 (if i.val < 8192 then R.vals (c + i.val) else 0)) ?_ fun f4 g4 => ?_
    · unfold mac.Placed.tie
      refine spec_bind (mul_is (n := 0) (by simp [r0]) (by omega)) fun z hz => spec_bind (add_is (n := i.val) (by omega) (by omega)) fun w hw => ?_
      refine spec_bind (nats_vec_at hc (by omega)) fun y hy => ite_spec (fun e => spec.ret ?_) fun e => ?_
      · rw [e, none_val, hw] at hy
        rw [if_neg fun c => by rw [if_pos c] at hy; omega]; exact fp_zero
      · have c : i.val < 8192 := by
          by_contra c; rw [hw, if_neg c, ← none_val] at hy; exact e (UScalar.eq_of_val_eq hy)
        rw [hw, if_pos c] at hy
        exact spec_bind (to_usize _) fun y' hy' => spec_mono (Prog.opened_spec g.toFormed (by omega)) fun z hz => by rwa [if_pos c, ← hy, ← hy']
    refine spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun v2 e2 => spec.ret ⟨(v0, v1, v2), rfl, ?_, ?_, ?_⟩
    · exact e0 ▸ b0.push ht (by rw [at', mask, ← hx]; exact hf)
    · refine e1 ▸ b1.push ht ?_
      rw [at']
      exact Elt.make (by rw [hm]; exact g0) (by rw [hm]; exact g1) (by rw [hm]; exact g2)
    · exact e2 ▸ b2.push ht (by rw [at', tie]; exact g4)
  · rintro it it' ⟨u0, u1, u2⟩ e b
    simp only [mac.Placed.keep_loop1.body, e, bind_tc_ok]
    rw [hn] at b
    exact spec.ret ⟨_, rfl, b⟩
  rintro ⟨u0, u1, u2⟩ ⟨b0, b1, b2⟩
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (one_spec g.toFormed) fun x hx => spec_bind (share_base g hx.le) fun f hf => spec.ret ⟨wide, ?_, b2.below, hk.elts, b0.below, b1.elts⟩
  rw [hx, one] at hf
  rw [show f.val = _ from hf]
  cases least
  · simp
  · exact ZMod.val_one _
end Refine.GlazeLasting.Setup.Prg
