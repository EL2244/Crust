import Refine.MoulinUnaided.Proof.Program.Receive
/-! # src/program.rs: the start of a program, the engine's products, and shedding -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.MoulinUnaided.Prog
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_unaided moulin_mpc Finset
variable [X : Ext] {R : Run} {p : program.Program} {ws u v r r' : program.Wires} {n : ℕ} {x : ℕ → Fp} {A B : ℕ → Val}
  {a b : ℕ → ℕ} {L : layout.Layout} {cts : ℕ} {pairs : List (ℕ × ℕ)} {shown : List ℕ}

/-- A program that has no node and has opened nothing. -/
structure Fresh (R : Run) (p : program.Program) : Prop where
  good : Good R p
  nodes : p.nodes.val = []
  opening : p.opening.val = []
  used : ∀ s, ¬ Used p s
theorem public_form (h : L.ciphertexts.val ≤ 656 ∧ L.pairs.val.length ≤ 728) :
    program.Program.public L ⦃ p => (∀ R, Formed R p) ∧ p.nodes.val = [] ∧ p.opening.val = [] ∧ p.waiting.val = [] ∧
      (∀ s, ¬ Used p s) ∧ p.layout = L ∧ p.holds_shares = false ∧ size p = oneAt p + 1 ∧ p.wires.val = oneAt p + 1 ⦄ := by
  have big := usize_big
  unfold program.Program.public
  refine spec_bind (products_spec h) fun r hr => ?_
  refine spec_bind (Usize.add_spec (by simp; omega)) fun w hw => ?_
  have hw : w.val = 16384 * (L.ciphertexts.val + L.pairs.val.length) + 1 := by simpa [hr.2] using hw
  refine spec_bind (fresh_spec h.1) fun f hf => ?_
  refine spec_bind (Usize.div_spec _ (by simp)) fun i hi => ?_
  have hi : i.val = 256 * L.ciphertexts.val := by rw [hi, hf.2]; simp; omega
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun u hu => ?_
  rw [layout_clone]
  simp only [secret_new, bind_tc_ok]
  refine spec.ret ⟨fun R => ⟨⟨h.1, h.2, by simp [size]; omega⟩, by simp, by simpa [oneAt] using hw, by simp, by simp, by simp,
    by simp, by simp, by simp, ⟨by simp [nats], by simp⟩, max_val, by simp [hu.1, hi], by simp⟩, rfl, rfl, rfl, fun s => ?_, rfl, rfl,
    by simpa [size, oneAt] using hw, hw⟩
  unfold Used; dsimp only; rw [hu.1]
  by_cases c : s / 64 < i.val
  · rw [getElem!_pos (List.replicate i.val 0#u64) _ (by simpa using c)]; simp
  · rw [getElem!_neg (List.replicate i.val 0#u64) _ (by simpa using c)]; exact fun h => by simp [show (default : U64).val = 0 from rfl] at h
theorem public_spec (h : L.ciphertexts.val ≤ 656 ∧ L.pairs.val.length ≤ 728) (vals) :
    program.Program.public L ⦃ p => Fresh ⟨vals, 0⟩ p ∧ p.layout = L ∧ p.holds_shares = false ∧ size p = oneAt p + 1 ⦄ :=
  spec_mono (public_form h) fun p ⟨f, h1, h2, _, h4, h5, h6, h7, _⟩ =>
    ⟨⟨⟨f _, by unfold Shares; rw [h6]; rfl⟩, h1, h2, h4⟩, h5, h6, h7⟩

/-- A program with no node holds the shares σ of its base wires. -/
theorem good_of_base (f : Formed R p) (hn : p.nodes.val = []) {s : alloc.vec.Vec U64} {hold : Bool} {σ}
    (hs : if hold then Fps s.val p.wires.val σ else σ = 0) :
    Good ⟨R.vals, σ⟩ { p with shares := s, holds_shares := hold } := by
  have lg : Longer p { p with shares := s, holds_shares := hold } :=
    ⟨List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, le_rfl⟩
  have none : p.waiting.val = [] := List.eq_nil_iff_forall_not_mem.2 fun k hk => by simpa [hn] using (f.waiting.2 k hk).1
  refine ⟨⟨f.small, f.outs, f.wires, fun n h => (lg.node (R := R) (f.nodes n h)).1, f.stored, f.values,
    fun ws h => ⟨lg.under (f.opening ws h).1 le_rfl, (f.opening ws h).2⟩, f.count, f.returned, f.waiting, f.floor, f.used,
    f.outs_kept lg rfl rfl fun _ h => h⟩, ?_⟩
  unfold Shares; dsimp only
  split
  · rename_i c; rw [if_pos c] at hs
    refine ⟨hs.1, fun w hw => ⟨fun _ => ?_, fun c => absurd (rdy_of_none none w) c⟩⟩
    rw [den, show ({ p with shares := s, holds_shares := hold } : program.Program).nodes.val = [] from hn]
    exact hs.2 w hw
  · rename_i c; rwa [if_neg c] at hs
theorem zeros_loop {i e : Usize} (hi : i.val ≤ e.val) (he : e.val < 2 ^ 31) {s : alloc.vec.Vec U64} (hs : s.val.length = i.val) :
    program.Program.new_loop ⟨i, e⟩ s ⦃ t => t.val = s.val ++ List.replicate (e.val - i.val) moulin_core.field.Fp.ZERO ⦄ := by
  have big := usize_big
  unfold program.Program.new_loop
  refine index_loop _ (fun k (t : alloc.vec.Vec U64) => i.val ≤ k ∧
    t.val = s.val ++ List.replicate (k - i.val) moulin_core.field.Fp.ZERO) _ _ _ _ hi ⟨le_rfl, by simp⟩ ?_ ?_
  · rintro j it it' t hj e ⟨ge, ht⟩
    simp only [program.Program.new_loop.body, e, bind_tc_ok]
    refine spec_bind (secret_push _ t _ (by rw [ht]; simp; omega)) fun t' ht' => spec.ret ⟨t', rfl, by omega, ?_⟩
    rw [ht', ht, show j.val + 1 - i.val = j.val - i.val + 1 by omega, List.replicate_succ', List.append_assoc]
  · rintro it it' t e ⟨-, ht⟩
    simp only [program.Program.new_loop.body, e, bind_tc_ok]
    exact spec.ret ⟨t, rfl, ht⟩
/-- Before the engine's products come, their shares are 0. -/
theorem new_spec (h : L.ciphertexts.val ≤ 656 ∧ L.pairs.val.length ≤ 728) (ha : L.attempts.val ≤ 1024) (vals)
    {s : alloc.vec.Vec U64} (hs : Fps s.val (16384 * L.ciphertexts.val) x) (least : Bool) :
    program.Program.new L s least ⦃ p => Fresh ⟨vals, fun w => if w < 16384 * L.ciphertexts.val then x w
      else if w = oneAt p then least.toNat else 0⟩ p ∧ p.layout = L ∧ p.holds_shares = true ∧ size p = oneAt p + 1 ⦄ := by
  have big := usize_big
  have len := hs.1
  have made : program.MADE.val = 50000 := by unfold program.MADE; rfl
  unfold program.Program.new
  simp only [secret_deref, secret_new, bind_tc_ok]
  refine spec_bind (fresh_spec h.1) fun f hf => ?_
  have e : s.len = f.end := UScalar.eq_of_val_eq (by simp [hf.2, len])
  simp only [massert, e, if_true, bind_tc_ok]
  refine spec_bind (products_spec h) fun r hr => ?_
  refine spec_bind (Usize.add_spec (by simp; omega)) fun i1 h1 => ?_
  refine spec_bind (Usize.add_spec (by simp; omega)) fun i2 h2 => ?_
  have h1 : i1.val = r.end.val + 1 := by simpa using h1
  have h2 : i2.val = L.attempts.val + 4 := by simpa using h2
  refine spec_bind (Usize.mul_spec (by rw [made]; omega)) fun i3 h3 => ?_
  rw [made] at h3
  refine spec_bind (Usize.add_spec (by omega)) fun _ _ => ?_
  refine spec_bind (secret_extend _ (fun _ => rfl) _ _ (by simp [alloc.vec.Vec.with_capacity])) fun a1 e1 => ?_
  have e1 : a1.val = s.val := by simpa [alloc.vec.Vec.with_capacity] using e1
  refine spec_bind (zeros_loop (i := f.end) (e := r.end) (by omega) (by omega) (by rw [e1]; omega)) fun a2 e2 => ?_
  rw [e1, hf.2, hr.2] at e2
  have l2 : a2.val.length = 16384 * (L.ciphertexts.val + L.pairs.val.length) := by rw [e2]; simp; omega
  have last : ∀ o : U64, Word o (least.toNat : Fp) → (do
      let a3 ← moulin_core.secret.SecretVec.push moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes a2 o
      let p ← program.Program.public L
      ok { p with shares := a3, holds_shares := true }) ⦃ p => Fresh ⟨vals, fun w => if w < 16384 * L.ciphertexts.val then x w
        else if w = oneAt p then least.toNat else 0⟩ p ∧ p.layout = L ∧ p.holds_shares = true ∧ size p = oneAt p + 1 ⦄ := fun o ho => by
    refine spec_bind (secret_push _ a2 o (by omega)) fun a3 e3 => ?_
    refine spec_bind (public_form h) ?_
    rintro p ⟨fm, k1, k2, k3, k4, rfl, k6, k7, k8⟩
    refine spec.ret ⟨⟨good_of_base (fm ⟨vals, 0⟩) k1 ?_, k1, k2, k4⟩, rfl, rfl, k7⟩
    rw [if_pos rfl, e3, k8]
    refine ⟨by simp [l2, oneAt], fun w hw => ?_⟩
    unfold oneAt at hw ⊢; dsimp only
    by_cases c : w < a2.val.length
    · rw [prefix_get (List.prefix_append _ _) c, e2]
      split
      · rw [prefix_get (List.prefix_append _ _) (by omega)]; exact hs.2 w ‹_›
      · rw [if_neg (by omega), getElem!_pos (s.val ++ _) w (by simp; omega), List.getElem_append_right (by omega),
          List.getElem_replicate]
        exact fp_zero
    · rw [if_neg (by omega), if_pos (by omega), getElem!_pos (a2.val ++ _) w (by simp; omega),
        List.getElem_append_right (by omega), List.getElem_singleton]
      exact ho
  cases least
  · exact last _ (fp_zero.congr (by simp))
  · exact last _ (fp_one.congr (by simp))
theorem Fresh.step {p' c} (h : Fresh R p) (s : Quiet R p p' c) (hn : p'.nodes = p.nodes) (ho : p'.opening = p.opening) :
    Fresh R p' := ⟨s.good, hn ▸ h.nodes, ho ▸ h.opening, fun w u => (s.used w u).elim (h.used w) id⟩

/-- The places of some ranges, in turn. -/
def spans (l : List Span) : List ℕ := l.flatMap fun r => List.range' r.start.val (r.end.val - r.start.val)
theorem show_loop (g : Good R p) (hL : LayoutIs p.layout cts pairs shown) (room : Room p (2 * shown.length)) {e : Usize}
    (he : e.val = p.layout.shown.val.length) :
    program.Program.take_products_loop ⟨0#usize, e⟩ p ⦃ q => Step R p q (2 * shown.length) (shown.map cell) ∅ ⦄ := by
  have one : oneAt p = 16384 * (cts + pairs.length) := by rw [oneAt, hL.cts_eq, ← hL.pairs_eq, List.length_map]
  have sr : layout.Layout.shown_ranges p.layout = ok p.layout.shown.deref := by unfold layout.Layout.shown_ranges; rfl
  have all : spans p.layout.shown.val = shown := hL.ranges
  unfold program.Program.take_products_loop
  refine index_loop _ (fun k (q : program.Program) => Step R p q (2 * (spans (p.layout.shown.val.take k)).length)
    ((spans (p.layout.shown.val.take k)).map cell) ∅) _ _ _ _ (by simp) (by simpa [spans] using Step.refl g) ?_ ?_
  · intro i it it' q hi e s
    have hi : i.val < p.layout.shown.val.length := by omega
    obtain ⟨r, hr⟩ : ∃ r, r = p.layout.shown.val[i.val] := ⟨_, rfl⟩
    obtain ⟨r1, -, -, r4⟩ := hL.nonempty r (hr ▸ List.getElem_mem hi)
    have next : spans (p.layout.shown.val.take (i.val + 1)) =
        spans (p.layout.shown.val.take i.val) ++ List.range' r.start.val (r.end.val - r.start.val) := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi, ← hr]; simp [spans]
    have bound : (spans (p.layout.shown.val.take (i.val + 1))).length ≤ shown.length :=
      all ▸ ((List.take_sublist _ _).flatMap _).length_le
    rw [next, List.length_append, List.length_range'] at bound
    have at' : p.layout.shown.deref.index_usize i ⦃ y => y = r ⦄ :=
      spec_mono (Slice.index_usize_spec _ i (by simpa using hi)) fun y h => by simpa [hr] using h
    have oq : oneAt q = oneAt p := by unfold oneAt; rw [s.layout]
    have wq := s.good.wires; have := s.good.wires_lt
    simp only [program.Program.take_products_loop.body, e, s.layout, sr, bind_tc_ok]
    refine spec_bind at' fun y hy => ?_
    refine spec_bind at' fun y' hy' => ?_
    subst hy hy'
    refine spec_bind (slot_spec (by omega)) fun w hw => ?_
    refine spec_bind (Usize.sub_spec r1.le) fun m hm => ?_
    refine spec_bind (run_spec s.good.toFormed (by omega)) fun v hv => ?_
    obtain ⟨b1, b2⟩ := hv.base s.good.toFormed fun j hj => by omega
    refine spec_bind (open_spec s.good b1 b2 (by have := s.size; unfold Room at *; omega)) ?_
    rintro ⟨o, q'⟩ ⟨s', -⟩
    refine spec.ret ⟨_, rfl, ?_⟩
    rw [next, List.map_append, List.length_append, List.length_range', List.range'_eq_map_range, List.map_map, ← hm.1, ← hw]
    exact (s.trans s').weaken (by omega) (by simp)
  · intro it it' q e s
    simp only [program.Program.take_products_loop.body, e, bind_tc_ok]
    exact spec.ret ⟨q, rfl, by rwa [he, List.take_length, all] at s⟩
/-- σ' adds the shares of the products to the shares that the program holds. -/
theorem take_products_spec (h : Fresh R p) (hL : LayoutIs p.layout cts pairs shown) {shares opened : Slice U64} {σ'}
    (same : ∀ w, w < 16384 * cts ∨ w = oneAt p → σ' w = R.σ w)
    (hs : if p.holds_shares then Fps shares.val (16384 * pairs.length) fun i => σ' (16384 * cts + i) else σ' = 0)
    (ho : Fps opened.val shown.length R.vals) (room : Room p (2 * shown.length)) :
    p.take_products shares opened ⦃ p' => Good ⟨R.vals, σ'⟩ p' ∧ Later R p p' ∧ opens ⟨R.vals, σ'⟩ p' = shown.map cell ∧
      p'.values.val.length = shown.length ∧ p'.waiting.val = [] ∧ (∀ s, ¬ Used p' s) ∧ size p' ≤ size p + 2 * shown.length ⦄ := by
  have g := h.good
  have pl : p.layout.pairs.val.length = pairs.length := by rw [← hL.pairs_eq, List.length_map]
  have one : oneAt p = 16384 * (cts + pairs.length) := by rw [oneAt, hL.cts_eq, pl]
  have wires : p.wires.val = oneAt p + 1 := by simpa [h.nodes] using g.wires
  have c0 : p.count.val = 0 := by simpa [h.opening] using g.count
  have v0 : p.values.val.length = 0 := by simpa [h.opening] using g.returned.2
  have sr : layout.Layout.shown_ranges p.layout = ok p.layout.shown.deref := by unfold layout.Layout.shown_ranges; rfl
  unfold program.Program.take_products
  simp only [alloc.vec.Vec.is_empty, h.opening, List.isEmpty_nil, massert, if_true, bind_tc_ok]
  refine spec_bind (Pₘ := fun y => y.2 = p.holds_shares ∧ if y.2 then Fps y.1.val p.wires.val σ' else σ' = 0) ?_ ?_
  · have old := g.shares; unfold Shares at old
    split
    · rename_i hold
      rw [if_pos hold] at hs old
      refine spec_bind (products_spec ⟨g.small.1, g.small.2.1⟩) fun r hr => ?_
      rw [hL.cts_eq, pl] at hr
      have l1 := old.1
      simp only [moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok]
      refine spec_bind (alloc.vec.Vec.index_mut_Range_spec p.shares r (by scalar_tac) (by scalar_tac)) ?_
      rintro ⟨c, back⟩ ⟨-, c2, c3⟩
      refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ c shares (by have := hs.1; scalar_tac)) fun c' e => ?_
      subst e
      refine spec.ret ⟨hold.symm, ?_⟩
      dsimp only at c3 ⊢
      rw [if_pos rfl, c3, vec_setSlice, hr.1]
      obtain ⟨w1, w2, w3⟩ := Wrote.setSlice (l := p.shares.val) (out := 16384 * cts) (by omega) hs
      refine ⟨w1.trans l1, fun w hw => ?_⟩
      by_cases c : 16384 * cts ≤ w ∧ w < 16384 * cts + 16384 * pairs.length
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le c.1
        exact w3 j (by omega)
      · obtain ⟨d1, d2, -⟩ := g.den_base (w := w) (by omega)
        rw [w2 w c, same w (by omega)]
        exact ((old.2 w hw).1 d2).congr (by rw [d1]; rfl)
    · rename_i hold
      rw [if_neg hold] at hs
      exact spec.ret ⟨by simpa using hold, by simpa using hs⟩
  rintro ⟨s, hold⟩ ⟨e, hs⟩
  dsimp only at e hs
  have g0 : Good ⟨R.vals, σ'⟩ { p with shares := s, holds_shares := hold } := good_of_base g.toFormed h.nodes hs
  simp only [sr, bind_tc_ok]
  refine spec_bind (show_loop g0 hL room (by simp)) fun q s1 => ?_
  have cq : q.count.val = shown.length := by simpa [c0] using s1.count_eq g0
  have vq : q.values.val.length = 0 := by rw [s1.same]; exact v0
  refine spec_mono (receive_spec s1.good (n := shown.length) (by omega) (by simpa [vq] using ho)) ?_
  rintro q' ⟨k1, k2, k3, -, k5, k6, k7, k8⟩
  have l := s1.toLater.trans k2
  refine ⟨k1, ⟨l.layout, l.holds.trans e, l.wires, l.den, l.rdy, l.lists, l.greatest, l.stored, l.count, l.values⟩, ?_,
    k5.trans cq, k6, fun w u => ?_, k8 ▸ s1.size⟩
  · rw [k3, s1.opens, opens]; simp [h.opening]
  · exact (s1.used w (by unfold Used at u ⊢; rwa [k7] at u)).elim (h.used w) id
theorem shed_spec (g : Formed R p) : p.shed ⦃ p' => Formed R p' ∧ opens R p' = opens R p ∧ p'.layout = p.layout ∧
    p'.count = p.count ∧ p'.values = p.values ⦄ := by
  unfold program.Program.shed
  simp only [secret_new, bind_tc_ok]
  have lg : Longer p { p with shares := alloc.vec.Vec.new U64, holds_shares := false } :=
    ⟨List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, le_rfl⟩
  exact spec.ret ⟨⟨g.small, g.outs, g.wires, fun n h => (lg.node (R := R) (g.nodes n h)).1, g.stored, g.values,
    fun ws h => ⟨lg.under (g.opening ws h).1 le_rfl, (g.opening ws h).2⟩, g.count, g.returned, g.waiting, g.floor, g.used,
    g.outs_kept lg rfl rfl fun _ h => h⟩, rfl, rfl, rfl, rfl⟩
end Refine.MoulinUnaided.Prog
