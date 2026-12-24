-- Copied by test/flat-copies.py. Do not edit.
import Refine.FlatRegistered.Proof.Same.Tree
import Refine.FlatRegistered.Proof.Same.PrimeSums
import Refine.FlatRegistered.Proof.Same.Planes
import Rust.FlatVerifyRegistered.Funs.Link
/-! # The steps of the link that all forms share -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result Finset Rust Aggregate.Iop Aggregate.Iop.Inner Refine.Aggregate Refine.Flat Refine.Flat.Tape aggregate_flat_verify_registered
open Aggregate.Flat (cat eqR)
variable [X : Ext] {c : Ctx} {a k k' : ℕ} {tr : Reader} {s : St c} {m : Prop}
variable {n nr w cc : ℕ} {o : Trees.BotOut L} {V : ℕ → ℕ → ℕ}

/-! ## Sizes -/

omit X in
theorem ROW_WORDS_spec : link.ROW_WORDS ⦃ r => r.val = dq + dp ⦄ := row_words_spec
omit X in
theorem low_spec (sh : link.Shape) (h4 : 4 ≤ sh.r.val) : sh.low ⦃ r => r.val = sh.r.val - 4 ⦄ := shape_low h4
omit X in
theorem high_spec (sh : link.Shape) (h4 : 4 ≤ sh.r.val) (hn : sh.r.val ≤ sh.n.val + 4) :
    sh.high ⦃ r => r.val = sh.n.val + 4 - sh.r.val ⦄ := shape_high h4 hn

/-! ## Rows -/

omit X in
theorem link_row_at_spec (ws : Slice U64) (b d : Usize) (hd : d.val ≤ dq + dp) (hb : b.val + d.val ≤ ws.length) :
    link.row_at ws b d ⦃ r => ∀ t < dq + dp, r.val[t]!.val = if t < d.val then ws.val[b.val + t]!.val else 0 ⦄ := by
  unfold link.row_at link.row_at_loop
  refine WP.spec_mono (fill_loop (N := nRow) _ (fun j x => x = ws.val[b.val + j]!) 0#usize d _ (by simp) hd ?_ ?_) ?_
  · intro i it it' x _ hi e _ _
    simp only [link.row_at_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    have hx : x.val.length = dq + dp := x.property
    step as ⟨j, hj⟩
    step as ⟨u, hu⟩
    step as ⟨z, hz⟩
    rw [hz, hu, ← hj, getElem!_pos]
  · intro it it' x e
    simp only [link.row_at_loop.body, e, bind_tc_ok, uncurry_apply_pair, WP.spec_ok]
  · rintro r ⟨h1, h2⟩ t ht
    split
    · rw [h1 t (by simp) ‹_›]
    · rw [h2 t (.inr (by omega)), Array.repeat_val, getElem!_pos _ _ (by rw [List.length_replicate]; exact ht), List.getElem_replicate]; rfl
omit X in
theorem rows_of_spec (ws : Slice U64) (count d : Usize) (hd : d.val ≤ dq + dp) (hl : ws.length = d.val * count.val) :
    link.rows_of ws count d ⦃ v => RowsIs v.val count.val
      fun y t => if y < count.val ∧ t < d.val then ((wds ws.val).getD (d.val * y + t) 0).val else 0 ⦄ := by
  unfold link.rows_of link.rows_of_loop
  refine index_loop _ (fun i (v : alloc.vec.Vec (Array U64 nRow)) => RowsIs v.val i
    fun y t => if y < count.val ∧ t < d.val then ((wds ws.val).getD (d.val * y + t) 0).val else 0) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro i it it' v hi e ⟨h1, h2⟩
    simp only [link.rows_of_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    have hm : d.val * (i.val + 1) ≤ d.val * count.val := Nat.mul_le_mul_left _ hi
    rw [Nat.mul_succ] at hm
    have : d.val * i.val ≤ Usize.max := by scalar_tac
    step as ⟨b, hb⟩
    step with link_row_at_spec ws b d hd (by omega) as ⟨u, hu⟩
    have : v.val.length < Usize.max := by scalar_tac
    step as ⟨z, hz⟩
    refine ⟨z, rfl, by simp [hz, h1], fun y hy t ht => ?_⟩
    rw [hz]
    by_cases c : y = i.val
    · subst c
      rw [getElem!_pos (v.val ++ [u]) _ (by simp [h1]), List.getElem_append_right (by omega)]
      simp only [h1, Nat.sub_self, List.getElem_cons_zero, hu t ht, hi, true_and, hb]
      split
      · have hlt : d.val * i.val + t < ws.val.length := by simp only [Slice.length] at hl; omega
        simp [wds, hlt]
      · rfl
    · rw [getElem!_pos (v.val ++ [u]) _ (by simp; omega), List.getElem_append_left (by omega), ← getElem!_pos v.val y (by omega)]
      exact h2 y (by omega) t ht
  · rintro it it' v e h
    simp only [link.rows_of_loop.body, e, bind_tc_ok, uncurry_apply_pair, WP.spec_ok]
    exact ⟨v, rfl, h⟩
omit X in
theorem link_shl (d r : Usize) (hd : d.val ≤ 16) (hr : r.val ≤ 16) : (d <<< r : Result Usize) ⦃ i => i.val = d.val * 2 ^ r.val ⦄ := by
  have hb : r.val < System.Platform.numBits := by cases System.Platform.numBits_eq <;> omega
  have h2 : d.val * 2 ^ r.val ≤ 16 * 2 ^ 16 := Nat.mul_le_mul hd (Nat.pow_le_pow_right (by omega) hr)
  step as ⟨i, hi, _⟩
  rw [hi, Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
  cases System.Platform.numBits_eq <;> simp [Usize.size, Usize.numBits, *] <;> omega
theorem read_short_rows_spec (h : Rep c a k tr s m) (r d : Usize) (hr : r.val ≤ 16) (h1 : 1 ≤ d.val) (hd : d.val ≤ dq + dp) :
    link.read_short_rows tr r d ⦃ o => Agrees (Rep c a cap) m (fun v l => RowsIs v.val (2 ^ r.val)
      fun y t => if y < 2 ^ r.val ∧ t < d.val then (l.getD (d.val * y + t) 0).val else 0) o.1 o.2
      ((tape c).words (d.val * 2 ^ r.val) s) ⦄ := by
  have := dq_range
  have := dp_range
  unfold link.read_short_rows
  step with link_shl d r (by omega) hr as ⟨i, hi⟩
  rw [← hi, ← bind_pure ((tape c).words i.val)]
  refine Agrees.seq (words_spec h i (by rw [hi]; exact Nat.mul_pos h1 (by positivity))) ?_ ?_
  swap
  · rintro ⟨r, tr2⟩ err (rfl : r = _)
    simp [branch_err, residual_err]
  rintro ⟨r', tr1⟩ ws l s1 m1 (rfl : r' = _) ⟨rfl, hl⟩ h1'
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  step with Refine.Flat.shl_one r (by omega) as ⟨cnt, hc⟩
  step with rows_of_spec ws cnt d hd (by rw [hl, hi, hc]) as ⟨v, hv⟩
  exact Agrees.pure (hc ▸ hv) h1'
theorem read_rows_spec (h : Rep c a k tr s m) (r : Usize) (hr : r.val ≤ 16) :
    link.read_rows tr r ⦃ o => Agrees (Rep c a cap) m (fun v l => RowsIs v.val (2 ^ r.val)
      fun y t => if y < 2 ^ r.val ∧ t < dq + dp then (l.getD ((dq + dp) * y + t) 0).val else 0) o.1 o.2
      ((tape c).words ((dq + dp) * 2 ^ r.val) s) ⦄ := by
  have := dq_range
  unfold link.read_rows
  step with ROW_WORDS_spec as ⟨d, hd⟩
  rw [← hd]
  exact read_short_rows_spec h r d hr (by omega) hd.le
omit X in
theorem ring_of_spec (row : Array U64 nRow) {V : ℕ → ℕ} (h : ∀ t < dq + dp, row.val[t]!.val = V t) :
    link.ring_of row ⦃ x => IsF x (A.of V) ⦄ := by
  unfold link.ring_of link.ring_of_loop
  refine WP.spec_bind (fill_packed id _ (fun j (x : U32) => x.val = V j % 8380417) _ _ (fq_DEGREE.trans_le le_rfl) ?_ ?_) ?_
  rotate_right
  · intro x hx
    rw [fq_DEGREE] at hx
    exact (WP.spec_ok _).2 ⟨of_congr fun t ht => by rw [hx t ht, fq_cast_mod], fun t ht => hx t ht ▸ Nat.mod_lt _ (by decide)⟩
  · intro i it it' x hi e
    rw [fq_DEGREE] at hi
    simp only [link.ring_of_loop.body, id, e, bind_tc_ok, uncurry_apply_pair, lift]
    step with array_get row i (by rw [nRow_val]; omega) as ⟨u, hu⟩
    have hq : (core.convert.num.FromU64U32.from fq.Q).val = 8380417 := by simp [Q_val]
    step as ⟨z, hz⟩
    step with F_update x i _ hi as ⟨y, hy⟩
    refine ⟨_, ?_, by rw [hy]⟩
    have : V i.val % 8380417 < 8380417 := Nat.mod_lt _ (by decide)
    rw [UScalar.cast_val_eq, hz, hq, hu, h _ (by omega)]
    exact Nat.mod_eq_of_lt (by simp only [UScalarTy.U32_numBits_eq]; omega)
  · intro it it' x e
    simp only [link.ring_of_loop.body, id, e, bind_tc_ok, uncurry_apply_pair, WP.spec_ok]
omit X in
theorem digest_of_spec (row : Array U64 nRow) {V : ℕ → ℕ} (h : ∀ t < dq + dp, row.val[t]!.val = V t) :
    link.digest_of row ⦃ x => IsG x (B.of fun t => V (A.d + t)) ⦄ := by
  unfold link.digest_of link.digest_of_loop
  have := dq_range
  have := dp_range
  refine WP.spec_bind (fill_packed id _ (fun j (x : U64) => x.val = V (dq + j) % Aggregate.Flat.p) _ _
    (fp_DEGREE.trans_le le_rfl) ?_ ?_) ?_
  rotate_right
  · intro x hx
    rw [fp_DEGREE] at hx
    exact (WP.spec_ok _).2 ⟨of_congr fun t ht => by rw [hx t ht, fp_cast_mod]; rfl, fun t ht => hx t ht ▸ Nat.mod_lt _ (by decide)⟩
  · intro i it it' x hi e
    rw [fp_DEGREE] at hi
    simp only [link.digest_of_loop.body, id, e, bind_tc_ok, uncurry_apply_pair]
    have := fq_DEGREE
    have := usize_big
    step as ⟨j, hj⟩
    step with array_get row j (by rw [nRow_val]; omega) as ⟨u, hu⟩
    step with P_spec as ⟨pp, hp⟩
    have : pp.val ≠ 0 := by rw [hp]; decide
    step as ⟨z, hz⟩
    step with Fp_update x i _ hi as ⟨y, hy⟩
    exact ⟨_, by rw [hz, hp, hu, h _ (by omega), hj, fq_DEGREE], by rw [hy]⟩
  · intro it it' x e
    simp only [link.digest_of_loop.body, id, e, bind_tc_ok, uncurry_apply_pair, WP.spec_ok]
omit X in
theorem ring_rows_spec {p : ℕ → Fq} (rows) (v : Slice fq.F) (hr : RowsIs rows.val (2 ^ n) V) (hv : Pt IsF v.val n p)
    (hn : n ≤ 16) : link.ring_rows rows v ⦃ x => IsF x (∑ y ∈ range (2 ^ n), eqR n p y * A.of (V y)) ⦄ := by
  unfold link.ring_rows link.ring_rows_loop
  step with fq_eq_table_spec v hv (by omega) as ⟨ws, hws⟩
  refine range_loop _ (2 ^ n) (fun i x => IsF x (∑ y ∈ range i, eqR n p y * A.of (V y))) _ _ _ (by simpa using hr.1) (by simp)
    (by simpa using IsF.zero) ?_ ?_
  · intro i it it' x hi e hx
    simp only [link.ring_rows_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    have h1 : i.val < ws.val.length := hws.1 ▸ hi
    have h2 : i.val < rows.val.length := hr.1 ▸ hi
    step as ⟨u, hu⟩
    step as ⟨ro, hro⟩
    step with ring_of_spec ro (V := V i.val) (fun t ht => by rw [hro, ← hr.2 _ hi t ht, getElem!_pos rows.val _ h2]) as ⟨z, hz⟩
    step with fq_mul_spec (hu ▸ hws.get h1) hz as ⟨g, hg⟩
    step with fq_add_spec hx hg as ⟨j, hj⟩
    exact ⟨j, rfl, by rwa [sum_range_succ]⟩
  · intro it x e hx
    simp only [link.ring_rows_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact ⟨x, rfl, hx⟩
omit X in
theorem digest_rows_spec {p : ℕ → Fp} (rows) (v : Slice fp.Fp) (hr : RowsIs rows.val (2 ^ n) V) (hv : Pt IsG v.val n p)
    (hn : n ≤ 16) :
    link.digest_rows rows v ⦃ x => IsG x (∑ y ∈ range (2 ^ n), eqR n p y * B.of fun t => V y (A.d + t)) ⦄ := by
  unfold link.digest_rows link.digest_rows_loop
  step with fp_eq_table_spec v hv (by omega) as ⟨ws, hws⟩
  refine range_loop _ (2 ^ n) (fun i x => IsG x (∑ y ∈ range i, eqR n p y * B.of fun t => V y (A.d + t))) _ _ _ (by simpa using hr.1) (by simp)
    (by simpa using IsG.zero) ?_ ?_
  · intro i it it' x hi e hx
    simp only [link.digest_rows_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    have h1 : i.val < ws.val.length := hws.1 ▸ hi
    have h2 : i.val < rows.val.length := hr.1 ▸ hi
    step as ⟨u, hu⟩
    step as ⟨ro, hro⟩
    step with digest_of_spec ro (V := V i.val) (fun t ht => by rw [hro, ← hr.2 _ hi t ht, getElem!_pos rows.val _ h2]) as ⟨z, hz⟩
    step with fp_mul_spec (hu ▸ hws.get h1) hz as ⟨g, hg⟩
    step with fp_add_spec hx hg as ⟨j, hj⟩
    exact ⟨j, rfl, by rwa [sum_range_succ]⟩
  · intro it x e hx
    simp only [link.digest_rows_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact ⟨x, rfl, hx⟩

/-! ## Roots, trees and leaves -/

theorem draw_roots_spec {R : Type} (rn : run.Runner R) (u : R) (h : Rep c a k tr s m) (r : Usize) (g : U32) (dig : Bool)
    (hg : GrindOk g.val) (hk : k' + wE * r.val + nw * (dq + if dig then dp else 0) ≤ afterGrind g.val k) :
    link.draw_roots rn tr r g dig u ⦃ o => Agrees (Rep c a k') m
      (fun x z => GenIs x.1 (dq + if dig then dp else 0) z.1 ∧ Pt IsL x.2.val r.val z.2 ∧
        ∀ t < dq + if dig then dp else 0, toL x.1.eta.val[t]! = z.1 t) o.1 o.2
      (((tape c).grind g.val >>= fun _ => many (tape c).drawWhole (dq + if dig then dp else 0) >>= fun η =>
        many (tape c).drawE r.val >>= fun τ => pure (η, τ)) s) ⦄ := by
  obtain ⟨D, hD⟩ : ∃ D, D = dq + if dig then dp else 0 := ⟨_, rfl⟩
  have hle : D ≤ dq + dp := by rw [hD]; split <;> omega
  rw [← hD] at hk ⊢
  unfold link.draw_roots
  refine Agrees.pair (grind_spec h g hg) ?_ fun _ _ => by simp [branch_err, residual_err]
  rintro _ tr1 _ s1 m1 - h1
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  cases dig
  · obtain rfl : D = fq.DEGREE.val := hD.trans fq_DEGREE.symm
    rw [if_neg (by simp)]
    refine Returns.pair (draw_generators_spec (k := k' + wE * r.val) fq.DEGREE hle (h1.mono le_rfl hk)) ?_
    rintro eta tr2 η s2 m2 he h2
    simp only [uncurry_apply_pair]
    refine Returns.pair (draw_es_spec r h2) ?_
    rintro row tr3 τ s3 m3 hτ h3
    simp only [uncurry_apply_pair]
    step with generators_of_spec rn eta _ u (η := η) (hD ▸ he) as ⟨gn, h4, h5⟩
    exact Agrees.pure ⟨by rw [hD]; exact h4, hτ, h5 ▸ he⟩ h3
  · rw [if_pos rfl]
    step with ROW_WORDS_spec as ⟨d, hd⟩
    obtain rfl : D = d.val := hD.trans hd.symm
    refine Returns.pair (draw_generators_spec (k := k' + wE * r.val) d hle (h1.mono le_rfl hk)) ?_
    rintro eta tr2 η s2 m2 he h2
    simp only [uncurry_apply_pair]
    refine Returns.pair (draw_es_spec r h2) ?_
    rintro row tr3 τ s3 m3 hτ h3
    simp only [uncurry_apply_pair]
    step with generators_of_spec rn eta _ u (η := η) (hD ▸ he) as ⟨gn, h4, h5⟩
    exact Agrees.pure ⟨by rw [hD]; exact h4, hτ, h5 ▸ he⟩ h3
theorem trees_spec {lv : link.tree.Level} {st : L × (ℕ → L)} (height : Usize) (h : Rep c a k tr s m) {np : ℕ}
    (hl : LevelIs lv nr np st) (hh : np + height.val = w + 4) (h3 : 3 ≤ nr) (h2 : 2 ≤ w) (hs : nr + w ≤ 60) (hm : wMap ≤ k) (hk : k' + wE * 2 ≤ cap) :
    link.trees tr height lv ⦃ o => Agrees (Rep c a k') m (fun v z => BottomIs v nr w z) o.1 o.2
      (((tape c).dense nr (Trees.layers height.val) np st >>= (tape c).bot nr w) s) ⦄ := by
  have := caps
  unfold link.trees
  refine Agrees.seq (dense_spec (k' := wMap) height h hl h3 (by omega) hm (by omega) fun _ => hm) ?_ ?_
  swap
  · rintro ⟨r, tr2⟩ err (rfl : r = _)
    simp [branch_err, residual_err]
  rintro ⟨r, tr1⟩ x z s1 m1 (rfl : r = _) hx h1
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  exact bot_spec h1 (hh ▸ hx) h3 h2 (by omega) le_rfl hk
omit X in
theorem link_factors_spec {p q : ℕ → L} (u v : Slice e.E) (hu : Pt IsL u.val n p) (hv : Pt IsL v.val n q) :
    link.factors u v ⦃ r => Pt IsL r.val n fun i => 1 + p i + q i ⦄ := by
  unfold link.factors link.factors_loop
  have hl : u.len.val = n := by simpa using hu.1
  refine range_loop _ n (fun i (z : alloc.vec.Vec e.E) => Pt IsL z.val i fun i => 1 + p i + q i) _ _ _ hl (by simp) Pt.nil ?_ ?_
  · intro i it it' z hi e hz
    simp only [link.factors_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step with slice_get hu i hi as ⟨e1, h1⟩
    step with slice_get hv i hi as ⟨e2, h2⟩
    step as ⟨e3, h3⟩
    step as ⟨e4, h4⟩
    have : z.val.length < Usize.max := by have := hz.1; scalar_tac
    step as ⟨y, hy⟩
    refine ⟨y, rfl, hy ▸ (hz.push (by rw [IsL, h4, h3, h1, h2, add_assoc] : IsL e4 (1 + p i.val + q i.val))).congr fun j _ => by rw [Function.update_eq_self]⟩
  · intro it z e hz
    simp only [link.factors_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact ⟨z, rfl, hz⟩
omit X in
theorem merged_spec {p q g : ℕ → L} (u v x : Slice e.E) (hu : Pt IsL u.val n p) (hv : Pt IsL v.val n q) (hx : Pt IsL x.val n g) :
    link.merged u v x ⦃ r => Pt IsL r.val n fun i => g i * p i * q i ⦄ := by
  unfold link.merged link.merged_loop
  have hl : x.len.val = n := by simpa using hx.1
  refine range_loop _ n (fun i (z : alloc.vec.Vec e.E) => Pt IsL z.val i fun i => g i * p i * q i) _ _ _ hl (by simp) Pt.nil ?_ ?_
  · intro i it it' z hi e hz
    simp only [link.merged_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step with slice_get hx i hi as ⟨e1, h1⟩
    step with slice_get hu i hi as ⟨e2, h2⟩
    step as ⟨e3, h3⟩
    step with slice_get hv i hi as ⟨e4, h4⟩
    step as ⟨e5, h5⟩
    have : z.val.length < Usize.max := by have := hz.1; scalar_tac
    step as ⟨y, hy⟩
    refine ⟨y, rfl, hy ▸ (hz.push (by rw [IsL, h5, h3, h1, h2, h4] : IsL e5 (g i.val * p i.val * q i.val))).congr fun j _ => by rw [Function.update_eq_self]⟩
  · intro it z e hz
    simp only [link.merged_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact ⟨z, rfl, hz⟩
omit X in
theorem merge_spec {p q : ℕ → L} (u v : Slice e.E) (x : e.E) (hu : Pt IsL u.val n p) (hv : Pt IsL v.val n q) :
    link.merge u v x ⦃ r => match r with
      | .Ok z => (∀ i < n, 1 + p i + q i ≠ 0) ∧ Pt IsL z.1.val n (fun i => p i * q i / (1 + p i + q i)) ∧
        toL z.2 = toL x / ∏ i ∈ range n, (1 + p i + q i)
      | .Err _ => ¬ ∀ i < n, 1 + p i + q i ≠ 0 ⦄ := by
  unfold link.merge
  step with link_factors_spec u v hu hv as ⟨f, hf⟩
  step with inverses_spec f.deref (by simpa using hf) as ⟨o, ho⟩
  cases o with
  | none => exact (WP.spec_ok _).2 ho
  | some inv =>
    have hi : Pt IsL inv.deref.val n fun i => (1 + p i + q i)⁻¹ := by simpa using ho.2
    dsimp only
    step with merged_spec u v _ hu hv hi as ⟨pt, hpt⟩
    step with product_spec _ hi as ⟨e1, h1⟩
    step as ⟨e2, h2⟩
    exact ⟨ho.1, hpt.congr fun i _ => by rw [div_eq_mul_inv]; ring, by rw [h2, h1, prod_inv_distrib, div_eq_mul_inv]⟩
/-- The claim on leaves that the bottom hands on, with points of cc coordinates. -/
def LeavesIs (l : link.tree.Leaves) (cc : ℕ) (o : Trees.BotOut L) : Prop :=
  Pt IsL l.weight.val 4 o.rb ∧ Pt IsL l.first.val cc o.tp ∧ Pt IsL l.second.val cc o.rt ∧ IsL l.value o.dv
theorem leaf_rounds_spec {l : link.tree.Leaves} (h : Rep c a k tr s m) (hl : LeavesIs l cc o) (hs : cc ≤ 64) (hm : wMap ≤ k)
    (hk : k' + wE * 2 ≤ cap) : link.leaf_rounds tr l ⦃ r => Agrees (Rep c a k') m
      (fun x z => Pt IsL x.1.val (cc + 2) z.2 ∧ IsL x.2 z.1) r.1 r.2 ((tape c).leafRounds cc o s) ⦄ := by
  obtain ⟨hw, h1, h2, hval⟩ := hl
  have := caps
  unfold link.leaf_rounds Tape.leafRounds
  rw [Soft.need_bind]
  step with merge_spec l.first.deref l.second.deref l.value (by simpa using h1) (by simpa using h2) as ⟨r, hr⟩
  cases r with
  | Err err =>
    rw [if_neg hr]
    simp [branch_err, residual_err, Agrees.err]
  | Ok z =>
  obtain ⟨pt, cl⟩ := z
  obtain ⟨hne, hpt, hcl⟩ := hr
  rw [if_pos hne]
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine Returns.pair (draw_map_spec (k := 0) (h.mono le_rfl (by omega))) ?_
  rintro mp tr1 f s1 m1 hf h1'
  simp only [uncurry_apply_pair]
  step with hf cl as ⟨c0, hc0⟩
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  rw [hcl, show toL l.value = o.dv from hval] at hc0
  refine Agrees.seq (eq_rounds_spec (k' := 0) 4#usize (by decide) (by decide) _ h1' hpt hc0 (by omega) fun _ => le_rfl) ?_ ?_
  swap
  · rintro ⟨r, tr2, s2, c2⟩ err (rfl : r = _)
    simp [branch_err, residual_err]
  rintro ⟨r, tr2, v2, c2⟩ _ ⟨y2, p2⟩ s2 m2 (rfl : r = _) ⟨hv2, hc2⟩ h2'
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine Agrees.seq (read_whole_spec h2' 4#usize (by decide) (by decide)) ?_ ?_
  swap
  · rintro ⟨r, tr2⟩ err (rfl : r = _)
    simp [branch_err, residual_err]
  rintro ⟨r, tr3⟩ u g s3 m3 (rfl : r = _) hu h3
  have w0 := hw.2 0 (by decide); have w1 := hw.2 1 (by decide); have w2 := hw.2 2 (by decide); have w3 := hw.2 3 (by decide)
  have u0 := hu.2 0 (by decide); have u1 := hu.2 1 (by decide); have u2 := hu.2 2 (by decide); have u3 := hu.2 3 (by decide)
  simp (disch := decide) only [uncurry_apply_pair, branch_ok, bind_tc_ok, index_eq]
  iterate 11 step
  step with hf e17 as ⟨e18, he18⟩
  step as ⟨b, hb⟩
  simp only [need_eq, bind_tc_ok]
  refine Agrees.test (by
    rw [hb, he18, e17_post, high_post, low_post, e16_post, e15_post, e12_post, e11_post, e8_post, e7_post, e4_post, e3_post,
      w0, w1, w2, w3, u0, u1, u2, u3, show toL c2 = y2 from hc2]
    simp only [prod_range_succ, prod_range_zero, one_mul, mul_assoc]) (fun _ => ?_) (by simp [residual_err])
  dsimp only
  refine Returns.pair (draw_es_spec (k := k') 2#usize (h3.coins hk)) ?_
  rintro join tr4 ν s4 m4 hν h4
  simp only [uncurry_apply_pair]
  have hν' : Pt IsL join.deref.val 2 ν := by simpa using hν
  step with mle_spec u.to_slice _ (m := 4) (by simpa using hu) hν' (by decide) (by decide) as ⟨val, hval'⟩
  step with tree_joined (q := p2) (w := cc) _ (alloc.vec.Vec.deref ⟨v2⟩) hν' (by simpa using hv2) (by omega) as ⟨v, hv⟩
  exact Agrees.pure ⟨hv.cast (by omega) fun _ _ => rfl, hval'⟩ h4
theorem table_spec {l : link.tree.Leaves} (two : Bool) (h : Rep c a k tr s m) (hl : LeavesIs l cc o) (hs : cc ≤ 64)
    (hm : wMap ≤ k) (hk : k' + wE * 2 ≤ cap) : link.table tr l two ⦃ r => Agrees (Rep c a k') m
      (fun x z => Pt IsL x.1.val (cc + 2) z.2.1 ∧ IsL x.2.1 z.1 ∧ match x.2.2 with
        | none => two = false ∧ z.2.2 = id
        | some mp => two = true ∧ IsMap mp z.2.2) r.1 r.2 ((tape c).table cc two o s) ⦄ := by
  have := caps
  unfold link.table Tape.table
  refine Agrees.seq (leaf_rounds_spec (k' := max k' wMap) h hl hs hm (by omega)) ?_ ?_
  swap
  · rintro ⟨r, tr2⟩ err (rfl : r = _)
    simp [branch_err, residual_err]
  rintro ⟨r, tr1⟩ ⟨pt, cl⟩ ⟨y, p⟩ s1 m1 (rfl : r = _) ⟨hpt, hcl⟩ h1
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  cases two
  · exact (WP.spec_ok _).2 (Agrees.pure ⟨hpt, hcl, rfl, rfl⟩ (h1.mono le_rfl (by omega)))
  rw [if_pos rfl, if_pos rfl]
  refine Returns.pair (draw_map_spec (k := 0) (h1.mono le_rfl (by omega))) ?_
  rintro mp tr2 f s2 m2 hf h2
  simp only [uncurry_apply_pair]
  step with hf cl as ⟨c0, hc0⟩
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  rw [show toL cl = y from hcl] at hc0
  refine Agrees.seq (eq_rounds_spec (k' := k') 2#usize (by decide) (by decide) _ h2 hpt hc0 (by omega) fun h => by omega) ?_ ?_
  swap
  · rintro ⟨r, tr2, s2, c2⟩ err (rfl : r = _)
    simp [branch_err, residual_err]
  rintro ⟨r, tr3, v3, c3⟩ _ z s3 m3 (rfl : r = _) ⟨hv3, hc3⟩ h3
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, WP.spec_ok]
  exact Agrees.pure ⟨hv3, hc3, hf⟩ h3
omit X in
theorem bit_claim_spec {p q b : ℕ → L} (sh : link.Shape) (row word : Slice e.E) (bit : alloc.vec.Vec e.E) (x : e.E)
    (h4 : 4 ≤ sh.r.val) (hn : sh.r.val ≤ sh.n.val + 4) (hs : sh.n.val ≤ 64) (hr : Pt IsL row.val sh.r.val p)
    (hw : Pt IsL word.val (sh.n.val + 4 - sh.r.val + 6) q) (hb : Pt IsL bit.val 6 b) :
    link.BitClaim.new sh row word bit x ⦃ r => BitsIs r sh.n.val (cat (sh.r.val - 4) (drop 4 p) q)
      (cat 4 p (drop (sh.n.val + 4 - sh.r.val) q)) b (toL x) ⦄ := by
  unfold link.BitClaim.new
  have e4 : (4#usize : Usize).val = 4 := rfl
  step with high_spec sh h4 hn as ⟨hi, hhi⟩
  step with slice_from hr 4#usize h4 as ⟨s0, h0⟩
  step with slice_to hw hi (by omega) as ⟨s1, h1⟩
  step with tree_joined _ _ h0 h1 (by omega) as ⟨v, hv⟩
  step with slice_to hr 4#usize h4 as ⟨s2, h2⟩
  step with slice_from hw hi (by omega) as ⟨s3, h3⟩
  step with tree_joined _ _ h2 h3 (by omega) as ⟨v1, hv1⟩
  exact ⟨hv.cast (by omega) fun _ _ => rfl, hv1.cast (by omega) fun _ _ => by rw [hhi]; rfl, hb, rfl⟩

end Refine.FlatRegistered.Code
