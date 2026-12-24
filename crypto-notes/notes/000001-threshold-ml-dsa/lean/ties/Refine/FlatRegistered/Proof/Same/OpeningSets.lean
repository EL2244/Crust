-- Copied by test/flat-copies.py. Do not edit.
import Refine.FlatRegistered.Proof.Same.OpeningClaims
import Refine.FlatRegistered.Proof.Same.OpeningPlaces
import Refine.FlatRegistered.Proof.Same.Merkle
/-! # Groups and sets of queries -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result Finset Aggregate.Iop Refine.Aggregate Refine.Flat aggregate_flat_verify_registered
open Aggregate.Iop.Inner.Open (ringClaim ringWeight)
open Aggregate.Iop.Fields (K)
open Aggregate.Flat (cat)
open Rust (range_loop)
variable {n : ℕ} {p q : ℕ → L} {y : Flat203.Layout}

theorem listed_le (h : y.rowSlotBits ≤ y.slotBits) {slots : ℕ} (hs : slots ≤ 2 ^ y.slotBits) :
    (slots + 2 ^ y.rowSlotBits - 1) / 2 ^ y.rowSlotBits ≤ 2 ^ (y.slotBits - y.rowSlotBits) := by
  have hp : 0 < 2 ^ y.rowSlotBits := by positivity
  have e : 2 ^ y.slotBits = 2 ^ (y.slotBits - y.rowSlotBits) * 2 ^ y.rowSlotBits := by rw [← pow_add]; congr 1; omega
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hp, Nat.succ_mul]
  omega
theorem column_lt (h1 : 1 ≤ y.blocks) (h2 : y.blocks ≤ 2 ^ y.columnWordBits) {m c : ℕ} (hc : c < y.blocks * m) :
    y.column c < 2 ^ y.columnWordBits * m := by
  have h3 : c / y.blocks < m := Nat.div_lt_of_lt_mul hc
  have h4 := Nat.mod_lt c h1
  unfold Flat203.Layout.column
  nlinarith
theorem columns_eq (h1 : y.rowSlotBits ≤ y.slotBits) (h2 : y.columnWordBits ≤ y.wordBits) :
    y.columns = y.columnWordBits + (y.slotBits - y.rowSlotBits) := by
  unfold Flat203.Layout.columns Flat203.Layout.rows; omega
theorem column_small {ly : pins.Layout} (hy : LayoutIs ly y) {slots c : ℕ} (hs : slots ≤ 2 ^ y.slotBits) (hc : c < y.listed slots) :
    y.column c < 2 ^ y.columns := by
  obtain ⟨f1, -, f3, -, f5, f6, -⟩ := hy.fits
  rw [columns_eq f1 f3, pow_add]
  exact (column_lt f5 f6 hc).trans_le (Nat.mul_le_mul_left _ (listed_le f1 hs))
theorem listed_small {ly : pins.Layout} (hy : LayoutIs ly y) {slots : ℕ} (hs : 1 ≤ slots ∧ slots ≤ 2 ^ y.slotBits) :
    1 ≤ y.listed slots ∧ y.listed slots ≤ 2 ^ 12 := by
  obtain ⟨f1, -, f3, -, f5, f6, f7⟩ := hy.fits
  have hp : 0 < 2 ^ y.rowSlotBits := by positivity
  refine ⟨Nat.mul_pos f5 (Nat.div_pos (by omega) hp), (Nat.mul_le_mul f6 (listed_le f1 hs.2)).trans ?_⟩
  rw [← pow_add, ← columns_eq f1 f3]
  exact Nat.pow_le_pow_right (by norm_num) f7
theorem listed_columns_spec {ly : pins.Layout} (hy : LayoutIs ly y) (slots : Usize) (hs : 1 ≤ slots.val ∧ slots.val ≤ 2 ^ y.slotBits) :
    opening.columns ly slots ⦃ r => Pt (fun (x : Usize) v => x.val = v) r.val (y.listed slots.val) y.column ⦄ := by
  unfold opening.columns opening.columns_loop
  have hl := listed_small hy hs
  have hc := fun c => column_small hy (c := c) hs.2
  obtain ⟨h1, h2, h3, h4, h5, f1, f2, f3, f4, f5, f6, f7⟩ := hy
  step with one_shl ly.row_slot_bits (by omega) as ⟨a, ha⟩
  have : 0 < a.val := by rw [ha]; positivity
  step as ⟨b, hb⟩
  have e : ly.word_blocks.val * b.val = y.listed slots.val := by rw [hb, ha, h5, h3]; rfl
  have : ly.word_blocks.val * b.val ≤ Usize.max := by rw [e]; scalar_tac
  step as ⟨d, hd⟩
  refine push_pt0 _ _ _ _ (hd.trans e) _ rfl ?_ ?_
  · intro i it it' v hi e hv
    simp only [opening.columns_loop.body, e, bind_tc_ok]
    have h12 : 2 ^ y.columns ≤ 2 ^ 12 := Nat.pow_le_pow_right (by norm_num) f7
    have hci := hc _ hi
    unfold Flat203.Layout.column at hci
    have : ly.word_blocks.val ≠ 0 := by omega
    step as ⟨m, hm⟩
    step as ⟨k, hk⟩
    have : ly.column_word_bits.val < System.Platform.numBits := by cases System.Platform.numBits_eq <;> omega
    step as ⟨s, hs'⟩
    have es : s.val = i.val / y.blocks * 2 ^ y.columnWordBits := by
      rw [hs', hk, h4, h5, Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
      have : 2 ^ 12 < Usize.size := by cases System.Platform.numBits_eq <;> simp [Usize.size, Usize.numBits, *]
      omega
    have : m.val + s.val ≤ Usize.max := by rw [hm, es, h5]; scalar_tac
    step as ⟨z, hz⟩
    step as ⟨w, hw⟩
    exact ⟨z, w, rfl, hw, by rw [hz, hm, es, h5]; rfl⟩
  · intro it it' v e
    simp only [opening.columns_loop.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 rfl
theorem pt_vec_get {α β : Type} [Inhabited α] {R : α → β → Prop} {v : alloc.vec.Vec α} {f : ℕ → β} (h : Pt R v.val n f) (i : Usize)
    (hi : i.val < n) : v.index_usize i ⦃ x => R x (f i.val) ⦄ := by
  have hl : i.val < v.val.length := h.1.symm ▸ hi
  step as ⟨x, hx⟩
  exact hx ▸ h.get hl
theorem group_weights_spec {g : opening.Group} {G : Flat203.Group L} (h : GroupIs y g G) {ly : pins.Layout} (hy : LayoutIs ly y)
    (slots : Usize) (hs : 1 ≤ slots.val ∧ slots.val ≤ 2 ^ y.slotBits) :
    g.weights ly slots ⦃ r => Pt IsL r.val (y.listed slots.val) fun c => eqv y.columns G.column (y.column c) ⦄ := by
  unfold opening.Group.weights opening.Group.weights_loop
  have := hy.fits
  step with eq_table_spec _ h.2.1.deref (by omega) as ⟨all, hall⟩
  step with listed_columns_spec hy slots hs as ⟨ls, hls⟩
  refine push_pt0 _ _ _ _ (by simpa using hls.1) _ rfl ?_ ?_
  · intro i it it' v hi e hv
    simp only [opening.Group.weights_loop.body, e, bind_tc_ok]
    step with pt_vec_get hls i hi as ⟨k, hk⟩
    step with pt_vec_get hall k (hk ▸ column_small hy hs.2 hi) as ⟨a, ha⟩
    step as ⟨w, hw⟩
    exact ⟨a, w, rfl, hw, hk ▸ ha⟩
  · intro it it' v e
    simp only [opening.Group.weights_loop.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 rfl
theorem take_spec {v : Slice e.E} (h : Pt IsL v.val n p) (k : Usize) (hk : k.val ≤ n) :
    core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := k } v ⦃ r => Pt IsL r.val k.val p ⦄ := by
  have := h.1
  step as ⟨r, hr⟩
  simpa [hr, List.slice] using h.take hk
theorem group_weight_spec {g : opening.Group} {G : Flat203.Group L} (h : GroupIs y g G) (pt : Slice e.E) (hp : Pt IsL pt.val n p)
    (hn : y.rows ≤ n) : g.weight pt ⦃ r => toL r = G.weight y p ⦄ := by
  unfold opening.Group.weight
  obtain ⟨h1, h2, h3, h4, -⟩ := h
  have l1 := h1.1
  have l2 := h2.1
  step as ⟨k, hk⟩
  have ek : k.val = y.rows := by scalar_tac
  step with take_spec hp k (by omega) as ⟨rows, hrows⟩
  have l3 := hrows.1
  step with joined_spec e.E.Insts.CoreMarkerCopy clone_eq rows g.column.deref (by simp; scalar_tac) as ⟨v, hv⟩
  have : Pt IsL v.val (y.rows + y.columns) (cat y.rows p G.column) := by rw [hv]; exact (ek ▸ hrows).append h2.deref
  refine WP.spec_mono (switch_weight_spec g.switch _ _ h1.deref this.deref) fun r hr => ?_
  rw [hr, h3, h4]; rfl

/-! ## Rows -/

theorem ofWords_eq {u v : ℕ → Word} (h : ∀ l < nw, u l = v l) : ofWords u = ofWords v :=
  sum_congr rfl fun l hl => by rw [h l (mem_range.1 hl)]
theorem element_spec (w : Slice U64) (a : Usize) (ha : a.val + nw ≤ w.length) :
    opening.element w a ⦃ r => toL r = ofWords (wordsAt (wds w.val) a.val) ⦄ := by
  unfold opening.element opening.element_loop
  have hW : e.E.WORDS.val = nw := by simpa [e.E.WORDS] using WORDS_val
  refine WP.spec_bind (Rust.fill_loop _ (fun j x => wd x = (wds w.val).getD (a.val + j) 0) 0#usize e.E.WORDS _ (by simp)
    (by rw [hW]; rfl) ?_ ?_) fun r hr => (WP.spec_ok _).2 (ofWords_eq fun l hl => hr.1 l (by simp) (hW ▸ hl))
  · intro i it it' x _ hi e _ _
    simp only [opening.element_loop.body, e, bind_tc_ok]
    have hi' : i.val < nw := hW ▸ hi
    have : a.val + i.val < w.val.length := by scalar_tac
    step as ⟨k, hk⟩
    step as ⟨z, hz⟩
    have : i.val < x.length := by simpa using hi'
    step as ⟨u, hu⟩
    exact ⟨z, by simp [wds, hz, hk, *], by rw [hu]⟩
  · intro it it' x e
    simp only [opening.element_loop.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 rfl
theorem elements_spec (w : Slice U64) (a k : Usize) (ha : a.val + nw * k.val ≤ w.length) :
    opening.elements w a k ⦃ r => Pt IsL r.val k.val fun j => ofWords (wordsAt (wds w.val) (a.val + nw * j)) ⦄ := by
  unfold opening.elements opening.elements_loop
  have hW : e.E.WORDS.val = nw := by simpa [e.E.WORDS] using WORDS_val
  refine push_pt0 _ _ _ _ rfl _ rfl ?_ ?_
  · intro i it it' v hi e hv
    simp only [opening.elements_loop.body, e, bind_tc_ok]
    have h1 : nw * i.val + nw ≤ nw * k.val := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi
    have h2 : w.length ≤ Usize.max := by scalar_tac
    have := hW ▸ (show nw * i.val ≤ Usize.max by omega)
    step as ⟨b, hb⟩
    rw [hW] at hb
    have : a.val + b.val ≤ Usize.max := by omega
    step as ⟨d, hd⟩
    step with element_spec w d (by omega) as ⟨x, hx⟩
    step as ⟨u, hu⟩
    exact ⟨x, u, rfl, hu, by rw [IsL, hx, hd, hb]⟩
  · intro it it' v e
    simp only [opening.elements_loop.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 rfl
theorem fold_elements_spec (rows : Slice U64) (count : Usize) (ws : Slice e.E) (h : Pt IsL ws.val n p)
    (hr : count.val * (nw * n) ≤ rows.length) : opening.fold_elements rows count ws ⦃ r =>
      Pt IsL r.val count.val fun i => ∑ k ∈ range n, p k * ofWords (wordsAt (wds rows.val) (nw * n * i + nw * k)) ⦄ := by
  unfold opening.fold_elements opening.fold_elements_loop
  have hl : ws.len.val = n := by simpa using h.1
  have hW : e.E.WORDS.val = nw := by simpa [e.E.WORDS] using WORDS_val
  refine push_pt0 _ _ _ _ rfl _ rfl ?_ ?_
  · intro i it it' v hi e hv
    simp only [opening.fold_elements_loop.body, e, bind_tc_ok]
    have h1 : nw * n * i.val + nw * n ≤ rows.length := by
      rw [← Nat.mul_succ, Nat.mul_comm]; exact (Nat.mul_le_mul_right _ hi).trans hr
    have h2 : rows.length ≤ Usize.max := by scalar_tac
    have := hW ▸ hl ▸ (show nw * n ≤ Usize.max by omega)
    step as ⟨b, hb⟩
    rw [hW, hl] at hb
    have : b.val * i.val ≤ Usize.max := by rw [hb]; omega
    step as ⟨d, hd⟩
    step with elements_spec rows d ws.len (by rw [hd, hb, hl]; exact h1) as ⟨x, hx⟩
    step with dot_spec x.deref ws hx.deref h as ⟨z, hz⟩
    step as ⟨u, hu⟩
    refine ⟨z, u, rfl, hu, ?_⟩
    rw [IsL, hz, hl, min_self, hd, hb]
    exact sum_congr rfl fun k _ => mul_comm _ _
  · intro it it' v e
    simp only [opening.fold_elements_loop.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 rfl
theorem getD_row (l : List Word) (a w k : ℕ) (h : k < w) : ((l.drop a).take w).getD k 0 = l.getD (a + k) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_take, h]

variable [X : Ext] {c : Ctx}
theorem commitment_spec {g : opening.Group} {G : Flat203.Group L} (h : GroupIs y g G) {ly : pins.Layout} (hy : LayoutIs ly y)
    (tree : U8) (ht : 0 < tree.val ∧ tree.val < 16) (root) (slots : Usize) (hs : 1 ≤ slots.val ∧ slots.val ≤ 2 ^ y.slotBits)
    (code : Array Usize 2#usize) (hc : CodeOk y.rows code.val[0]!.val code.val[1]!.val) :
    g.commitment tree root ly slots code ⦃ r => CommitIs c r
      (G.commit (F := c.F) y tree.val (fn root) slots.val code.val[0]!.val code.val[1]!.val) ⦄ := by
  unfold opening.Group.commitment
  step with group_weights_spec h hy slots hs as ⟨w, hw⟩
  step with log_rows_spec hy as ⟨s, hs'⟩
  simp (disch := decide) only [index_eq, bind_tc_ok, WP.spec_ok]
  exact ⟨rfl, ht.1.ne', rfl, hs', rfl, rfl, by simpa [Flat203.Commit.width, Flat203.Group.commit, ht.2] using hw.1, hw, hc,
    listed_small hy hs⟩
theorem depth_spec {x : opening.Commitment} {t} (h : CommitIs c x t) : x.depth ⦃ r => r.val = t.depth (F := c.F) ⦄ := by
  unfold opening.Commitment.depth Flat203.Commit.depth
  have := h.code.2.1
  have h1 := h.size
  have h2 := h.rate
  step as ⟨r, hr⟩
  omega
theorem tape_whole : (tape c).whole = nw := rfl
theorem tape_big : (tape c).big = ofWords := rfl
theorem CommitIs.width_le {x : opening.Commitment} {t} (h : CommitIs c x t) : 1 ≤ x.width.val ∧ x.width.val ≤ 2 ^ 14 := by
  have := h.count
  rw [h.width]
  unfold Flat203.Commit.width
  rw [tape_whole]
  simp only [nw]
  split_ifs <;> omega

theorem set_folded_spec {x : opening.Set} {a} (h : AskedIs c x a) :
    (if x.to.tree < aggregate_hash.frame.LEVEL_0 then opening.plain.fold_words x.rows.deref x.distinct.len x.to.weights.deref
      else opening.fold_elements x.rows.deref x.distinct.len x.to.weights.deref) ⦃ r => Pt IsL r.val x.distinct.length fun i =>
        (a.on (F := c.F)).fold (F := c.F) (tape c) (((a.rows (F := c.F)).drop (x.to.width.val * i)).take x.to.width.val) ⦄ := by
  have hw := h.on.width
  have hl : x.rows.val.length = x.distinct.val.length * x.to.width.val := h.length
  have h16 : aggregate_hash.frame.LEVEL_0.val = 16 := by simp [aggregate_hash.frame.LEVEL_0]
  have ht := h.on.tree
  unfold Flat203.Commit.width at hw
  unfold Flat203.Commit.fold
  split
  · have c1 : (a.on (F := c.F)).tree (F := c.F) < 16 := by scalar_tac
    rw [if_pos c1] at hw
    refine WP.spec_mono (fold_words_spec _ _ _ h.on.weights.deref (by simp [hl, hw])) fun r hr => ?_
    refine (by simpa using hr : Pt IsL r.val x.distinct.length _).congr fun i _ => sum_congr rfl fun k hk => ?_
    rw [if_pos c1, getD_row _ _ _ _ (hw ▸ mem_range.1 hk), hw, ← h.rows, List.getD_eq_getElem?_getD]
    rfl
  · have c1 : ¬ (a.on (F := c.F)).tree (F := c.F) < 16 := by scalar_tac
    rw [if_neg c1, tape_whole] at hw
    refine WP.spec_mono (fold_elements_spec _ _ _ h.on.weights.deref (by simp [hl, hw])) fun r hr => ?_
    refine (by simpa using hr : Pt IsL r.val x.distinct.length _).congr fun i _ => sum_congr rfl fun k hk => ?_
    rw [if_neg c1, tape_big, tape_whole]
    refine congrArg _ (ofWords_eq fun l hl' => ?_)
    have : nw * k + l < x.to.width.val := by
      have := Nat.mul_le_mul_left nw (Nat.succ_le_of_lt (mem_range.1 hk))
      rw [hw]; rw [Nat.mul_succ] at this; omega
    simp only [wordsAt]
    rw [getD_row _ _ _ _ this, hw, ← h.rows, Nat.add_assoc]
theorem value_spec {x : opening.Set} {a} (h : AskedIs c x a) : x.value ⦃ r => toL r = a.value (F := c.F) (tape c) ⦄ := by
  unfold opening.Set.value
  step with set_folded_spec h as ⟨f, hf⟩
  have hq : x.queries.val.length = (a.xs (F := c.F)).length := by rw [← h.queries, List.length_map]
  have key : x.picked f.deref ⦃ r => Pt IsL r.val (a.xs (F := c.F)).length fun q =>
      (a.on (F := c.F)).fold (F := c.F) (tape c) (a.row (F := c.F) (tape c) ((a.xs (F := c.F)).getD q 0)) ⦄ := by
    unfold opening.Set.picked opening.Set.picked_loop
    refine push_pt0 _ _ _ _ (by simpa using hq) _ rfl ?_ ?_
    · intro i it it' v hi e hv
      simp only [opening.Set.picked_loop.body, e, bind_tc_ok]
      have hi' : i.val < x.queries.val.length := hq ▸ hi
      step as ⟨u, hu⟩
      have eu : (a.xs (F := c.F)).getD i.val 0 = u.val := by simp [← h.queries, hi', hu]
      have hd : x.distinct.deref.val.map (·.val) = Flat203.distinct (a.xs (F := c.F)) := by simpa using h.distinct
      step with rising_place_spec x.distinct.deref u (hd ▸ distinct_sorted _) (by
        rw [hd, mem_distinct, ← eu, List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _) as ⟨k, hk, hk'⟩
      step with slice_get hf.deref k (by simpa using hk') as ⟨z, hz⟩
      step as ⟨w, hw⟩
      exact ⟨z, w, rfl, hw, by rw [IsL, hz, eu, hk, hd, h.on.width]; rfl⟩
    · intro it it' v e
      simp only [opening.Set.picked_loop.body, e, bind_tc_ok]
      exact (WP.spec_ok _).2 rfl
  step with key as ⟨v, hv⟩
  step with falling_spec x.gamma _ hv.deref as ⟨z, hz⟩
  step as ⟨r, hr⟩
  rw [hr, hz, h.gamma, h.last]; rfl
theorem set_weight_spec {x : opening.Set} {a} (h : AskedIs c x a) (pt : Slice e.E) (hp : Pt IsL pt.val n p)
    (hn : (a.on (F := c.F)).size (F := c.F) ≤ n) : x.weight pt ⦃ r => toL r = a.weight (F := c.F) p ⦄ := by
  unfold opening.Set.weight
  have hs := h.on.size
  have := h.on.code.2.1
  step with take_spec hp x.to.size (by omega) as ⟨s, hs'⟩
  step with row_weights_spec x.queries.deref s hs' (by omega) as ⟨v, hv⟩
  step with falling_spec x.gamma _ hv.deref as ⟨z, hz⟩
  step as ⟨r, hr⟩
  have hq : x.queries.deref.val.map (·.val) = a.xs (F := c.F) := by simpa using h.queries
  have hl : x.queries.deref.length = (a.xs (F := c.F)).length := by rw [← hq, List.length_map]
  rw [hr, hz, h.gamma, h.last, hq, hl, hs]; rfl
/-- Under this start, the code's test on a set is the test on its root. -/
def RootsOk (c : Ctx) (start : oracle.plain.keyed.Start) : Prop :=
  ∀ (x : opening.Set) a, AskedIs c x a → x.opens start ⦃ b => b = true ↔ a.Opens (F := c.F) c.g (tape c) ⦄
theorem opens_spec {start : oracle.plain.keyed.Start} (h : ∀ tree : U8, tree.val ≠ 0 → StartIs c start tree) :
    RootsOk c start := by
  intro x a ha
  unfold opening.Set.opens
  step with depth_spec ha.on as ⟨d, hd⟩
  have hw := ha.on.width_le
  have hc := ha.on.code
  have hdist : x.distinct.deref.val.map (·.val) = Flat203.distinct (a.xs (F := c.F)) := by simpa using ha.distinct
  have hlen : x.distinct.deref.val.length ≤ 128 := by
    have h1 := congrArg List.length hdist
    have h2 := distinct_length (a.xs (F := c.F))
    have h3 := congrArg List.length ha.queries
    have h4 : x.queries.val.length = x.to.queries.val := ha.asked
    have h5 := ha.on.queries
    have := hc.2.2.2
    rw [List.length_map] at h1 h3
    omega
  step with root_spec (h x.to.tree (ha.on.tree ▸ ha.on.pos)) d x.distinct.deref x.rows.deref x.to.width x.siblings.deref
    (by rw [hd]; have := hc.2.1; unfold Flat203.Commit.depth; omega) (by omega) (by omega)
    (show (x.distinct.deref.val.map (·.val)).IsChain _ from hdist ▸ (distinct_sorted _).isChain)
    (by simpa using ha.length) as ⟨o, ho⟩
  have key : o = some x.to.root ↔ a.Opens (F := c.F) c.g (tape c) := by
    rw [ho]
    show Flat203.Opens (F := c.F) _ _ _ _ (x.distinct.deref.val.map (·.val)) _ _ _ ↔ _
    rw [hdist, hd, ha.on.tree, ha.on.width, ha.on.root, show wds x.rows.deref.val = _ by simpa using ha.rows,
      show wds x.siblings.deref.val = _ by simpa using ha.sibs]
    rfl
  rw [← key]
  rcases o with _ | root
  · simp
  · obtain ⟨r, hr, h'⟩ := WP.spec_imp_exists (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU64
      (Array.to_slice root) (Array.to_slice x.to.root) fun x y => by simp)
    have : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU64 root x.to.root = ok r := by
      rw [← hr]; simp [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq]
    simp only [this, WP.spec_ok, h', Slice.eq_iff, Option.some.injEq]
    exact ⟨fun h => Aeneas.Std.Array.ext _ _ (by simpa using h), fun h => by rw [h]⟩

end Refine.FlatRegistered.Code
