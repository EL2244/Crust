import Refine.GlazeProof.Proof.Prover.Commit
/-! # The block -/
noncomputable section
namespace Refine.Glaze.Safe
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_proof Refine.Glaze.Argument
open Mldsa (Took Gives)
variable {l : relation.Layout} {L : Level}

@[step] theorem set_safe (w : Slice Fps) (block i : Usize) (x) (a : ℕ) (h : LayoutIs l) (hb : Blk block a) (hw : Mx w.val 146 16)
    (hi : a + i.val / 16 < 146) : relation.set l w block i x ⦃ r => Mx r.val 146 16 ⦄div := by
  unfold relation.set
  refine dspec_bind' (total (at_blk h hb i) fun _ q => q) ?_
  rintro ⟨r, c⟩ q
  obtain ⟨q1, q2⟩ : r.val = a + i.val / 16 ∧ c.val = i.val % 16 := Prod.mk.inj q
  simp only [uncurry_apply_pair]
  have := hw.1
  step as ⟨xy, _, mv, hb⟩; obtain ⟨v, back⟩ := xy; simp only [uncurry_apply_pair] at *
  have := hw.2 v mv
  step as ⟨xy, _, _, hb'⟩; obtain ⟨u, back'⟩ := xy; simp only [uncurry_apply_pair] at *
  exact .ret (hb _ ▸ hw.set _ (by rw [hb', List.length_set]; exact hw.2 v mv))
@[step] theorem put_digits_safe (w : Slice Fps) (block i : Usize) (ds : Slice I64) (a : ℕ) (h : LayoutIs l) (hb : Blk block a)
    (hw : Mx w.val 146 16) (hi : 16 * a + i.val + ds.val.length ≤ 16 * 146) :
    relation.put_digits l w block i ds ⦃ r => Mx r.val 146 16 ⦄div := by
  unfold relation.put_digits relation.put_digits_loop
  refine dspan _ (fun _ s => Mx s.val 146 16)
    _ _ _ _ (by sizes) (by sizes) (fun i _ it' w ha hi e hI => ?_) fun _ _ w e hI => by
      simp only [relation.put_digits_loop.body, e, plain] at hI ⊢; sizes
  simp only [relation.put_digits_loop.body, e, plain] at hI ⊢
  onward
@[step] theorem key_span (h : LayoutIs l) : relation.Layout.key_rows l ⦃ r => r.start.val = 69 ∧ r.end.val = 102 ⦄div := by
  unfold relation.Layout.key_rows
  step with word_at _ _ h.first _ blkKV.1 as ⟨a, ha⟩
  step with word_at _ _ h.first _ blkDIGITS.1 as ⟨b, hb⟩
  exact .ret ⟨ha.trans blkKV.2, hb.trans blkDIGITS.2⟩
/-- The entries of kappa lie within five digits. -/
def Short (k : Std.Array I32 128#usize) : Prop := ∀ a ∈ k.val, |a.val| ≤ 29524
@[step] theorem key_rows_safe (k : Std.Array I32 128#usize) (h : LayoutIs l) :
    relation.key_rows l k ⦃ Good fun v => Mx v.val.val 33 16 ∧ Short k ⦄div := by
  unfold relation.key_rows; simp only [plain]
  have := vNK; have := h.kappa_digits; have := blkKV; have := blkKD
  have : relation.K0_DIGITS.val = 5 := by simp [relation.K0_DIGITS]
  have lk : k.val.length = 128 := k.property
  step as ⟨v, h1, _⟩; step as ⟨w, hw, _⟩
  rw [h1, h.s, h.rows] at hw
  unfold relation.key_rows_loop0
  refine dspan _ (fun n s => s.val.val.length ≤ 3 * n + 2 ∧ (n = 0 → s.val.val.length = 0) ∧
    ∀ j (h : j < k.val.length), j < n → |k.val[j].val| ≤ 29524)
    _ _ _ _ (by sizes) (by sizes) (fun i _ it' ds ha hi e hI => ?_) (fun _ _ ds e hI => ?_) <;>
    simp only [relation.key_rows_loop0.body, e, plain] at hI ⊢
  · refine dspec_bind' (Pₘ := fun m => i.val = 0 ∧ m.val = 5 ∨ 0 < i.val ∧ m.val = 3) (by split <;> exact .ret (by scalar_tac)) fun m hm => ?_
    step as ⟨a, ea⟩
    obtain ⟨c1, c2⟩ := cast_small a
    step with balanced_safe _ m (c1 ▸ c2) (by omega) as ⟨o, ho⟩
    refine try_or (fun d q => ?_) (by simp)
    obtain ⟨q, b⟩ := ho d q
    obtain ⟨i1, i2, i3⟩ := hI
    have : ds.val.val.length + d.val.val.length ≤ 3 * (i.val + 1) + 2 := by omega
    step with extend_spec' core.clone.CloneI64 (fun _ => rfl) ds.val d.val.slice (by scalar_tac) as ⟨r, hr⟩
    refine .ret (turn_cont.2 ⟨by simpa [hr] using this, by omega, fun j h h' => ?_⟩)
    rcases Nat.lt_succ_iff_lt_or_eq.1 h' with q | rfl
    · exact i3 j h q
    · rw [c1, ea] at b; refine b.trans ?_
      rcases hm with ⟨-, q⟩ | ⟨-, q⟩ <;> rw [q] <;> decide
  · refine dspec_bind' (Pₘ := fun s => Mx s.val.val 146 16) ?_ fun w hw => ?_
    · unfold relation.key_rows_loop0_loop0
      refine dspan _ (fun _ s => Mx s.val.val 146 16)
        _ _ _ _ (by sizes) (by sizes) (fun i _ it' w ha hi e hI => ?_) fun _ _ w e hI => by
          simp only [relation.key_rows_loop0_loop0.body, e, plain] at hI ⊢; sizes
      simp only [relation.key_rows_loop0_loop0.body, e, plain] at hI ⊢
      step; step
      step with set_safe w.val.slice _ i _ 69 h blkKV hI (by omega) as ⟨r, hr⟩
      exact .ret (turn_cont.2 hr)
    step with put_digits_safe w.val.slice _ 0#usize ds.val.slice 77 h blkKD hw (by have := hI.1; simp; omega) as ⟨r, hr⟩
    step with word_at _ _ h.count _ blkKV.1 as ⟨a, ha⟩
    step with word_at _ _ h.count _ blkKD.1 as ⟨b, hb⟩
    have ha : a.val = 8 := by simpa [relation.KV] using ha
    have hb : b.val = 25 := by simpa [relation.KD] using hb
    step
    refine dspec_bind' (key_span h) ?_
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    refine dspec_bind' (Pₘ := fun s => Mx s.val.val 33 16) ?_ fun r hr => .ret ⟨hr, fun a m => ?_⟩
    · unfold relation.key_rows_loop0_loop1
      dsimp only at hx hy
      have := hr.1
      refine dspan _ (fun n s => Mx s.val.val (n - 69) 16)
        _ _ _ _ (by sizes) (by rw [hx]; exact Mx.nil _) (fun i _ it' z ha hi e hI => ?_) fun _ _ z e hI => by
          simp only [relation.key_rows_loop0_loop1.body, e, plain] at hI ⊢; sizes
      simp only [relation.key_rows_loop0_loop1.body, e, plain] at hI ⊢
      have := hI.1
      step as ⟨u, _, mu⟩; step as ⟨u', hu⟩; step as ⟨z', hz⟩
      exact .ret (turn_cont.2 (by rw [hz, show i.val + 1 - 69 = i.val - 69 + 1 by omega]; exact hI.push (hu ▸ hr.2 u mu)))
    · obtain ⟨j, q, rfl⟩ := List.getElem_of_mem m
      exact hI.2.2 j q (by omega)
theorem row_poly_safe (fr : lppc.Frame) (a b : Slice field.Fp) (n) (h : Based fr.rows n) (q : a.val.length + b.val.length ≤ n) (hn : n ≤ 64) :
    lppc.Frame.row_poly fr a b ⦃ r => r.val.length = n ⦄div := by
  unfold lppc.Frame.row_poly; simp only [plain]
  step; step as ⟨x, hx⟩; step as ⟨y, hy⟩
  exact coeffs_safe _ _ n h (by simpa [hx, hy] using q)
@[step] theorem hasher_safe (s : Slice U8) (n : Usize) (h : 0 < s.val.length) (h' : s.val.length < 2 ^ 32) (hn : n.val ≤ 64) :
    hash.Hasher.new s n ⦃ Fit ⦄div := by
  unfold hash.Hasher.new
  onward
@[step] theorem block_digest_safe (su : proof.Setup) (c : Slice U8) (root test) (h : su.p.hash_bytes.val ≤ 64) (hc : c.val.length < 2 ^ 30) :
    proof.block_digest su c root test ⦃ _ => True ⦄div := by
  unfold proof.block_digest
  onward
theorem partner {α β : Type} {R : α → β → Prop} {a b} (h : List.Forall₂ R a b) {x} (m : x ∈ a) : ∃ y, R x y := by
  obtain ⟨i, q, rfl⟩ := List.getElem_of_mem m
  exact ⟨_, h.get q (h.length_eq ▸ q)⟩
theorem Mx.of {v : List Fps} {x r c} (h : Rows v x) (s : Sized x r c) : Mx v r c :=
  ⟨h.length_eq.trans s.1, fun u m => by
    obtain ⟨i, q, rfl⟩ := List.getElem_of_mem m
    exact (List.Forall₂.get h q (h.length_eq ▸ q)).length.trans (s.2 _ (List.get_mem ..))⟩
/-- The first n polynomials fit their degree bounds. -/
def First (p : List Fps) (L : Level) (n : ℕ) : Prop := p.length = n ∧ ∀ j (h : j < p.length), p[j].val.length = L.degree j + 1
theorem First.push {p n} (a : First p L n) {w : Fps} (b : w.val.length = L.degree n + 1) : First (p ++ [w]) L (n + 1) :=
  ⟨by simp [a.1], fun j hj => by
    by_cases q : j < p.length
    · rw [List.getElem_append_left q]; exact a.2 j q
    · obtain rfl : j = n := by have := a.1; simp at hj; omega
      rw [List.getElem_append_right (by omega)]; simpa using b⟩
/-- The lengths of a block. -/
structure Block (b : proof.BlockState) (L : Level) : Prop where
  (mask : Mx b.mask.val.val 146 16) (polys : Bounded b.polys.val.val L) (batch : Whole b.batch L)
  (test : b.batch.test.val.length = L.tests * (L.nc + L.queries))
theorem block_of_rows_safe (su) (h : Ready su L) (c : Slice U8) (hc : c.val.length < 2 ^ 30) (s) (key : Slice Fps) (hk : Mx key.val 33 16) :
    proof.block_of_rows su c s key none ⦃ Good fun b => Block b L ⦄div := by
  unfold proof.block_of_rows; simp only [plain]
  have := numbers h.level; have hl := h.layout; have := hl.rows; have := h.p.lp; have := h.p.rho; have := h.p.s; have := h.p.hash
  have := h.frame.d1; have := h.frame.dgl; have := h.omega.1
  have : L.d1 < 200 ∧ L.d2 < 200 := by simp only [Level.d1, Level.d2, Level.dRow]; omega
  step as ⟨c0, _⟩
  refine dspec_bind' (mask_safe su L h.toSetupIs c0 ‹_›) ?_
  rintro ⟨m, c1⟩ ⟨⟨hm, -⟩, hc1⟩
  simp only [uncurry_apply_pair] at *
  step as ⟨r, r1, _⟩; step as ⟨r', _, r2⟩
  refine dspec_bind' (Pₘ := fun x => x.1 = su.p ∧ Live x.2.1 ∧ First x.2.2.val.val L 146) ?_ ?_
  · unfold proof.block_of_rows_loop0
    refine dspan _ (fun k s => Live s.1 ∧ First s.2.val.val L k)
      _ _ _ _ (by sizes) (by exact ⟨hc1, rfl, nofun⟩) (fun i _ it' ⟨c, p⟩ ha hi e hI => ?_) fun _ _ ⟨c, p⟩ e hI => by
        simp only [proof.block_of_rows_loop0.body, e, plain] at hI ⊢; sizes
    simp only [proof.block_of_rows_loop0.body, e, plain] at hI ⊢
    have := hk.1; have := hm.1; have := hI.2.1; have := hI.1
    refine dspec_bind' (Pₘ := fun v => v.1 = it' ∧ v.2.val.length = 16) ?_ ?_
    · have := hk.2; have := hm.2
      split
      · split <;> onward
      · onward
    rintro ⟨_, v⟩ ⟨rfl, hv⟩
    simp only [uncurry_apply_pair] at *
    step as ⟨xy, hx, hc2⟩; obtain ⟨x, c2⟩ := xy; simp only [uncurry_apply_pair] at *
    step with row_poly_safe _ v.slice x.slice _ h.rows (by simp; omega) (by omega) as ⟨q, hq⟩
    step as ⟨p', hp⟩
    exact .ret (turn_cont.2 ⟨hc2, hp ▸ hI.2.push (by rw [hq, Level.degree, if_pos (by omega), Level.dRow]; omega)⟩)
  rintro ⟨_, c2, p⟩ ⟨rfl, hc2, hp⟩
  simp only [uncurry_apply_pair] at *
  refine dspec_bind' (Pₘ := fun x => x.1 = su.frame ∧ Live x.2.1 ∧ First x.2.2.val.val L (146 + L.reps)) ?_ ?_
  · unfold proof.block_of_rows_loop1
    refine dspan _ (fun k s => Live s.1 ∧ First s.2.val.val L (146 + k))
      _ _ _ _ (by sizes) (by sizes) (fun i _ it' ⟨c, p⟩ ha hi e hI => ?_) fun _ _ ⟨c, p⟩ e hI => by
        simp only [proof.block_of_rows_loop1.body, e, plain] at hI ⊢; sizes
    simp only [proof.block_of_rows_loop1.body, e, plain] at hI ⊢
    have := hI.2.1; have := hI.1
    step
    step as ⟨xy, hx, hc2⟩; obtain ⟨x, c2⟩ := xy; simp only [uncurry_apply_pair] at *
    step as ⟨p', hp⟩
    exact .ret (turn_cont.2 ⟨hc2, hp ▸ hI.2.push (by rw [hx, Level.degree, if_neg (by omega), if_pos (by omega)]; omega)⟩)
  rintro ⟨_, c3, p⟩ ⟨rfl, hc3, hp⟩
  simp only [uncurry_apply_pair] at *
  step; step as ⟨inv⟩
  refine dspec_bind' (Pₘ := fun x => Live x.1 ∧ First x.2.val.val L L.polys) ?_ ?_
  · unfold proof.block_of_rows_loop2
    refine dspan _ (fun k s => s.1 = su.frame ∧ Live s.2.1 ∧ First s.2.2.val.val L (146 + L.reps + k))
      _ _ _ _ (by sizes) (by sizes) (fun i _ it' ⟨fr, c, p⟩ ha hi e hI => ?_) fun _ _ ⟨fr, c, p⟩ e hI => by
        simp only [proof.block_of_rows_loop2.body, e, plain] at hI ⊢; exact ⟨hI.2.1, by rw [Level.polys, show 146 + 2 * L.reps = 146 + L.reps + su.p.rho.val by omega]; exact hI.2.2⟩
    simp only [proof.block_of_rows_loop2.body, e, plain] at hI ⊢
    obtain ⟨rfl, i1, i2⟩ := hI
    have := i2.1
    step
    step as ⟨xy, hx, hc2⟩; obtain ⟨x, c2⟩ := xy; simp only [uncurry_apply_pair] at *
    refine dspec_bind' (Pₘ := fun x => x.1 = su.frame.omega) ?_ ?_
    · unfold proof.block_of_rows_loop2_loop0
      refine dspan _ (fun _ _ => True)
        _ _ _ _ (by sizes) (by sizes) (fun i _ it' y ha hi e hI => ?_) fun _ _ y e hI => by
          simp only [proof.block_of_rows_loop2_loop0.body, e, plain] at hI ⊢
      simp only [proof.block_of_rows_loop2_loop0.body, e, plain] at hI ⊢
      onward
    rintro ⟨_, y⟩ rfl
    simp only [uncurry_apply_pair]
    step as ⟨xy, _, _, hb⟩; obtain ⟨f, back⟩ := xy; simp only [uncurry_apply_pair] at *
    step; step; step as ⟨p', hp⟩
    exact .ret (turn_cont.2 ⟨rfl, hc2, hp ▸ i2.push (by
      rw [hb, List.length_set, hx, Level.degree, if_neg (by omega), if_neg (by omega)]; omega)⟩)
  rintro ⟨c4, p⟩ ⟨hc4, hp⟩
  simp only [uncurry_apply_pair] at *
  step with hashers_safe su L h.p (small h.level) c hc as ⟨k, k1, k2, k3⟩
  refine dspec_bind' (commit_safe h.level h.shape h.lvcs p.val.slice hp c4 hc4 k ⟨k1, k2, k3⟩) ?_
  rintro ⟨b, _⟩ hb
  simp only [uncurry_apply_pair] at *
  step with partly (block_gamma_runs su L (small h.level) h.toSetupIs c hc b.root) fun _ _ m q => Mx.of q (matrix_sized m) as ⟨g, hg⟩
  step with set_test_safe h.level h.shape b hb g.slice hg as ⟨b', b1, b2⟩
  step
  exact .ret ⟨hm, hp, b1, b2⟩
theorem block_state_safe (su) (h : Ready su L) (c : Slice U8) (hc : c.val.length < 2 ^ 30) (s k) :
    proof.block_state su c s k none ⦃ Good fun b => Block b L ⦄div := by
  unfold proof.block_state; simp only [plain]
  have := h.layout
  step as ⟨r, hr⟩; step as ⟨r1, hr1⟩
  exact try_res (hr1 _ hr) (fun z hz => block_of_rows_safe su h c hc s _ hz.1) (by simp)
theorem block_commit_safe (p) (c : Slice U8) (hc : c.val.length < 2 ^ 30) (s k) : proof.block_commit_body p c s k ⦃ _ => True ⦄div := by
  unfold proof.block_commit_body
  step as ⟨r, hr⟩
  refine try_res hr (fun su ⟨_, L, h⟩ => ?_) (by simp)
  step with block_state_safe su h c hc s k as ⟨b, hb⟩
  exact try_res hb (fun _ _ => .ret trivial) (by simp)
theorem leaf_safe (p) (c : Slice U8) (hc : c.val.length < 2 ^ 30) (s x) (hx : BeforeOk x) :
    proof.leaf_body p c s x ⦃ Good fun v => Words v.val 1035 ∧ Fits x ⦄div := by
  unfold proof.leaf_body
  step as ⟨r, hr⟩
  exact try_res hr (fun su ⟨_, L, h⟩ => leaf_at_safe su L h.toSetupIs c hc s x hx) (by simp)

end Refine.Glaze.Safe
