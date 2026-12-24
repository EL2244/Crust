import Refine.GlazeProof.Proof.Prover.Block
/-! # Openings, and the bytes of a proof -/
noncomputable section
namespace Refine.Glaze.Safe
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_proof Refine.Glaze.Argument
open Mldsa (Took Gives)
variable {sh : pcs.Shape} {L : Level}

/-- The nodes lie in a tree over 2^13 leaves, below its root. -/
def InTree (l : List (Usize × Usize)) : Prop := ∀ x ∈ l, x.1.val < 13 ∧ x.2.val < 2 ^ (13 - x.1.val)
theorem add_missing_safe (p : Slice Usize) (k : Usize) (out : alloc.vec.Vec (Usize × Usize)) (hk : k.val < 13) (hp : p.val.length ≤ 64)
    (hp' : ∀ x ∈ p.val, x.val < 2 ^ (13 - k.val)) (ho : InTree out.val) (hl : out.val.length ≤ 1000) :
    hash.add_missing p k out ⦃ r => InTree r.val ∧ r.val.length ≤ out.val.length + 64 ⦄div := by
  unfold hash.add_missing hash.add_missing_loop
  have s : Argument.Short p.val := ⟨hp, fun x m => (hp' x m).trans_le (Nat.pow_le_pow_right two_pos (by omega))⟩
  refine dloop _ (fun x => x.2.val ≤ p.val.length ∧ InTree x.1.val ∧ x.1.val.length ≤ out.val.length + x.2.val) _ _ ⟨Nat.zero_le _, ho, le_rfl⟩ ?_
  rintro ⟨v, i⟩ ⟨h1, h2, h3⟩
  simp only [hash.add_missing_loop.body, lift, bind_tc_ok] at *
  split
  · step with siblings_spec p s i (by scalar_tac) as ⟨b, _, hb⟩
    split
    · have := hb ‹_›
      step as ⟨j, hj⟩
      exact .ret ⟨by dsimp only; omega, h2, by dsimp only; omega⟩
    · step as ⟨u, _, mu⟩; step as ⟨v1, hv⟩; step as ⟨j, hj⟩
      refine .ret ⟨by dsimp only; scalar_tac, fun x m => ?_, by simp [hv]; omega⟩
      refine (List.mem_append.1 (hv ▸ m)).elim (h2 x) fun m => List.mem_singleton.1 m ▸ ⟨hk, ?_⟩
      simpa using Nat.xor_lt_two_pow (hp' u mu) (Nat.one_lt_two_pow (by omega))
  · exact .ret ⟨h2, by omega⟩
theorem wanted_safe (p : Slice Usize) (k : U32) (hp : Argument.Short p.val) (hk : k.val = 13) :
    hash.wanted p k ⦃ r => InTree r.val ∧ r.val.length ≤ 832 ⦄div := by
  unfold hash.wanted; simp only [plain]
  step with alloc.slice.Slice.to_vec_spec core.clone.CloneUsize p (fun _ _ => rfl) as ⟨v, hv⟩
  have : (UScalar.cast .Usize k).val = 13 := by scalar_tac
  unfold hash.wanted_loop
  refine dspan _ (fun n s => (s.1.val.length ≤ 64 ∧ ∀ x ∈ s.1.val, x.val < 2 ^ (13 - n)) ∧ InTree s.2.val ∧ s.2.val.length ≤ 64 * n)
    _ _ _ _ (by sizes) (by subst hv; exact ⟨hp, nofun, le_rfl⟩) (fun i _ it' ⟨q, o⟩ ha hi e hI => ?_) fun _ _ ⟨q, o⟩ e hI => by
      simp only [hash.wanted_loop.body, e, plain] at hI ⊢; sizes
  simp only [hash.wanted_loop.body, e, plain] at hI ⊢
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hI
  step with add_missing_safe q.slice i o (by omega) h1 h2 h3 (by omega) as ⟨o', o1, o2⟩
  step with parents_spec q.slice ⟨h1, fun x m => (h2 x m).trans_le (Nat.pow_le_pow_right two_pos (by omega))⟩ as ⟨q', hq⟩
  have := Short.ups (k := 13 - (i.val + 1)) hq h1 (by rwa [show 13 - (i.val + 1) + 1 = 13 - i.val by omega])
  exact .ret (turn_cont.2 ⟨this.1, this.2, o1, by dsimp only; omega⟩)
theorem tree_open_safe (t : hash.Tree) (h : Levels t.levels.val 14) (p : Slice Usize) (hp : Argument.Short p.val) :
    hash.Tree.open t p ⦃ r => r.val.length ≤ 832 ⦄div := by
  unfold hash.Tree.open; simp only [plain]
  have := h.1
  step as ⟨i, hi⟩
  step with wanted_safe p (UScalar.cast .U32 i) hp (by scalar_tac) as ⟨w, w1, w2⟩
  unfold hash.Tree.open_loop
  refine dspan _ (fun n s => s.val.length = n)
    _ _ _ _ (by sizes) (by sizes) (fun i _ it' o ha hi e hI => ?_) fun _ _ o e hI => by
      simp only [hash.Tree.open_loop.body, e, plain] at hI ⊢; sizes
  simp only [hash.Tree.open_loop.body, e, plain] at hI ⊢
  step as ⟨xy, e1, m⟩; obtain ⟨a, b⟩ := xy; simp only [uncurry_apply_pair] at *
  have := w1 _ m
  step as ⟨u, hu, _⟩
  step as ⟨xy, e2, _⟩; obtain ⟨a', b'⟩ := xy; simp only [uncurry_apply_pair] at *
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (e1.trans e2.symm)
  have : u.val.length = 2 ^ (13 - a.val) := hu ▸ h.2 _ _
  onward
@[step] theorem powers_safe (x) (n : Usize) (h : n.val ≤ 64) : pcs.powers x 0#usize n ⦃ r => r.val.length = n.val ⦄div := by
  unfold pcs.powers pcs.powers_loop
  step; step
  refine dspan _ (fun k s => s.1.val.length = k)
    _ _ _ _ (by sizes) (by sizes) (fun i _ it' ⟨o, t⟩ ha hi e hI => ?_) fun _ _ ⟨o, t⟩ e hI => by
      simp only [pcs.powers_loop.body, e, plain] at hI ⊢; sizes
  simp only [pcs.powers_loop.body, e, plain] at hI ⊢
  onward
theorem add_weighed_safe (out : Fps) (rows : Slice Fps) (n w : Usize) (x : Slice field.Fp) (h : Mx rows.val (4 * x.val.length) w.val)
    (hn : n.val ≤ 4 * w.val) (hx : x.val.length ≤ 64) (ho : out.val.length + n.val < 2 ^ 20) :
    pcs.add_weighed out rows n w x ⦃ r => r.val.length = out.val.length + n.val ⦄div := by
  unfold pcs.add_weighed pcs.add_weighed_loop
  refine dspan _ (fun k s => s.val.length = out.val.length + k)
    _ _ _ _ (by sizes) (by sizes) (fun i _ it' o ha hi e hI => ?_) fun _ _ o e hI => by
      simp only [pcs.add_weighed_loop.body, e, plain] at hI ⊢; sizes
  simp only [pcs.add_weighed_loop.body, e, plain] at hI ⊢
  step as ⟨k, hk⟩
  have : k.val < 4 := by rw [hk, Nat.div_lt_iff_lt_mul (by omega)]; omega
  have : k.val * x.val.length ≤ 3 * x.val.length := Nat.mul_le_mul_right _ (by omega)
  step as ⟨f, hf⟩; step as ⟨c, hc⟩
  have : c.val < w.val := hc ▸ Nat.mod_lt _ (by omega)
  refine dspec_bind' (Pₘ := fun _ => True) ?_ fun _ _ => by onward
  unfold pcs.weighed pcs.weighed_loop
  have := h.1
  refine dspan _ (fun _ _ => True)
    _ _ _ _ (by sizes) (by sizes) (fun i _ it' y ha hi e hI => ?_) fun _ _ y e hI => by
      simp only [pcs.weighed_loop.body, e, plain] at hI ⊢
  simp only [pcs.weighed_loop.body, e, plain] at hI ⊢
  step; step; step as ⟨u, _, mu⟩
  have := h.2 u mu
  onward
theorem evals_safe (m : L ∈ levels) (h : ShapeIs sh L) (b : pcs.Batch) (hb : Whole b L) (e : Slice field.Fp) (he : e.val.length ≤ 7) :
    pcs.Batch.evals b sh e ⦃ r => r.1.val.length ≤ 1792 ∧ r.2.val.length ≤ 896 ⦄div := by
  unfold pcs.Batch.evals pcs.Batch.evals_loop
  have := numbers m; have := h.mu; have := h.lp; have := h.nu; have := h.nc; have := h.beta; have := h.queries
  have : e.val.length * sh.nu.val ≤ 7 * sh.nu.val := Nat.mul_le_mul_right _ he
  step as ⟨layer, _⟩; step; step as ⟨n, hn⟩
  have : n.val * sh.queries.val ≤ 28 * sh.queries.val := Nat.mul_le_mul_right _ (by scalar_tac)
  step
  refine dspan _ (fun k s => s.1.val.length ≤ 256 * k ∧ s.2.val.length ≤ 128 * k)
    _ _ _ _ (by sizes) (by sizes) (fun i _ it' ⟨v, u⟩ ha hi e hI => ?_) fun _ _ ⟨v, u⟩ e hI => by
      simp only [pcs.Batch.evals_loop.body, e, plain] at hI ⊢; sizes
  simp only [pcs.Batch.evals_loop.body, e, plain] at hI ⊢
  step; step as ⟨pw, hpw⟩
  have q : L.nr = 4 * pw.slice.val.length := by simp; omega
  step with add_weighed_safe v b.matrix.slice sh.nu sh.nc pw.slice (q ▸ h.nc ▸ hb.matrix) (by omega) (by simp; omega) (by scalar_tac) as ⟨v', _⟩
  step as ⟨n', hn'⟩
  step with add_weighed_safe u b.extra.slice n' sh.queries pw.slice (q ▸ h.queries ▸ hb.extra) (by scalar_tac) (by simp; omega) (by scalar_tac) as ⟨u', _⟩
  exact .ret (turn_cont.2 ⟨by scalar_tac, by scalar_tac⟩)
theorem values_at_safe (m : L ∈ levels) (h : ShapeIs sh L) (b : pcs.Batch) (hb : Whole b L) (p : Usize) (hp : p.val < 8192) :
    pcs.Batch.values_at b sh p ⦃ r => r.val.length = L.nr + L.tests ⦄div := by
  unfold pcs.Batch.values_at
  have := numbers m; have := h.nr; have := h.eta; have := hb.table
  step as ⟨w, hw⟩; step as ⟨e, he⟩
  split
  · simp_all
  have : (p.val + 1) * w.val ≤ 8192 * w.val := Nat.mul_le_mul_right _ (by omega)
  have : (p.val + 1) * w.val = p.val * w.val + w.val := Nat.succ_mul ..
  onward
theorem open_safe (m : L ∈ levels) (h : ShapeIs sh L) (b : pcs.Batch) (hb : Whole b L) (p : Slice Usize) (hp : Argument.Short p.val)
    (k : pcs.Hashers) (hk : k.salt.val = L.salt) :
    pcs.Batch.open b sh p k ⦃ r => r.1.val.length ≤ 64 * 64 ∧ r.2.1.val.length ≤ 64 * 32 ∧ r.2.2.val.length ≤ 832 ⦄div := by
  unfold pcs.Batch.open; simp only [deref_eq]
  have := numbers m; have := h.mu; have := h.lp; have := h.beta; have := hp.1; have := hb.salts
  have : p.val.length * k.salt.val ≤ 64 * k.salt.val := Nat.mul_le_mul_right _ hp.1
  step as ⟨layer, _⟩; step; step; step
  refine dspec_bind' (Pₘ := fun r => r.1 = b ∧ r.2.1.val.length ≤ 64 * 64 ∧ r.2.2.val.length ≤ 64 * 32) ?_ ?_
  swap
  · rintro ⟨_, c, s⟩ ⟨rfl, h1, h2⟩
    obtain ⟨t, e, ht⟩ := hb.tree
    simp only [uncurry_apply_pair] at *
    simp only [e]
    step with tree_open_safe t ht p hp as ⟨n, hn⟩
    exact .ret ⟨h1, h2, hn⟩
  unfold pcs.Batch.open_loop0
  refine dspan _ (fun n s => s.1.val.length = 64 * n ∧ s.2.val.length ≤ 32 * n)
    _ _ _ _ (by sizes) (by sizes) (fun i _ it' ⟨c, s⟩ ha hi e hI => ?_) fun _ _ ⟨c, s⟩ e hI => by
      simp only [pcs.Batch.open_loop0.body, e, plain] at hI ⊢; sizes
  simp only [pcs.Batch.open_loop0.body, e, plain] at hI ⊢
  step as ⟨x, _, mx⟩
  have := hp.2 x mx
  step with values_at_safe m h b hb x this as ⟨v, hv⟩
  refine dspec_bind' (Pₘ := fun r => r.val.length = c.val.length + 64) ?_ fun r hr => ?_
  · unfold pcs.Batch.open_loop0_loop0
    have hi' := hi; have := hI.1
    refine dspan _ (fun n s => s.val.length = c.val.length + 16 * n)
      _ _ _ _ (by sizes) (by sizes) (fun i _ it' o ha hi e hI => ?_) fun _ _ o e hI => by
        simp only [pcs.Batch.open_loop0_loop0.body, e, plain] at hI ⊢; sizes
    simp only [pcs.Batch.open_loop0_loop0.body, e, plain] at hI ⊢
    refine dspec_bind' (Pₘ := fun r => r.val.length = o.val.length + 16) ?_ fun r hr => .ret (turn_cont.2 (by omega))
    unfold pcs.Batch.open_loop0_loop0_loop0
    have : i.val * layer.val ≤ 3 * layer.val := Nat.mul_le_mul_right _ (by omega)
    have hi'' := hi; have hI' := hI
    refine dspan _ (fun n s => s.val.length = o.val.length + n)
      _ _ _ _ (by sizes) (by sizes) (fun i _ it' o' ha hi e hI => ?_) fun _ _ o' e hI => by
        simp only [pcs.Batch.open_loop0_loop0_loop0.body, e, plain] at hI ⊢; sizes
    simp only [pcs.Batch.open_loop0_loop0_loop0.body, e, plain] at hI ⊢
    onward
  have : (x.val + 1) * k.salt.val ≤ 8192 * k.salt.val := Nat.mul_le_mul_right _ (by omega)
  have : (x.val + 1) * k.salt.val = x.val * k.salt.val + k.salt.val := Nat.succ_mul ..
  onward

/-! ## The writer -/
/-- The bits that the writer has taken. -/
def taken (w : pack.Writer) : ℕ := 8 * w.out.val.length + w.held.val
@[step] theorem bits_safe (w : pack.Writer) (v) (n : U32) (h : w.held.val < 8) (hn : n.val ≤ 64) (ht : taken w < 2 ^ 27) :
    pack.Writer.bits w v n ⦃ r => r.held.val < 8 ∧ taken r = taken w + n.val ⦄div := by
  unfold pack.Writer.bits; simp only [plain]
  refine dspec_bind' (Pₘ := fun _ => True) ?_ fun _ _ => ?_
  · split
    · exact .ret trivial
    step as ⟨i, hi⟩
    have : 1 ≤ i.val := by
      rw [hi, Nat.one_shiftLeft, Nat.mod_eq_of_lt]; · exact Nat.one_le_two_pow
      simp only [U64.size, U64.numBits]; exact Nat.pow_lt_pow_right (by omega) (by scalar_tac)
    onward
  step; step as ⟨k, hk⟩
  refine dspec_bind' (Pₘ := fun x => x.2.2.val < 8 ∧ 8 * x.1.val.length + x.2.2.val = taken w + n.val) ?_ fun _ h => .ret h
  unfold pack.Writer.bits_loop
  refine dloop _ (fun x => 8 * x.1.val.length + x.2.2.val = taken w + n.val) _ _ (by simp only [taken]; omega) ?_
  rintro ⟨o, a, c⟩ h
  simp only [pack.Writer.bits_loop.body, lift, bind_tc_ok] at *
  onward
@[step] theorem fps_safe (w : pack.Writer) (v : Slice field.Fp) (h : w.held.val < 8) (ht : taken w + 44 * v.val.length < 2 ^ 27) :
    pack.Writer.fps w v ⦃ r => r.held.val < 8 ∧ taken r = taken w + 44 * v.val.length ⦄div := by
  unfold pack.Writer.fps pack.Writer.fps_loop
  have : field.BITS.val = 44 := by simp [field.BITS]
  refine dspan _ (fun k s => s.held.val < 8 ∧ taken s = taken w + 44 * k)
    _ _ _ _ (by sizes) (by sizes) (fun i _ it' x ha hi e hI => ?_) fun _ _ x e hI => by
      simp only [pack.Writer.fps_loop.body, e, plain] at hI ⊢; sizes
  simp only [pack.Writer.fps_loop.body, e, plain] at hI ⊢
  simp only [pack.Writer.fp, bind_assoc_eq]
  onward
@[step] theorem rows_out (w : pack.Writer) (v : Slice Fps) (h : w.held.val < 8) (hv : ∀ x ∈ v.val, x.val.length ≤ 256)
    (ht : taken w + 44 * 256 * v.val.length < 2 ^ 27) :
    pack.Writer.rows w v ⦃ r => r.held.val < 8 ∧ taken r ≤ taken w + 44 * 256 * v.val.length ⦄div := by
  unfold pack.Writer.rows pack.Writer.rows_loop
  refine dspan _ (fun k s => s.held.val < 8 ∧ taken s ≤ taken w + 44 * 256 * k)
    _ _ _ _ (by sizes) (by sizes) (fun i _ it' x ha hi e hI => ?_) fun _ _ x e hI => by
      simp only [pack.Writer.rows_loop.body, e, plain] at hI ⊢; sizes
  simp only [pack.Writer.rows_loop.body, e, plain] at hI ⊢
  step as ⟨u, _, mu⟩
  have := hv u mu
  onward
@[step] theorem bytes_safe (w : pack.Writer) (v : Slice U8) (h : w.held.val < 8) (ht : taken w + 8 * v.val.length < 2 ^ 27) :
    pack.Writer.bytes w v ⦃ r => r.held.val < 8 ∧ taken r = taken w + 8 * v.val.length ⦄div := by
  unfold pack.Writer.bytes pack.Writer.bytes_loop
  refine dspan _ (fun k s => s.held.val < 8 ∧ taken s = taken w + 8 * k)
    _ _ _ _ (by sizes) (by sizes) (fun i _ it' x ha hi e hI => ?_) fun _ _ x e hI => by
      simp only [pack.Writer.bytes_loop.body, e, plain] at hI ⊢; sizes
  simp only [pack.Writer.bytes_loop.body, e, plain] at hI ⊢
  onward
/-- Bounds on the parts of a proof. -/
structure Brief (m : proof.Message) : Prop where
  (test : m.test.val.length ≤ 4096) (post : m.post.val.length ≤ 4096) (v : m.v.val.length ≤ 4096) (vbar : m.vbar.val.length ≤ 4096)
  (cols : m.cols.val.length ≤ 4096) (salts : m.salts.val.length ≤ 4096) (nodes : m.nodes.val.length ≤ 4096)
  (q1 : m.q1.val.length ≤ 8 ∧ ∀ x ∈ m.q1.val, x.val.length ≤ 256) (q2 : m.q2.val.length ≤ 8 ∧ ∀ x ∈ m.q2.val, x.val.length ≤ 256)
theorem encode_safe (su : proof.Setup) (h : su.p.hash_bytes.val ≤ 64) (m) (hm : Brief m) : proof.encode su m ⦃ r => r.val.length < 2 ^ 24 ⦄div := by
  unfold proof.encode; simp only [plain]
  obtain ⟨_, _, _, _, _, _, _, ⟨_, q1⟩, ⟨_, q2⟩⟩ := hm
  refine dspec_bind' (Pₘ := fun w => w.held.val < 8 ∧ taken w = 0) (by
    simp [pack.Writer.new, pack.Writer.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default, taken,
      core.default.DefaultU32.default]; exact ⟨by decide, rfl⟩) fun w ⟨_, _⟩ => ?_
  iterate 4 step
  step with rows_out _ m.q1.slice ‹_› q1 (by simp_all; omega)
  step with rows_out _ m.q2.slice ‹_› q2 (by simp_all; omega)
  iterate 5 step
  step as ⟨w', w1, w2⟩
  have : taken w' ≤ 2 ^ 21 := by simp_all; omega
  refine dspec_bind' (Pₘ := fun r => taken r ≤ 2 ^ 21 + 512 * 4096) ?_ fun r hr => ?_
  · unfold proof.encode_loop
    refine dspan _ (fun k s => s.held.val < 8 ∧ taken s ≤ 2 ^ 21 + 512 * k)
      _ _ _ _ (by sizes) (by sizes) (fun i _ it' x ha hi e hI => ?_) fun _ _ x e hI => by
        simp only [proof.encode_loop.body, e, plain] at hI ⊢; sizes
    simp only [proof.encode_loop.body, e, plain] at hI ⊢
    onward
  unfold pack.Writer.finish
  unfold taken at hr
  onward

end Refine.Glaze.Safe
