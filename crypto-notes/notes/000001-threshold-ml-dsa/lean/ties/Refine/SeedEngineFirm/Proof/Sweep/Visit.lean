import Refine.SeedEngineFirm.Proof.Sweep.Drawn
/-! # One job for one seed -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Pass
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Classical Finset
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.firm.sweep (Logs Table Job Drawn Units)
open seed_engine.firm.sweep (Sums Work Course Visit Range)
open Common (Bytes)
open Refine.Mldsa (read)

instance : Inhabited Sums := ⟨⟨default, default, ⟨default⟩, ⟨default⟩, ⟨default⟩, ⟨default⟩⟩⟩
/-- The residues that were read last. -/
def Cached (aes : Cipher) (form : keys.Long) (κ : Bytes) (k : Work) : Prop := 0 < k.last.2.1.val → let short := decide (k.last.2.2 = 2#usize)
  k.last.1.val / each short + k.residues.count.val = (k.last.1.val + k.last.2.1.val + each short - 1) / each short ∧
    k.residues.count.val ≤ k.residues.x.val.val.length ∧ ∀ j < k.residues.count.val, ∀ c < each short,
      field short (k.residues.x.val.val[j]!).val c = residueOf aes form κ short (each short * (k.last.1.val / each short + j) + c)
/-- The weights of all tables for one set. In E they hold where nz says that no factor is zero. -/
def Weighed (m : ℕ) (wt : ℕ → Weights) (nz : ℕ → Prop) (k : Work) : Prop :=
  (∀ a < k.weights.val.length, (nz a → generator m ^ (k.weights.val[a]!).1.val = (wt a).k) ∧ IsQ (k.weights.val[a]!).2.1 (wt a).q ∧
    IsS (k.weights.val[a]!).2.2 (wt a).s) ∧ ∀ a < k.far.val.length, Far m (wt a) k.far.val[a]!
/-- k' differs from k in the sums of job j, which are now S, and in buffers of the same lengths. -/
def Moved (k k' : Work) (j : ℕ) (S : Sums) : Prop := k'.sums.val = k.sums.val.set j S ∧ k'.reader = k.reader ∧ k'.bytes = k.bytes ∧
  k'.weights = k.weights ∧ k'.far = k.far ∧ k'.x.val.val.length = k.x.val.val.length ∧ k'.residues.x.val.val.length = k.residues.x.val.val.length

variable {m c n i a count : ℕ} {J : Job} {s : Weights} {w : ℕ → Weights} {x : ℕ → ℕ → ℕ → ℕ} {I : Finset ℕ} {tape : Tape} {C : Course} {wt nz}
theorem block_bounds (hJ : Sized J) {t first : ℕ} (h1 : first ≤ firstBlock J) (h2 : endBlock J t ≤ first + count) :
    perBlock J.«class».val * first ≤ J.«at».val ∧ J.«at».val + units J t ≤ perBlock J.«class».val * (first + count) := by
  have := perBlock_bounds hJ.kind
  refine ⟨(Nat.mul_le_mul_left _ h1).trans (Nat.mul_div_le ..), le_trans ?_ (Nat.mul_le_mul_left _ h2)⟩
  have := Nat.lt_mul_div_succ (J.at.val + units J t + perBlock J.class.val - 1) (b := perBlock J.class.val) (by omega)
  rw [Nat.mul_succ] at this
  unfold endBlock; omega
/-- The bytes from a place of the blocks on. -/
theorem bytes_from {β : Type} (W : Words64) (k : Work) (hk : k.bytes.val.val.length < 2 ^ 55) {f : Slice U8 → Result β} {post : β → Prop}
    (hf : ∀ b : Slice U8, b.val = flat k.bytes → f b ⦃ post ⦄) : (do let b ← core.slice.SliceArray.as_flattened k.bytes.val.deref; f b) ⦃ post ⦄ :=
  spec_bind (Pieces.flat16 _ (by have := umax W; simp; omega)) fun b hb => hf b (by rw [hb, deref_val, flat])
theorem has_units {f} {first N e p len : ℕ} (h : Loaded tape f a first count) (hN : N * e = 16) (h1 : e * first ≤ p) (h2 : p + len ≤ e * (first + count)) :
    16 * a + N * (p - e * first) ≤ (flat f).length ∧
      HasUnits N ((flat f).drop (16 * a + N * (p - e * first))) (fun u => number (read tape (N * u) N)) p len := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h1
  rw [Nat.add_sub_cancel_left]
  have le : N * d + N * len ≤ 16 * count := by rw [← Nat.mul_add, ← hN, mul_assoc]; exact Nat.mul_le_mul_left _ (by rw [Nat.mul_add] at h2; omega)
  have := (h.part le).1
  refine ⟨by omega, by simp; omega, fun u hu => ?_⟩
  have := Nat.mul_le_mul_left N (show u + 1 ≤ len from hu)
  rw [Nat.mul_succ] at this
  rw [List.drop_drop, add_assoc, (h.part (i := N * d + N * u) (n := N) (by omega)).2, ← hN]
  congr 2; ring
theorem sums_mut (k : Work) (j : Usize) (h : j.val < k.sums.val.length) :
    k.sums.index_mut_usize j ⦃ S back => S = k.sums.val[j.val]! ∧ ∀ y, (back y).val = k.sums.val.set j.val y ⦄ := by
  step as ⟨S, back, h1, h2⟩
  exact ⟨by rw [h1, getElem!_pos k.sums.val _ h], fun y => by rw [h2, alloc.vec.Vec.set_val_eq]⟩

variable [X : Ext] {aes : Cipher}
/-- What a visit of job J needs: the blocks of its range are there. -/
structure Visits (aes : Cipher) (C : Course) (κ : Bytes) (J : Job) (v : Visit) (k : Work) (a count : ℕ) : Prop where
  sized : Sized J
  busy : 0 < units J v.t.val
  skip : v.skip.val = 16 * a
  blocks : v.first.val ≤ firstBlock J ∧ endBlock J v.t.val ≤ v.first.val + count ∧ 4 * count + 64 ≤ k.residues.x.val.val.length
  loaded : Loaded (longTape aes C.long κ) k.bytes a v.first.val count ∧ k.bytes.val.val.length < 2 ^ 55
  place : v.i.val < k.sums.val.length ∧ J.table.val < k.weights.val.length ∧ (2 < J.«class».val → J.table.val < k.far.val.length) ∧
    (J.«class».val = 3 → len0 J ≤ k.x.val.val.length)
theorem read_spec (W : Words64) (A : Aes X aes) (k : Work) (v : Visit) (cipher : Option ext.Cipher) (key : Array U8 64#usize)
    (h : Visits aes C (bytes key.val) J v k a count) (hc : J.«class».val = 1 ∨ J.«class».val = 2) (hx : Ciphers C.long (bytes key.val) cipher)
    (h0 : Cached aes C.long (bytes key.val) k) : Work.read k C.long J v cipher key ⦃ k' => (∃ r l, k' = { k with residues := r, last := l }) ∧
      k'.residues.x.val.val.length = k.residues.x.val.val.length ∧ Cached aes C.long (bytes key.val) k' ∧
      k'.last.1 = J.«at» ∧ k'.last.2.1.val = units J v.t.val ∧ k'.last.2.2 = J.«class» ⦄ := by
  have := umax W
  have := h.sized.place
  have := h.sized.units_lt v.t.val
  have := h.busy
  obtain ⟨b1, b2⟩ := block_bounds h.sized h.blocks.1 h.blocks.2.1
  have pb : perBlock J.class.val = 4 * each (isShort J) := by
    rcases hc with e | e
    · rw [each_long (by omega), e]; rfl
    · rw [short_iff.2 e, e]; rfl
  have := (h.sized.blocks v.t.val).2
  have := h.blocks
  have := (h.sized.blocks v.t.val).1
  have := h.loaded.1.1
  have := h.loaded.2
  have := h.skip
  unfold Work.read
  have := h.sized.kind
  step as ⟨i, ei⟩
  have : 1 ≤ i.val := by omega
  step as ⟨e, ee⟩
  have ee : e.val = each (isShort J) := by
    rcases hc with c | c
    · rw [each_long (by omega)]; omega
    · rw [short_iff.2 c]; show _ = 3; omega
  refine spec_bind (units_spec W h.sized v.t) fun len el => ?_
  have e13 : e.val = 1 ∨ e.val = 3 := by omega
  rw [pb, ← ee] at b1 b2
  have lo : 4 * v.first.val ≤ J.at.val / e.val ∧ J.at.val / e.val ≤ (J.at.val + len.val + e.val - 1) / e.val ∧
      (J.at.val + len.val + e.val - 1) / e.val ≤ 4 * (v.first.val + count) ∧ (J.at.val + len.val + e.val - 1) / e.val ≤ J.at.val + len.val + 2 ∧
      J.at.val % e.val ≤ J.at.val ∧ J.at.val - J.at.val % e.val = e.val * (J.at.val / e.val) := by rcases e13 with c | c <;> rw [c] at b1 b2 ⊢ <;> omega
  step as ⟨head, eh⟩
  step as ⟨i1, e1⟩
  step as ⟨lo, elo⟩
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  rw [e2] at e3
  step as ⟨hi, ehi⟩
  have ne : TupleVUT.Insts.CoreCmpPartialEqTupleVUT.ne core.cmp.PartialEqUsize core.cmp.PartialEqUsize core.cmp.PartialEqUsize k.last (J.at, len, J.class)
      ⦃ b => b = false → k.last = (J.at, len, J.class) ⦄ := by
    obtain ⟨l1, l2, l3⟩ := k.last
    by_cases c1 : l1 = J.at <;> by_cases c2 : l2 = len <;> by_cases c3 : l3 = J.class <;>
      simp [TupleVUT.Insts.CoreCmpPartialEqTupleVUT.ne, c1, c2, c3]
  refine spec_bind ne fun b hb => ?_
  split <;> rename_i c
  · simp only [z_read, bind_tc_ok]
    refine bytes_from W k h.loaded.2 fun s1 g1 => ?_
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    step as ⟨i7, e7⟩
    obtain ⟨p1, p2⟩ := h.loaded.1.part (i := i4.val) (n := i7.val - i5.val) (by omega)
    refine spec_bind (range_slice s1 i5 i7 (by omega) (by rw [g1]; omega)) fun b ⟨gb, lb⟩ => ?_
    step as ⟨i8, e8⟩
    step as ⟨i9, e9⟩
    refine spec_bind (all_spec (s := ⟨i9, isShort J, C.long⟩) (n := hi.val - lo.val) (p := J.at.val / e.val) W A k.residues b cipher key hx
      (by rw [← show i5.val = 16 * a + i4.val by omega] at p2; rw [gb, g1, p2]; congr 1 <;> omega) (by rw [← ee]; dsimp only; omega) (by omega) (by omega) (by omega)) fun r ⟨r1, r2, r3⟩ =>
      (spec_ok _).2 ⟨⟨_, _, rfl⟩, r2, fun _ => ?_, rfl, el, rfl⟩
    exact ⟨by show J.at.val / each (isShort J) + r.count.val = (J.at.val + len.val + each (isShort J) - 1) / each (isShort J); rw [← ee]; omega,
      by dsimp only; omega, fun j hj c hc => ee ▸ r3 j (r1 ▸ hj) c hc⟩
  · have := hb (by simpa using c)
    exact (spec_ok _).2 ⟨⟨_, _, rfl⟩, rfl, h0, by rw [this], by rw [this]; exact el, by rw [this]⟩
theorem residue_lt (aes form κ short i) : residueOf aes form κ short i < bound short := by
  have := spare_lt aes form κ short i
  cases short <;> simp only [residueOf, residueAt, shortAt, bound, Bool.false_eq_true, if_false, if_true] at * <;> split <;> assumption
theorem visit_spec (W : Words64) (A : Aes X aes) (he : IsSmall C.e m) (hL : IsLogs m C.logs) (k : Work) (v : Visit) (cipher : Option ext.Cipher)
    (key : Array U8 64#usize) (h : Visits aes C (bytes key.val) J v k a count) (hx : Ciphers C.long (bytes key.val) cipher)
    (h0 : Cached aes C.long (bytes key.val) k) (hw : Weighed m wt nz k) (hs : IsUnits m J.step s) (hz : J.«class».val = 0 → s.k ≠ 0 ∧ nz J.table.val)
    (ew : w i = wt J.table.val) (ex : x i = seedRow J v.t.val (unitAt aes C.long (bytes key.val) J.«class».val)) (hi : i ∉ I) (lt : c < spanOf J) (hn : n < 2 ^ 40)
    (hA : Acc m J s w x I c n k.sums.val[v.i.val]!) : Work.job k C J v cipher key ⦃ k' => Cached aes C.long (bytes key.val) k' ∧
      ∃ S, Moved k k' v.i.val S ∧ Acc m J s w x (insert i I) (c + 1) (n + 1) S ⦄ := by
  have := umax W
  have hJ := h.sized
  have := hJ.place
  have := hJ.kind
  have ht := units_pos h.busy
  obtain ⟨b1, b2⟩ := block_bounds hJ h.blocks.1 h.blocks.2.1
  obtain ⟨p1, p2, p3, p4⟩ := h.place
  have := h.loaded.1.1
  have := h.loaded.2
  have := h.skip
  unfold Work.job
  split <;> rename_i k0
  · have k0 : J.class.val = 0 := by rw [k0]; rfl
    rw [k0] at b1 b2 ex
    obtain ⟨u1, u2⟩ := has_units (N := 8) h.loaded.1 rfl b1 b2
    replace b1 : 2 * v.first.val ≤ J.at.val := b1
    replace u1 : 16 * a + 8 * (J.at.val - 2 * v.first.val) ≤ _ := u1
    unfold Work.words
    refine spec_bind (cell_spec k.weights J.table p2) fun ⟨lg, _, _⟩ el => ?_
    step as ⟨i0, e0⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨f, ef⟩
    refine spec_bind (sums_mut k v.i p1) fun ⟨S, back⟩ ⟨eS, hb⟩ => ?_
    simp only [z_read, bind_tc_ok, uncurry_apply_pair]
    refine bytes_from W k h.loaded.2 fun s1 g1 => ?_
    have : f.val ≤ s1.length := by rw [Slice.length, g1]; omega
    step as ⟨b, gb, _⟩
    refine spec_bind (acc_words W he.1 hL hJ k0 hs (hz k0).1 (eS ▸ hA) hi b v.t lg ht (by rw [ew, ← (hw.1 _ p2).1 (hz k0).2, ← el]) ex
      (by rw [gb, g1, ef, h.skip, e2, e1, e0]; exact u2)) fun S' hS => (spec_ok _).2 ⟨h0, S', ⟨hb _, rfl, rfl, rfl, rfl, rfl, rfl⟩, hS.mono (.inl k0) (by omega)⟩
  have k0 : J.class.val ≠ 0 := fun d => k0 (UScalar.eq_of_val_eq d)
  split <;> rename_i k2
  · have k2 : 2 < J.class.val := by scalar_tac
    have := perBlock_bounds hJ.kind
    unfold Work.broad
    refine spec_bind (each_at _ hJ.kind) fun e ee => spec_bind (cell_spec k.far J.table (p3 k2)) fun ⟨fa, fb⟩ ef => ?_
    simp only [z_read, bind_tc_ok]
    refine bytes_from W k h.loaded.2 fun s1 g1 => ?_
    have far := hw.2 _ (p3 k2)
    rw [← ef, ← ew] at far
    step as ⟨N, eN⟩
    have hN : N.val * perBlock J.class.val = 16 ∧ N.val ≤ 8 := by rw [eN, ee]; interval_cases J.class.val <;> decide
    obtain ⟨u1, u2⟩ := has_units h.loaded.1 hN.1 b1 b2
    rw [← ee] at b1 u1 u2
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    have : N.val * i2.val ≤ 8 * i2.val := Nat.mul_le_mul_right _ hN.2
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    have : i4.val ≤ s1.length := by rw [Slice.length, g1, e4, e3, e2, e1]; omega
    step as ⟨b, gb, _⟩
    rw [← h.skip, ← e1, ← e2, ← e3, ← e4, ← g1, ← gb, eN, ee] at u2
    split <;> rename_i k4
    · have k4 : J.class.val = 4 := by rw [k4]; rfl
      have t0 : v.t.val = 0 := by have := hJ.single.resolve_right (by omega); omega
      rw [k4, t0] at ex u2
      refine spec_bind (sums_mut k v.i p1) fun ⟨S, back⟩ ⟨eS, hb⟩ => spec_bind (acc_large W A hJ k4 (eS ▸ hA) hi lt b fb far.2 C.long key ex u2) fun S' hS =>
        (spec_ok _).2 ⟨h0, S', ⟨hb _, rfl, rfl, rfl, rfl, rfl, rfl⟩, hS.mono (by omega) (by omega)⟩
    · have k3 : J.class.val = 3 := by have : J.class.val ≠ 4 := fun d => k4 (UScalar.eq_of_val_eq d); omega
      rw [k3] at ex u2
      refine spec_bind (sums_mut k v.i p1) fun ⟨S, back⟩ ⟨eS, hb⟩ => ?_
      simp only [z_lend, bind_tc_ok, uncurry_apply_pair]
      exact spec_bind (Polys.lend_vec _) fun ⟨y, by1⟩ ⟨gy, hy⟩ => spec_bind (acc_numbers W he hJ k3 hs (eS ▸ hA) hi b v.t ht fa far.1 ex u2 y (gy ▸ p4 k3))
        fun ⟨S', y'⟩ ⟨ly, hS⟩ => (spec_ok _).2 ⟨h0, S', ⟨hb _, rfl, rfl, rfl, rfl, by simp [hy, ly, gy], rfl⟩, hS.mono (by omega) (by omega)⟩
  have hc : J.class.val = 1 ∨ J.class.val = 2 := by scalar_tac
  refine spec_bind (cell_spec k.weights J.table p2) fun ⟨_, wq, ws⟩ el => spec_bind (read_spec W A k v cipher key h hc hx h0) ?_
  rintro _ ⟨⟨r, ⟨l1, l2, l3⟩, rfl⟩, lr, h1, rfl, g2, rfl⟩
  step as ⟨i2, e2⟩
  obtain ⟨-, w1, w2⟩ := hw.1 _ p2
  rw [← el, ← ew] at w1 w2
  refine spec_bind (Pₘ := fun y : U32 => y.val = resOf J (w i)) (spec_mono (Residue.at_spec _ i2 (by simp; omega)) fun y hy => ?_) fun y hy => ?_
  · rcases hc with d | d
    · rw [hy, resOf, Bool.eq_false_iff.2 (mt short_iff.1 (by omega)), show i2.val = 0 by omega, ← w1.2]; exact (ZMod.val_cast_of_lt w1.1).symm
    · rw [hy, resOf, short_iff.2 d, show i2.val = 1 by omega, ← w2.2]; exact (ZMod.val_cast_of_lt w2.1).symm
  obtain ⟨c1, c2, c3⟩ := h1 (g2 ▸ h.busy)
  have := words_sum hJ (by omega) ht
  refine spec_bind (sums_mut _ v.i p1) fun ⟨S, back⟩ ⟨eS, hb⟩ => spec_bind (acc_residues W hJ hc (eS ▸ hA) hi lt hn r v.t ht (by omega) y hy
    (z := residueOf aes C.long (bytes key.val) (isShort J)) (ex.trans ?_) (residue_lt _ _ _ _) ?_ c2 c3) fun S' hS =>
      (spec_ok _).2 ⟨h1, S', ⟨hb _, rfl, rfl, rfl, rfl, rfl, lr⟩, hS⟩
  · rcases hc with d | d
    · rw [Bool.eq_false_iff.2 (mt short_iff.1 (by omega)), d]; rfl
    · rw [short_iff.2 d, d]; rfl
  · rw [g2] at c1
    exact Nat.add_left_cancel (c1.trans this.symm)

end Refine.SeedEngineFirm.Proof.Pass
