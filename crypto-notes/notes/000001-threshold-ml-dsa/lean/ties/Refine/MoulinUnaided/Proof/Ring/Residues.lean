import Refine.MoulinUnaided.Proof.Ring.Rows
import Refine.MoulinUnaided.Proof.Ring.Pack
/-! # src/ring/residues.rs -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.MoulinUnaided.Ring
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust moulin_unaided moulin_mpc Finset
open ring.residues ring.prime

/-- f holds cols elements y of degree 2^e, for the nominal size 2^bits of the sum of all sizes. -/
structure FactorIs (f : Factor) (e cols bits : ℕ) (y : ℕ → ℤ) : Prop where
  (degree : f.degree.val = 2 ^ e) (columns : f.columns.val = cols) (nominal : f.bits.val = bits) (pos : 0 < cols)
  (most : 49 + bits ≤ 181) (evals : EvalsAre f.evals e 1 (primesFor (49 + bits)) 0 (2 ^ e * cols) y)

variable [X : Ext] {r s : ring.residues.Residues} {m m' : Modulus} {n : ℕ} {x y : ℕ → ℤ}
theorem residues_clone : ring.residues.Residues.Insts.CoreCloneClone.clone r = ok r := by
  have : alloc.vec.CloneVec.clone core.clone.CloneU64 r.rows = ok r.rows := by
    obtain ⟨s, e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneU64.clone) (s := r.rows.slice) fun _ _ => rfl)
    simp only [alloc.vec.CloneVec.clone, e, ← h, bind_tc_ok]
  simp only [ring.residues.Residues.Insts.CoreCloneClone.clone, Modulus.Insts.CoreCloneClone.clone, Std.lift, bind_tc_ok,
    moulin_core.secret.Secret.Insts.CoreCloneClone.clone, this]
theorem residues_zero (m) (n : Usize) (hn : n.val < 2 ^ 26) : Residues.zero m n ⦃ r => Residues r m n.val 0 ⦄ := by
  have big := usize_big; have le := end_le m
  have : count m * n.val ≤ 4 * n.val := Nat.mul_le_mul_right _ (by omega)
  unfold Residues.zero
  refine spec_bind (count_spec m) fun c hc => spec_bind (Usize.mul_spec (by rw [hc]; omega)) fun k hk => ?_
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun v hv => ?_
  simp only [secret_new, bind_tc_ok]
  refine spec.ret ⟨rfl, rfl, by simp [hv.1, hk, hc], fun g hg i hi => ?_⟩
  have : n.val * (g + 1) ≤ n.val * count m := Nat.mul_le_mul_left _ hg
  rw [Nat.mul_succ, Nat.mul_comm _ (count m)] at this
  dsimp only; rw [hv.1, getElem!_pos (List.replicate _ _) _ (by simp [hk, hc]; omega)]; simp
theorem residues_empty : Residues.empty ⦃ r => Residues r .Q3 0 0 ⦄ := residues_zero _ 0#usize (by simp)
theorem add_integers_spec (h : Residues r m n x) (l : Slice I64) (hl : Ints l.val n y) :
    Residues.add_integers r l ⦃ r => Residues r m n (x + y) ⦄ := by
  have len := hl.1
  have e0 : r.len = l.len := UScalar.eq_of_val_eq (by simp [h.len, len])
  unfold Residues.add_integers
  simp only [massert, e0, if_true, bind_tc_ok]
  refine spec_bind (first_spec _) fun a ha => spec_bind (end_spec _) fun b hb => ?_
  rw [h.modulus] at ha hb
  unfold Residues.add_integers_loop0
  refine spec_mono (rows_loop (fun g z => ∀ i < n, z i = (x + y) i % prime (first m + g)) _ (residues_iff.1 h) ha hb
    (fun g it it' s F hg e hs hF => ?_) fun it it' s e => by simp only [Residues.add_integers_loop0.body, e, bind_tc_ok]; rfl)
    fun s ⟨F, h1, h2⟩ => h1.residues h2
  have le := end_le m
  have eg : first m + (g.val - first m) = g.val := by omega
  simp only [Residues.add_integers_loop0.body, e, bind_tc_ok]
  refine prime_at (by omega) fun p hp => ?_
  refine spec_bind (row_mut_spec hs g hg) ?_
  rintro ⟨row, back⟩ ⟨r1, r2⟩
  rw [hF, eg] at r1
  refine spec_bind (Pₘ := fun l => Words l.val n fun i => (x + y) i % prime g.val) ?_
    fun l hl => spec.ret ⟨_, _, rfl, r2 l _ hl, fun _ _ => by rw [eg]⟩
  unfold Residues.add_integers_loop0_loop0
  refine map_loop _ _ r1 (by simpa using r1.1) (fun i it it' t hi e ht hu => ?_)
    fun it it' t e => by simp only [Residues.add_integers_loop0_loop0.body, e, bind_tc_ok]; rfl
  simp only [Residues.add_integers_loop0_loop0.body, e, Std.lift, bind_tc_ok]
  refine spec_bind (At.slice t (by omega)) fun w hw => ?_
  rw [← hw] at hu
  refine spec_bind (At.slice l (by omega)) fun v hv => spec_bind (prime_of hp v) fun c hc => ?_
  refine spec_bind (prime_add hp w c (word_lt hu) (word_lt hc)) fun d hd => ?_
  refine spec_bind (At.slice_set t (by omega) _) fun t' ht' => spec.ret ⟨t', _, rfl, ht', ?_⟩
  rw [hd, hu, hc, hv, hl.2 i hi, ← Int.add_emod]; rfl
theorem residues_of (m) (l : Slice I64) (hl : Ints l.val n x) (hn : n < 2 ^ 26) :
    Residues.of m l ⦃ r => Residues r m n x ⦄ := by
  have e : l.len.val = n := by simpa using hl.1
  exact spec_bind (residues_zero m l.len (by omega)) fun r hr =>
    spec_mono (add_integers_spec (e ▸ hr) l hl) fun _ h => by simpa using h
theorem residues_of_wide (m) (l : Slice I128) (hl : Ints l.val n x) (hn : n < 2 ^ 26) (small : ∀ i < n, |x i| < 2 ^ 126) :
    Residues.of_wide m l ⦃ r => Residues r m n x ⦄ := by
  have len := hl.1
  have e0 : l.len.val = n := by simpa using len
  unfold Residues.of_wide
  refine spec_bind (residues_zero m l.len (by omega)) fun r h => ?_
  rw [e0] at h
  refine spec_bind (first_spec _) fun a ha => spec_bind (end_spec _) fun b hb => ?_
  unfold Residues.of_wide_loop0
  refine spec_mono (rows_loop (fun g z => ∀ i < n, z i = x i % prime (first m + g)) _ (residues_iff.1 h) ha hb
    (fun g it it' s F hg e hs hF => ?_) fun it it' s e => by simp only [Residues.of_wide_loop0.body, e, bind_tc_ok]; rfl)
    fun s ⟨F, h1, h2⟩ => h1.residues h2
  have le := end_le m
  have eg : first m + (g.val - first m) = g.val := by omega
  simp only [Residues.of_wide_loop0.body, e, bind_tc_ok]
  refine spec_bind (row_mut_spec hs g hg) ?_
  rintro ⟨row, back⟩ ⟨r1, r2⟩
  refine spec_bind (Pₘ := fun l => Words l.val n fun i => x i % prime g.val) ?_
    fun l hl => spec.ret ⟨_, _, rfl, r2 l _ hl, fun _ _ => by rw [eg]⟩
  unfold Residues.of_wide_loop0_loop0
  refine map_loop _ _ r1 e0 (fun i it it' t hi e ht _ => ?_)
    fun it it' t e => by simp only [Residues.of_wide_loop0_loop0.body, e, bind_tc_ok]; rfl
  simp only [Residues.of_wide_loop0_loop0.body, e, bind_tc_ok]
  refine prime_at (by omega) fun p hp => spec_bind (At.slice l (by omega)) fun v hv => ?_
  have hv' := hl.2 i hi; rw [← hv] at hv'
  refine spec_bind (of_wide_spec hp v (hv' ▸ small i hi)) fun d hd => ?_
  exact spec_bind (At.slice_set t (by omega) _) fun t' ht' => spec.ret ⟨t', _, rfl, ht', hv' ▸ hd⟩
/-- The bytes of prime number first m + g. -/
def piece (m : Modulus) (n : ℕ) (x : ℕ → ℤ) (g : ℕ) : Common.Bytes :=
  packed (Nat.size (prime (first m + g))) n fun i => x i % prime (first m + g)
theorem size_le (g : ℕ) : Nat.size (prime g) ≤ 50 := Nat.size_le.2 prime_range.2
theorem form_fine {v : moulin_core.pack.Vector} {k : Usize} {g : ℕ} (hk : k.val < 2 ^ 24)
    (h : v.count = k ∧ v.bits.val = Nat.size (prime g) ∧ v.modulus.val = prime g) :
    Pack.Fine (Wire.formOf v) ∧ v.count.val * v.bits.val ≤ 50 * 2 ^ 24 ∧ (Wire.formOf v).len ≤ 2 ^ 28 ∧ v.bits.val ≤ 50 := by
  have := usize_big; have := size_le g
  have top : v.count.val * v.bits.val ≤ 2 ^ 24 * 50 := Nat.mul_le_mul (by rw [h.1]; omega) (by omega)
  refine ⟨⟨by dsimp only [Wire.formOf]; omega, by dsimp only [Wire.formOf]; omega, fun _ => ⟨by dsimp only [Wire.formOf]; omega, ?_⟩⟩,
    by omega, by dsimp only [Wire.formOf, Wire.Form.len]; omega, by omega⟩
  dsimp only [Wire.formOf]; rw [h.2.1, h.2.2]; exact (Nat.lt_size_self _).le
theorem piece_length {v : moulin_core.pack.Vector} {k : Usize} {g : ℕ}
    (h : v.count = k ∧ v.bits.val = Nat.size (prime (first m + g)) ∧ v.modulus.val = prime (first m + g)) :
    (piece m k x g).length = (Wire.formOf v).len := by simp [piece, packed, Wire.pack, Wire.formOf, Wire.Form.len, h.1, h.2.1]
theorem nats_words {l : List U64} {z : ℕ → ℤ} (h : Words l n z) : nats l = List.ofFn fun i : Fin n => (z i).toNat :=
  List.ext_getElem (by simp [nats, h.1]) fun i h1 h2 => by
    have hi : i < n := by simpa using h2
    simp only [nats, List.getElem_map, List.getElem_ofFn, ← h.2 i hi, Int.toNat_natCast]
    rw [getElem!_pos l i (h.1 ▸ hi)]
theorem below_size (g : ℕ) : ∀ a ∈ List.ofFn fun i : Fin n => (x i % prime g).toNat, a < 2 ^ Nat.size (prime g) := fun a ha => by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
  have := Int.emod_lt_of_pos (x i) (prime_pos g)
  have := prime_pos g
  exact lt_trans (by omega) (Nat.lt_size_self _)
theorem residues_read (m) (k : Usize) (hn : 8 ∣ k.val ∧ k.val < 2 ^ 24) (l : Slice U8) (hl : bytes l.val = residueBytes m k x) :
    Residues.read m k l ⦃ r => Residues r m k x ⦄ := by
  have big := usize_big; have le := end_le m; have top : l.val.length ≤ Usize.max := l.property
  unfold Residues.read
  refine spec_bind (residues_zero m k (by omega)) fun o ho => spec_bind (vectors_spec m k) fun fs hf => ?_
  unfold Residues.read_loop
  refine index_loop _ (fun j (y : ring.residues.Residues × Usize) => (∃ F, RowsAre y.1 m k F ∧
      ∀ g < j, ∀ i < k.val, F g i = x i % prime (first m + g)) ∧ y.2.val ≤ l.val.length ∧
    bytes (l.val.drop y.2.val) = (List.range' j (count m - j)).flatMap (piece m k x)) _ _ _ _ (by simp)
    ⟨⟨_, residues_iff.1 ho, by simp⟩, by simp, by rw [residueBytes, List.range_eq_range'] at hl; exact hl⟩ ?_ ?_
  · rintro j it it' ⟨s, t⟩ hj e ⟨⟨F, h1, h2⟩, h3, h4⟩
    have hj : j.val < count m := by simpa [hf.1] using hj
    dsimp only at h1 h3 h4
    rw [show count m - j.val = count m - (j.val + 1) + 1 by omega, List.range'_succ, List.flatMap_cons] at h4
    have form := hf.2 j hj
    obtain ⟨f1, f2, f3, f4⟩ := form_fine hn.2 form
    have pl := piece_length (x := x) form
    have room : t.val + (Wire.formOf fs.val[j.val]!).len ≤ l.val.length := by
      have := congrArg List.length h4; simp only [bytes, List.length_map, List.length_drop, List.length_append] at this; omega
    simp only [Residues.read_loop.body, e, bind_tc_ok]
    refine spec_bind (At.vec fs (by omega)) fun v hv => spec_bind (At.vec fs (by omega)) fun v1 hv1 => ?_
    subst hv hv1
    refine spec_bind (Pack.vector_len (by omega)) fun c hc => spec_bind (Usize.add_spec (by omega)) fun en he => ?_
    rw [Slice.index_SliceIndexRangeUsizeSliceInst]
    refine spec_bind (At.part l (by omega) (by omega)) fun b hb => ?_
    have eb : bytes b.val = piece m k x j := by
      rw [hb.2.2, bytes, List.map_take, ← bytes, h4, List.take_left' (by omega)]
    refine spec_bind (Pack.read_words f1 (by omega) (by omega)) fun w hw => ?_
    have un := Wire.unpack_pack (below_size (n := k) (x := x) (first m + j))
    rw [List.length_ofFn] at un
    rw [eb, Wire.Form.read, Wire.formOf, form.1, form.2.1] at hw
    replace hw := hw.trans un
    have wl : w.val.length = k.val := by simpa [nats] using congrArg List.length hw
    refine spec_bind (first_spec m) fun a ha => spec_bind (Usize.add_spec (by omega)) fun g hg => ?_
    refine spec_bind (row_mut_spec h1 g (by omega)) ?_
    rintro ⟨row, back⟩ ⟨r1, r2⟩
    refine spec_bind (alloc.vec.Vec.index_RangeTo_spec w ⟨k⟩ wl.ge) fun u hu => ?_
    refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ row u (r1.1.trans hu.2.symm)) fun u' e => ?_
    subst e
    refine spec_bind (At.vec fs (by omega)) fun v2 hv2 => ?_
    subst hv2
    refine spec_bind (Pack.vector_len (by omega)) fun c' hc' => spec_bind (Usize.add_spec (by omega)) fun t' ht => ?_
    refine spec.ret ⟨_, rfl, ⟨_, r2 u' (fun i => x i % prime (first m + j)) ⟨hu.2, fun i hi => ?_⟩, fun g' hg' i hi => ?_⟩,
      by dsimp only; omega, ?_⟩
    · have := congrArg (·[i]?) hw
      have nn := Int.emod_nonneg (x i) (prime_pos (first m + j)).ne'
      rw [hu.1, List.slice, List.drop_zero, List.take_of_length_le (by simp [wl]), getElem!_pos w.val i (by omega)]
      simp only [nats, List.getElem?_map, List.getElem?_ofFn, List.getElem?_eq_getElem (wl ▸ hi : i < w.val.length), hi,
        Option.map_some, ↓reduceDIte, Option.some.injEq] at this
      rw [this, Int.toNat_of_nonneg nn]
    · rw [show g.val - first m = j.val by omega]
      by_cases c : g' = j.val
      · rw [c, Function.update_self]
      · rw [Function.update_of_ne c]; exact h2 g' (by omega) i hi
    · dsimp only
      rw [ht, hc', ← List.drop_drop, bytes, List.map_drop, ← bytes, h4, List.drop_left' pl]
  · rintro it it' ⟨s, t⟩ e ⟨⟨F, h1, h2⟩, -⟩
    simp only [Residues.read_loop.body, e, bind_tc_ok]
    exact spec.ret ⟨s, rfl, h1.residues fun g hg => h2 g (by simpa [hf.1] using hg)⟩
theorem residues_write (h : Residues r m n x) (hn : 8 ∣ n ∧ n < 2 ^ 24) :
    Residues.write r ⦃ b => bytes b.val = residueBytes m n x ⦄ := by
  have big := usize_big; have le := end_le m
  obtain rfl := h.len
  unfold Residues.write
  simp only [secret_deref, ct.open_slice, bind_tc_ok]
  refine spec_bind (vectors_spec _ r.len) fun fs hf => ?_
  rw [h.modulus] at hf
  have each : ∀ f ∈ Wire.formsOf fs.deref.val, f.count * f.bits ≤ Usize.max ∧ f.len ≤ 2 ^ 28 := fun f hf' => by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hf'
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (show v ∈ fs.val by simpa using hv)
    have := form_fine hn.2 (hf.2 j (hf.1 ▸ hj)); rw [getElem!_pos fs.val j hj] at this
    exact ⟨by dsimp only [Wire.formOf]; omega, this.2.2.1⟩
  refine spec_bind (Pack.len_spec (fun f h => (each f h).1) ?_) fun _ _ => ?_
  · have := List.sum_le_card_nsmul ((Wire.formsOf fs.deref.val).map Wire.Form.len) (2 ^ 28) (by simpa using fun f h => (each f h).2)
    simp only [Wire.formsOf, List.length_map, smul_eq_mul, show fs.deref.val.length = count m by simpa using hf.1] at this
    unfold Wire.len Wire.formsOf; omega
  unfold Residues.write_loop
  refine index_loop _ (fun j (o : alloc.vec.Vec U8) => o.val.length ≤ j * 2 ^ 28 ∧
    bytes o.val = (List.range j).flatMap (piece m r.len x)) _ _ _ _ (by simp) (by simp [alloc.vec.Vec.with_capacity, bytes]) ?_ ?_
  · rintro j it it' o hj e ⟨h1, h2⟩
    have hj : j.val < count m := by simpa [hf.1] using hj
    have form := hf.2 j hj
    obtain ⟨f1, f2, f3, f4⟩ := form_fine hn.2 form
    simp only [Residues.write_loop.body, e, bind_tc_ok]
    refine spec_bind (At.vec fs (by omega)) fun v hv => spec_bind (first_spec _) fun a ha => ?_
    subst hv; rw [h.modulus] at ha
    refine spec_bind (Usize.add_spec (by omega)) fun g hg => spec_bind (row_spec (residues_iff.1 h) g (by omega)) fun w hw => ?_
    rw [show g.val - first m = j.val by omega] at hw
    have nw := nats_words hw
    refine spec_bind (Pack.write_words f1 (by omega) o (by rw [form.1]; exact hw.1)
      (by rw [nw, form.2.1]; exact below_size _) (by omega)) fun o' ho => spec.ret ⟨o', rfl, ?_, ?_⟩ <;>
      rw [nw, form.2.1] at ho
    · have := congrArg List.length ho
      have pl := piece_length (x := x) form
      simp only [bytes, List.length_map, List.length_append] at this
      unfold piece packed at pl; beta_reduce at this pl; omega
    · rw [ho, h2, List.range_succ, List.flatMap_append, List.flatMap_singleton]; rfl
  · rintro it it' o e ⟨-, h2⟩
    simp only [Residues.write_loop.body, e, bind_tc_ok]
    exact spec.ret ⟨o, rfl, by rw [h2, show fs.len.val = count m by simpa using hf.1]; rfl⟩
theorem same_spec (h : Residues r m n x) (h' : Residues s m n y) :
    Residues.same r s ⦃ b => b = true ↔ ∀ i < n, x i ≡ y i [ZMOD value m] ⦄ := by
  unfold Residues.same Modulus.Insts.CoreCmpPartialEqModulus.eq
  simp only [h.modulus, h'.modulus, decide_true, if_true, secret_deref, bind_tc_ok, alloc.vec.Vec.index,
    core.slice.index.SliceIndexRangeFullSlice.index]
  refine spec_mono (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU64 _ _ fun x y => by simp) fun b hb => ?_
  rw [hb, Slice.eq_iff]
  show r.rows.val = s.rows.val ↔ _
  refine ⟨fun e i hi => crt m fun g hg => ?_, fun e => List.ext_getElem (h.rows.trans h'.rows.symm) fun j h1 h2 => ?_⟩
  · rw [Int.ModEq, ← h.holds g hg i hi, ← h'.holds g hg i hi, e]
  · rw [h.rows] at h1
    have pos : 0 < n := Nat.pos_of_ne_zero fun c => by simp [c] at h1
    have lt : j / n < count m := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have k1 := h.holds _ lt _ (Nat.mod_lt j pos)
    have k2 := (h'.congr fun i hi => (e i hi).symm).holds _ lt _ (Nat.mod_lt j pos)
    rw [Nat.div_add_mod, getElem!_pos r.rows.val j (h.rows ▸ h1)] at k1
    rw [Nat.div_add_mod, getElem!_pos s.rows.val j h2] at k2
    exact UScalar.eq_of_val_eq (by exact_mod_cast k1.trans k2.symm)
theorem slice_spec (h : Residues r m n x) (hm : Within m' m) (a k : Usize) (hk : a.val + k.val ≤ n) (hn : n < 2 ^ 26) :
    Residues.slice r m' a k ⦃ r => Residues r m' k fun i => x (a + i) ⦄ := by
  have big := usize_big
  rename' a => st
  unfold Residues.slice
  refine spec_bind (holds_spec _ _) fun c hc => ?_
  rw [h.modulus] at hc
  simp only [massert, hc.2 hm, if_true, bind_tc_ok]
  refine spec_bind (residues_zero m' k (by omega)) fun o ho => ?_
  refine spec_bind (first_spec _) fun a ha => spec_bind (end_spec _) fun b hb => ?_
  unfold Residues.slice_loop
  refine spec_mono (rows_loop (fun g z => ∀ i < k.val, z i = x (st + i) % prime (first m' + g)) _ (residues_iff.1 ho) ha hb
    (fun g it it' s F hg e hs hF => ?_) fun it it' s e => by simp only [Residues.slice_loop.body, e, bind_tc_ok]; rfl)
    fun s ⟨F, h1, h2⟩ => h1.residues h2
  have le := end_le m'
  have eg : first m' + (g.val - first m') = g.val := by omega
  simp only [Residues.slice_loop.body, e, bind_tc_ok]
  refine spec_bind (row_mut_spec hs g hg) ?_
  rintro ⟨row, back⟩ ⟨r1, r2⟩
  refine spec_bind (row_spec (residues_iff.1 h) g ⟨hm.1.trans hg.1, hg.2.trans_le hm.2⟩) fun fr hf => ?_
  rw [show first m + (g.val - first m) = g.val by have := hm.1; omega] at hf
  have len := hf.1
  refine spec_bind (Usize.add_spec (by omega)) fun en he => ?_
  rw [Slice.index_SliceIndexRangeUsizeSliceInst]
  refine spec_bind (At.part fr (by omega) (by omega)) fun t ht => ?_
  refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ row t (by have := r1.1; have := ht.1; scalar_tac)) fun t' e => ?_
  subst e
  exact spec.ret ⟨_, fun i => x (st + i) % prime g.val, rfl, r2 _ _ ⟨by omega, fun i hi => by
    rw [ht.2.1 i (by omega)]; exact hf.2 _ (by omega)⟩, fun _ _ => by rw [eg]⟩
theorem centred_row_spec (h : Residues r m n x) (g a k : Usize) (hg : first m ≤ g.val ∧ g.val < first m + count m)
    (hk : a.val + k.val ≤ n) : Residues.centred_row r g a k ⦃ l => Ints l.val k fun i => Int.bmod (x (a + i)) (prime g) ⦄ := by
  have le := end_le m
  unfold Residues.centred_row
  refine spec_bind (row_spec (residues_iff.1 h) g hg) fun fr hf => ?_
  rw [show first m + (g.val - first m) = g.val by omega] at hf
  have len := hf.1; have : fr.val.length ≤ Usize.max := fr.property
  refine spec_bind (Usize.add_spec (by omega)) fun en he => ?_
  rw [Slice.index_SliceIndexRangeUsizeSliceInst]
  refine spec_bind (At.part fr (by omega) (by omega)) fun t ht => ?_
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun v hv => ?_
  simp only [secret_new, bind_tc_ok]
  unfold Residues.centred_row_loop
  refine index_loop _ (fun j (o : alloc.vec.Vec I64) => o.val.length = k.val ∧
    ∀ i < j, (o.val[i]!).val = Int.bmod (x (a + i)) (prime g)) _ _ _ _ (by simp) ⟨by simp [hv.1], by simp⟩ ?_ ?_
  · rintro i it it' o hi e ⟨h1, h2⟩
    simp only [Residues.centred_row_loop.body, e, moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok]
    refine prime_at (by omega) fun p hp => spec_bind (At.slice t (by omega)) fun w hw => ?_
    have w1 := hf.2 (a.val + i.val) (by omega)
    rw [← ht.2.1 i (by omega), ← hw] at w1
    refine spec_bind (prime_centre hp w (word_lt w1)) fun c hc => spec_bind (At.vec_cell o (by omega)) ?_
    rintro ⟨_, back⟩ ⟨-, hb⟩
    refine spec.ret ⟨_, rfl, by rw [hb]; simpa using h1, fun j hj => ?_⟩
    rw [hb, At.get_set]
    split
    · rename_i c; rw [← c.1, hc, w1, Int.emod_bmod]
    · exact h2 j (by omega)
  · rintro it it' o e h
    simp only [Residues.centred_row_loop.body, e, bind_tc_ok]
    exact spec.ret ⟨o, rfl, h⟩
theorem lift_spec (h : Residues r m n x) (i : Usize) (hi : i.val < n) :
    Residues.lift r i ⦃ v => big v = x i % value m ⦄ := by
  have le := end_le m; have top : r.rows.val.length ≤ Usize.max := r.rows.property
  unfold Residues.lift
  refine spec_bind (count_spec _) fun c hc => ?_
  rw [h.modulus] at hc ⊢
  refine spec_bind (Pₘ := fun (a : Array U64 4#usize) => ∀ g < count m, ((a.val[g]!).val : ℤ) = x i % prime (first m + g)) ?_
    fun a ha => value_of_spec m a _ ha
  unfold Residues.lift_loop
  refine index_loop _ (fun j (a : Array U64 4#usize) => ∀ g < j, ((a.val[g]!).val : ℤ) = x i % prime (first m + g)) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · intro g it it' a hg e ha
    have : n * (g.val + 1) ≤ n * count m := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_succ, Nat.mul_comm _ (count m), ← h.rows] at this
    simp only [Residues.lift_loop.body, e, secret_deref, bind_tc_ok]
    refine spec_bind (Usize.mul_spec (by rw [h.len]; omega)) fun u hu => ?_
    rw [h.len] at hu
    refine spec_bind (Usize.add_spec (by omega)) fun v hv => spec_bind (At.vec _ (by omega)) fun w hw => ?_
    refine spec_bind (At.arr_set a (by simp; omega) w) fun a' ha' => spec.ret ⟨a', rfl, fun j hj => ?_⟩
    rw [ha', At.get_set]
    split
    · rename_i c; rw [← c.1, hw, hv, hu]; exact h.holds _ (by omega) _ hi
    · rename_i c; exact ha j (by have : g.val < a.val.length := (by simp; omega); omega)
  · intro it it' a e ha
    simp only [Residues.lift_loop.body, e, bind_tc_ok]
    exact spec.ret ⟨a, rfl, hc ▸ ha⟩
theorem centred_spec (h : Residues r m n x) (i : Usize) (hi : i.val < n) :
    Residues.centred r i ⦃ v => big v = Int.bmod (x i) (value m) ⦄ := by
  have pos : (0 : ℤ) < value m := by exact_mod_cast upTo_pos (first m) (count m)
  unfold Residues.centred
  refine spec_bind (lift_spec h i hi) fun v hv => ?_
  rw [h.modulus]
  exact spec_mono (modulus_centre m v (hv ▸ ⟨Int.emod_nonneg _ pos.ne', Int.emod_lt_of_pos _ pos⟩)) fun w hw => by
    rw [hw, hv, Int.emod_bmod]
theorem residues_scale (h : Residues r m n x) (f : ring.int192.I192) :
    Residues.scale r f ⦃ r => Residues r m n fun i => x i * big f ⦄ := by
  unfold Residues.scale
  refine spec_bind (first_spec _) fun a ha => spec_bind (end_spec _) fun b hb => ?_
  rw [h.modulus] at ha hb
  unfold Residues.scale_loop0
  refine spec_mono (rows_loop (fun g z => ∀ i < n, z i = x i * big f % prime (first m + g)) _ (residues_iff.1 h) ha hb
    (fun g it it' s F hg e hs hF => ?_) fun it it' s e => by simp only [Residues.scale_loop0.body, e, bind_tc_ok]; rfl)
    fun s ⟨F, h1, h2⟩ => h1.residues h2
  have le := end_le m
  have eg : first m + (g.val - first m) = g.val := by omega
  simp only [Residues.scale_loop0.body, e, bind_tc_ok]
  refine prime_at (by omega) fun p hp => ?_
  refine spec_bind (row_mut_spec hs g hg) ?_
  rintro ⟨row, back⟩ ⟨r1, r2⟩
  rw [hF, eg] at r1
  have rg := @prime_range g.val
  refine spec_bind (of_big_spec hp f) fun b' hb' => spec_bind (grow_spec hp b') fun gr hgr => ?_
  rw [signed_small (by have := word_lt hb'; omega)] at hgr
  refine spec_bind (Pₘ := fun l => Words l.val n fun i => x i * big f % prime g.val) ?_
    fun l hl => spec.ret ⟨_, _, rfl, r2 l _ hl, fun _ _ => by rw [eg]⟩
  unfold Residues.scale_loop0_loop0
  refine map_loop _ _ r1 (by simpa using r1.1) (fun i it it' t hi e ht hu => ?_)
    fun it it' t e => by simp only [Residues.scale_loop0_loop0.body, e, bind_tc_ok]; rfl
  simp only [Residues.scale_loop0_loop0.body, e, Std.lift, bind_tc_ok]
  refine spec_bind (At.slice t (by omega)) fun w hw => ?_
  rw [← hw] at hu
  have w1 := word_lt hu; have g1 := word_lt hgr
  refine spec_bind (product_spec _ gr) fun y hy => ?_
  rw [At.signed64 (by omega), signed_small (by omega), ← Nat.cast_mul] at hy
  refine spec_bind (shrink_spec hp y ?_) fun d hd => ?_
  · rw [hy, Nat.abs_cast]; exact_mod_cast Nat.mul_lt_mul'' (show w.val < 2 ^ 63 by omega) g1
  refine spec_bind (At.slice_set t (by omega) _) fun t' ht' => spec.ret ⟨t', _, rfl, ht', ?_⟩
  rw [← Int.emod_eq_of_lt (Int.natCast_nonneg d.val) (by exact_mod_cast hd.1 : (d.val : ℤ) < prime g.val)]
  refine (ZMod.intCast_eq_intCast_iff _ _ _).1 ((two_unit (b := g.val) (by omega)).mul_right_cancel ?_)
  have k := (ZMod.intCast_eq_intCast_iff _ _ _).2 hd.2
  rw [hy, Nat.cast_mul, hu, hgr, hb'] at k
  push_cast [ZMod.intCast_mod] at k ⊢
  linear_combination k
theorem residues_add (h : Residues r m n x) (h' : Residues s m' n y) (hm : Within m m') :
    Residues.add r s ⦃ r => Residues r m n (x + y) ⦄ := by
  have e0 : r.len = s.len := UScalar.eq_of_val_eq (by rw [h.len, h'.len])
  rename' s => o
  unfold Residues.add
  simp only [massert, e0, if_true, bind_tc_ok]
  refine spec_bind (holds_spec _ _) fun c hc => ?_
  rw [h.modulus, h'.modulus] at hc
  simp only [hc.2 hm, if_true, bind_tc_ok]
  refine spec_bind (first_spec _) fun a ha => spec_bind (end_spec _) fun b hb => ?_
  rw [h.modulus] at ha hb
  unfold Residues.add_loop0
  refine spec_mono (rows_loop (fun g z => ∀ i < n, z i = (x + y) i % prime (first m + g)) _ (residues_iff.1 h) ha hb
    (fun g it it' s F hg e hs hF => ?_) fun it it' s e => by simp only [Residues.add_loop0.body, e, bind_tc_ok]; rfl)
    fun s ⟨F, h1, h2⟩ => h1.residues h2
  have le := end_le m
  have eg : first m + (g.val - first m) = g.val := by omega
  simp only [Residues.add_loop0.body, e, bind_tc_ok]
  refine prime_at (by omega) fun p hp => ?_
  have eg' : first m' + (g.val - first m') = g.val := by have := hm.1; omega
  refine spec_bind (row_spec (residues_iff.1 h') g ⟨hm.1.trans hg.1, hg.2.trans_le hm.2⟩) fun fr hf => ?_
  rw [eg'] at hf
  have len := hf.1
  refine spec_bind (row_mut_spec hs g hg) ?_
  rintro ⟨row, back⟩ ⟨r1, r2⟩
  rw [hF, eg] at r1
  refine spec_bind (Pₘ := fun l => Words l.val n fun i => (x + y) i % prime g.val) ?_
    fun l hl => spec.ret ⟨_, _, rfl, r2 l _ hl, fun _ _ => by rw [eg]⟩
  unfold Residues.add_loop0_loop0
  refine map_loop _ _ r1 (by simpa using r1.1) (fun i it it' t hi e ht hu => ?_)
    fun it it' t e => by simp only [Residues.add_loop0_loop0.body, e, bind_tc_ok]; rfl
  simp only [Residues.add_loop0_loop0.body, e, Std.lift, bind_tc_ok]
  refine spec_bind (At.slice t (by omega)) fun w hw => ?_
  rw [← hw] at hu
  refine spec_bind (At.slice fr (by omega)) fun v hv => ?_
  have hv' := hf.2 i hi; rw [← hv] at hv'
  refine spec_bind (prime_add hp w v (word_lt hu) (word_lt hv')) fun d hd => ?_
  refine spec_bind (At.slice_set t (by omega) _) fun t' ht' => spec.ret ⟨t', _, rfl, ht', ?_⟩
  rw [hd, hu, hv', ← Int.add_emod]; rfl
theorem residues_sub (h : Residues r m n x) (h' : Residues s m' n y) (hm : Within m m') :
    Residues.sub r s ⦃ r => Residues r m n (x - y) ⦄ := by
  have e0 : r.len = s.len := UScalar.eq_of_val_eq (by rw [h.len, h'.len])
  rename' s => o
  unfold Residues.sub
  simp only [massert, e0, if_true, bind_tc_ok]
  refine spec_bind (holds_spec _ _) fun c hc => ?_
  rw [h.modulus, h'.modulus] at hc
  simp only [hc.2 hm, if_true, bind_tc_ok]
  refine spec_bind (first_spec _) fun a ha => spec_bind (end_spec _) fun b hb => ?_
  rw [h.modulus] at ha hb
  unfold Residues.sub_loop0
  refine spec_mono (rows_loop (fun g z => ∀ i < n, z i = (x - y) i % prime (first m + g)) _ (residues_iff.1 h) ha hb
    (fun g it it' s F hg e hs hF => ?_) fun it it' s e => by simp only [Residues.sub_loop0.body, e, bind_tc_ok]; rfl)
    fun s ⟨F, h1, h2⟩ => h1.residues h2
  have le := end_le m
  have eg : first m + (g.val - first m) = g.val := by omega
  simp only [Residues.sub_loop0.body, e, bind_tc_ok]
  refine prime_at (by omega) fun p hp => ?_
  have eg' : first m' + (g.val - first m') = g.val := by have := hm.1; omega
  refine spec_bind (row_spec (residues_iff.1 h') g ⟨hm.1.trans hg.1, hg.2.trans_le hm.2⟩) fun fr hf => ?_
  rw [eg'] at hf
  have len := hf.1
  refine spec_bind (row_mut_spec hs g hg) ?_
  rintro ⟨row, back⟩ ⟨r1, r2⟩
  rw [hF, eg] at r1
  refine spec_bind (Pₘ := fun l => Words l.val n fun i => (x - y) i % prime g.val) ?_
    fun l hl => spec.ret ⟨_, _, rfl, r2 l _ hl, fun _ _ => by rw [eg]⟩
  unfold Residues.sub_loop0_loop0
  refine map_loop _ _ r1 (by simpa using r1.1) (fun i it it' t hi e ht hu => ?_)
    fun it it' t e => by simp only [Residues.sub_loop0_loop0.body, e, bind_tc_ok]; rfl
  simp only [Residues.sub_loop0_loop0.body, e, Std.lift, bind_tc_ok]
  refine spec_bind (At.slice t (by omega)) fun w hw => ?_
  rw [← hw] at hu
  refine spec_bind (At.slice fr (by omega)) fun v hv => ?_
  have hv' := hf.2 i hi; rw [← hv] at hv'
  refine spec_bind (prime_sub hp w v (word_lt hu) (word_lt hv')) fun d hd => ?_
  refine spec_bind (At.slice_set t (by omega) _) fun t' ht' => spec.ret ⟨t', _, rfl, ht', ?_⟩
  rw [hd, hu, hv', ← Int.sub_emod]; rfl
theorem factor_new {e cols : ℕ} (he : 2 ≤ e ∧ e ≤ 14) (d : Usize) (hd : d.val = 2 ^ e) (l : Slice I64)
    (hl : Ints l.val (2 ^ e * cols) y) (hc : 0 < cols ∧ 2 ^ e * cols ≤ 2 ^ 20) (bits : U32) (hb : bits.val ≤ 64)
    (small : ∀ i < 2 ^ e * cols, |y i| < 2 ^ 61) :
    Factor.new d l bits ⦃ f => FactorIs f e cols (bits.val + Nat.clog 2 (2 ^ e * cols)) y ⦄ := by
  have big := usize_big
  obtain ⟨N, hN⟩ : ∃ N, N = 2 ^ e * cols := ⟨_, rfl⟩
  have four : 2 ^ 2 ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he.1
  have two : 2 ≤ N := hN ▸ (by nlinarith [hc.1])
  have e0 : l.len.val = N := by simpa [hN] using hl.1
  have low := Nat.log2_self_le (n := N - 1) (by omega)
  have high := @Nat.lt_log2_self (N - 1)
  have most : (N - 1).log2 < 20 := (Nat.log2_lt (by omega)).2 (by omega)
  have clog : Nat.clog 2 N = (N - 1).log2 + 1 := le_antisymm (Nat.clog_le_of_le_pow (by omega))
    (by have := (Nat.lt_clog_iff_pow_lt one_lt_two (y := (N - 1).log2) (x := N)).2 (by omega); omega)
  have fits : 2 ^ ((N - 1).log2 + 1) ≤ 2 ^ 20 := Nat.pow_le_pow_right (by norm_num) most
  unfold Factor.new
  refine spec_bind (core.num.Usize.next_power_of_two_spec _ (by rw [e0, if_neg (by omega)]; omega)) fun u hu => ?_
  rw [e0, if_neg (by omega)] at hu
  refine spec_bind (core.num.Usize.ilog2_spec u (by rw [hu]; positivity)) fun v hv => ?_
  rw [hu, Nat.log2_two_pow, ← clog] at hv
  refine spec_bind (U32.add_spec (by scalar_tac)) fun b1 h1 => spec_bind (U32.add_spec (by scalar_tac)) fun b2 h2 => ?_
  have h2 : b2.val = 49 + (bits.val + Nat.clog 2 N) := by simpa [h1, hv] using h2
  refine spec_bind (evals_of he d hd b2 (by omega) l hl ⟨Dvd.intro _ rfl, by omega, by omega⟩ small) fun ev hev => ?_
  refine spec_bind (Usize.div_spec _ (by rw [hd]; positivity)) fun c hc' => spec.ret ?_
  rw [e0, hd, hN, Nat.mul_div_cancel_left _ (by positivity)] at hc'
  subst hN
  exact ⟨hd, hc', by rw [h1, hv], hc.1, by omega, h2 ▸ hev⟩
/-- The product always holds some integers, and the right ones if the factor's values have sizes of at most b and b is
small enough for the primes that the nominal size picks. -/
theorem residues_times {f e cols bits rows} (h : Residues r m (2 ^ e * rows * cols) x) (hf : FactorIs f e cols bits y)
    (hn : 0 < rows ∧ 2 ^ e * rows * cols < 2 ^ 26) :
    Residues.times r f ⦃ r => ∃ z, Residues r m (2 ^ e * rows) z ∧ ∀ b : ℤ, (∀ i < 2 ^ e * cols, |y i| ≤ b) →
      (∀ g < 4, 2 ^ e * cols * (prime g / 2 * b) ≤ cap (primesFor (Nat.size (prime g) - 1 + bits))) →
      Residues r m (2 ^ e * rows) (matVec (2 ^ e) cols x y) ⦄ := by
  have le := end_le m
  have he := hf.evals.shape.1; have pos := hf.pos; have most := hf.most
  have small : 2 ^ e * rows ≤ 2 ^ e * rows * cols := Nat.le_mul_of_pos_right _ pos
  unfold Residues.times
  refine spec_bind (Usize.div_spec _ (by rw [hf.columns]; omega)) fun k hk => ?_
  rw [h.len, hf.columns, Nat.mul_div_cancel _ pos] at hk
  refine spec_bind (residues_zero _ k (by omega)) fun o ho => ?_
  refine spec_bind (first_spec _) fun a ha => spec_bind (end_spec _) fun b hb => ?_
  rw [h.modulus] at ha hb ho
  rw [hk] at ho
  unfold Residues.times_loop
  refine spec_mono (rows_loop (fun g z => ∀ i < 2 ^ e * rows, z i < prime (first m + g) ∧ ∀ b : ℤ, (∀ i < 2 ^ e * cols, |y i| ≤ b) →
      2 ^ e * cols * (prime (first m + g) / 2 * b) ≤ cap (primesFor (Nat.size (prime (first m + g)) - 1 + bits)) →
      z i = matVec (2 ^ e) cols x y i % prime (first m + g)) _ (residues_iff.1 ho) ha hb
    (fun g it it' s F hg en hs hF => ?_) fun it it' s e => by simp only [Residues.times_loop.body, e, bind_tc_ok]; rfl) ?_
  swap
  · rintro s ⟨F, h1, h2⟩
    obtain ⟨z, hz⟩ := h1.exists fun g hg i hi => (h2 g hg i hi).1
    exact ⟨z, hz, fun b hy hb => h1.residues fun g hg i hi => (h2 g hg i hi).2 b hy (hb _ (by omega))⟩
  have eg : first m + (g.val - first m) = g.val := by omega
  have sz := size_le g.val; have rg := @prime_range g.val
  have sp : 0 < Nat.size (prime g.val) := Nat.size_pos.2 (by omega)
  simp only [Residues.times_loop.body, en, secret_deref, bind_tc_ok]
  refine prime_at (by omega) fun p hp => prime_at (by omega) fun p' hp' => ?_
  refine spec_bind (U32.sub_spec (by rw [hp'.bits]; exact sp)) fun u hu => ?_
  have hu : u.val = Nat.size (prime g.val) - 1 := by rw [hu.1, hp'.bits]; rfl
  have nb := hf.nominal
  refine spec_bind (U32.add_spec (by scalar_tac)) fun c hc => ?_
  rw [hu, nb] at hc
  refine spec_bind (sums_zero he _ hf.degree c (by omega) s.len (by rw [hs.len]; exact ⟨Dvd.intro _ rfl, by omega⟩)) fun s0 h0 => ?_
  rw [hs.len] at h0
  refine spec_bind (centred_row_spec h g 0#usize r.len hg (by simp [h.len])) fun cr hcr => ?_
  have half : ∀ j, |Int.bmod (x j) (prime g.val)| ≤ prime g.val / 2 := fun j => by
    have := bmod_half (x j) (m := prime g.val) (by have := hp.four; omega); omega
  rw [h.len] at hcr
  refine spec_bind (evals_of he _ hf.degree c (by omega) cr.deref (x := fun j => Int.bmod (x j) (prime g.val))
    (by simpa using hcr) ⟨Dvd.intro _ (Nat.mul_assoc _ _ _).symm, by have := hn.1; positivity, hn.2⟩
    fun j _ => by have := half j; omega) fun ev hev => ?_
  refine spec_bind (add_product_spec h0 pos hev hf.evals ⟨le_rfl, by unfold primesFor; omega⟩) fun s1 h1 => ?_
  refine spec_bind (row_mut_spec hs g hg) ?_
  rintro ⟨row, back⟩ ⟨r1, r2⟩
  refine spec_bind (sums_residues h1 (by unfold primesFor; omega) hp row r1.1) fun l hl => ?_
  refine spec.ret ⟨_, fun i => ((l.val[i]!).val : ℤ), rfl, r2 l _ ⟨hl.1, fun _ _ => rfl⟩, fun i hi => ?_⟩
  rw [eg, ← hc]
  have lt : i % 2 ^ e < 2 ^ e := Nat.mod_lt _ (by positivity)
  refine ⟨Int.ofNat_lt.2 (hl.2 i hi).1, fun b hy hb => ((hl.2 i hi).2 ?_).trans ?_⟩ <;> rw [zero_add] <;> unfold matVec
  · refine ((abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul _ _ ((2 ^ e : ℕ) * (prime g.val / 2 * b)) fun j hj =>
      nega_abs_le (fun t _ => half _) (fun t ht => hy _ ?_) lt)).trans ?_
    · have : 2 ^ e * (j + 1) ≤ 2 ^ e * cols := Nat.mul_le_mul_left _ (mem_range.1 hj)
      rw [Nat.mul_succ] at this; omega
    · rw [card_range, nsmul_eq_mul]; push_cast; linarith
  · exact Int.ModEq.sum fun j _ => nega_modEq (fun t _ => bmod_modEq _ _) (fun _ _ => rfl) lt
end Refine.MoulinUnaided.Ring
