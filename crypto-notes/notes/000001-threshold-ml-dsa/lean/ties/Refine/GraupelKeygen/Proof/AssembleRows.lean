import Refine.GraupelKeygen.Proof.AssembleLists
import Refine.GraupelKeygen.Proof.Rows
import Refine.GraupelKeygen.Proof.Upload
import Refine.MoulinUnaided.Proof.GatherSum
/-! # src/late.rs: the table and t from the reply to round 24 -/
noncomputable section
namespace Refine.GraupelKeygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust graupel_keygen Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open _root_.Graupel (ZQ RQ chainPrimes)
open _root_.Graupel.Keygen.Checks (prime primeQ digit)
open Refine.GraupelFhe (Limbs IsRing)
variable [X : graupel_keygen.Ext] {U : Outside}
namespace Assemble

/-- A form of round 24. -/
def Limb (f : Form) : Prop := 2 ^ 22 < f.modulus ∧ f.modulus < 2 ^ 30 ∧ f.bits = bitsOf f.modulus ∧ f.count ≤ 61440
def plus (f : Form) (a b : List ℕ) : List ℕ := List.zipWith (fun x y => (x + y) % f.modulus) a b
omit X in theorem Limb.bits {f} (h : Limb f) : 0 < f.bits ∧ f.bits ≤ 30 ∧ f.modulus ≤ 2 ^ f.bits := by
  obtain ⟨h1, h2, h3, -⟩ := h
  rw [h3, bitsOf]
  exact ⟨Nat.clog_pos (by norm_num) (by omega), Nat.clog_le_of_le_pow h2.le, Nat.le_pow_clog (by norm_num) _⟩
omit X in theorem Limb.sane {f} (h : Limb f) : f.Sane := by
  obtain ⟨b1, b2, b3⟩ := h.bits
  exact ⟨by have := h.2.2.2; omega, b1, by omega, fun _ => ⟨by omega, b3⟩⟩
omit X in theorem Limb.len {f} (h : Limb f) : f.count * f.bits ≤ 2 ^ 21 ∧ f.len ≤ 2 ^ 20 := by
  have := Nat.mul_le_mul h.2.2.2 h.bits.2.1
  exact ⟨by omega, by unfold Form.len; omega⟩
omit X in theorem plus_fine {f : Form} {a b} (h : Limb f) (ha : a.length = f.count) (hb : b.length = f.count) :
    (plus f a b).length = f.count ∧ ∀ x ∈ plus f a b, x < f.modulus := by
  refine ⟨by simp [plus, ha, hb], fun x hx => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  simp only [plus, List.getElem_zipWith]
  exact Nat.mod_lt _ (by have := h.1; omega)

omit X in theorem added_spec (w : Wide) (v : moulin_core.pack.Vector) (sums : Slice U8) (limb : Slice U32) (h : Limb (formOf v))
    (hs : sums.val.length = (formOf v).len) (hl : limb.val.length = v.count.val) :
    late.added v sums limb ⦃ r => nats r.val = plus (formOf v) ((formOf v).read (bytes sums.val)) (nats limb.val) ⦄ := by
  have hb := h.bits
  unfold late.added
  refine spec_bind (read_words (sane_fine w h.sane) (by have : (formOf v).bits = v.bits.val := rfl; omega) hs) fun r hr => ?_
  have lr : r.val.length = v.count.val := by rw [← nats_length, hr, read_count]; rfl
  unfold late.added_loop
  refine rewrite_loop _ r (by simp [plus, read_count, lr, hl]; rfl) (fun i it it' t hi hi' e ht => ?_)
    fun it it' s e => by simp only [late.added_loop.body, e, bind_tc_ok]; rfl
  simp only [late.added_loop.body, e, bind_tc_ok]
  have m : (formOf v).modulus = v.modulus.val := rfl
  have h1 := h.1
  step as ⟨a, ha⟩
  step as ⟨b, hb'⟩
  step as ⟨c, hc⟩
  have la : a.val < 2 ^ 30 := by
    rw [ha, ht, hr]
    exact (getD_lt (fun x hx => unpack_lt hx) (by positivity) _).trans_le (Nat.pow_le_pow_right (by norm_num) hb.2.1)
  have ec : c.val = b.val := by rw [hc]; simp
  step as ⟨d, hd⟩
  step as ⟨x, hx⟩
  step as ⟨_, back, _, hback⟩
  refine ⟨x, by rw [hback], ?_⟩
  have hc' : i.val < v.count.val := lr ▸ hi'
  rw [List.getD_eq_getElem _ _ (by simp only [plus, List.length_zipWith, read_count, nats_length, hl]; exact lt_min hc' hc')]
  simp only [plus, List.getElem_zipWith]
  rw [hx, hd, ec, hb', ha, ht, hr, List.getD_eq_getElem _ _ (by rw [read_count]; exact hc')]
  simp [nats, m]

/-- The job names limb j of own in the rows, and its place in the reply. -/
def JobAt (fs : List Form) (rows : List (List ℕ)) (own : List (List ℕ)) (j : ℕ) (job : Array Usize 3#usize) : Prop :=
  ∃ r a b : Usize, job.val = [r, a, b] ∧ r.val < rows.length ∧ a.val + (formAt fs j).count ≤ (rows.getD r.val []).length ∧
    ((rows.getD r.val []).drop a.val).take (formAt fs j).count = own.getD j [] ∧ b.val = len (fs.take j)
/-- Limb j of the table. -/
def piece (fs : List Form) (y : Bytes) (own : List (List ℕ)) (j : ℕ) : Bytes :=
  Wire.pack (formAt fs j).bits (plus (formAt fs j) ((read fs y).getD j []) (own.getD j []))

omit X in theorem limb_bytes_spec (w : Wide) {fs own j} (v : moulin_core.pack.Vector) (reply : Slice U8) (rows : Slice (alloc.vec.Vec U32)) (job)
    (hj : j < fs.length) (hv : formOf v = formAt fs j) (h : Limb (formAt fs j)) (hl : len fs ≤ reply.val.length)
    (hjob : JobAt fs (rows.val.map (nats ·.val)) own j job) :
    late.limb_bytes v reply rows job ⦃ y => bytes y.val = piece fs (bytes reply.val) own j ∧ y.val.length ≤ 2 ^ 20 ⦄ := by
  obtain ⟨r, a, b, ej, hr, ha, hown, hb⟩ := hjob
  have hr' : r.val < rows.val.length := by simpa using hr
  rw [List.getD_eq_getElem _ _ hr, List.getElem_map, ← hv] at ha hown
  rw [nats_length] at ha
  have l1 := h.len; have l2 := len_take_succ fs j; have l3 := len_take_le fs (j + 1)
  rw [← hv] at l1 l2 h
  have cnt : (formOf v).count = v.count.val := rfl
  have bts : (formOf v).bits = v.bits.val := rfl
  have m : (formOf v).modulus = v.modulus.val := rfl
  have big := rows.val[r.val].property
  have big' := reply.property
  unfold late.limb_bytes
  have ix (k : Usize) (x : Usize) (hk : job.val[k.val]? = some x) : Array.index_usize job k = ok x := by
    simp [Array.index_usize, hk]
  rw [ix 2#usize b (by simp [ej]), ix 0#usize r (by simp [ej]), ix 1#usize a (by simp [ej])]
  simp only [bind_tc_ok]
  refine spec_bind (vector_len (by rw [w, ← cnt, ← bts]; omega)) fun n hn => ?_
  step as ⟨e, he⟩
  refine spec_bind (slice_range reply (by omega) (by omega)) fun sums hs => ?_
  step as ⟨row, hrow⟩
  step as ⟨e', he'⟩
  step as ⟨limb, hlimb, _⟩
  refine spec_bind (vector_len (by rw [w, ← cnt, ← bts]; omega)) fun n' _ => ?_
  have ls : sums.val.length = (formOf v).len := by
    rw [← bytes_length, hs, List.length_take, List.length_drop, bytes_length]; omega
  have el : nats limb.val = own.getD j [] := by
    rw [← hown, hlimb, hrow, he', cnt]; simp [nats, List.slice, List.map_take, List.map_drop]
  have ll : limb.val.length = v.count.val := by rw [hlimb, hrow]; simp [List.slice]; omega
  refine spec_bind (added_spec w v sums limb h ls ll) fun s hsum => ?_
  have fine := plus_fine (a := (formOf v).read (bytes sums.val)) (b := nats limb.val) h (read_count _ _) (by rw [nats_length, ll, cnt])
  rw [← hsum, nats_length] at fine
  have h1 := h.1; have h2 := h.2.1; have h4 := h.2.2.2
  refine spec_mono (Refine.Graupel.write_spec _ _ _ (by omega) (fun x hx => ?_) (by simp; rw [w]; omega)) fun y hy => ?_
  · exact fine.2 _ (List.mem_map_of_mem (by simpa using hx))
  · have : bytes y.val = piece fs (bytes reply.val) own j := by
      rw [hy, pack_eq (by omega), deref_val, hsum, piece, read_getD _ hj, ← hv, el, hs, he, hn, hb, h.2.2.1, m]
      simp
    refine ⟨this, ?_⟩
    rw [← bytes_length, hy, List.length_append, Refine.Graupel.pack_length]
    have := Refine.Graupel.size_bound (m := v.modulus.val) (by omega)
    have s30 : (v.modulus.val - 1).size ≤ 30 := Nat.size_le.2 (by omega)
    have := Nat.mul_le_mul (fine.1 ▸ h4) s30
    simp; omega

theorem jobs_spec (hU : Forms U) (w : Wide) (forms : Slice moulin_core.pack.Vector) (R : ℕ → List (List ℕ))
    (hf : ∀ f ∈ formsOf forms.val, Limb f) (hlen : len (formsOf forms.val) < 2 ^ 29)
    (hR : ∀ r < 72, (R r).length = (shape r).primes.length ∧ ∀ v ∈ R r, v.length = (shape r).count)
    (hn : ((List.range 72).flatMap R).length < forms.val.length)
    (hc : ∀ j < ((List.range 72).flatMap R).length, (((List.range 72).flatMap R).getD j []).length = (formAt (formsOf forms.val) j).count) :
    late.jobs forms ⦃ x => x.1.val.length = ((List.range 72).flatMap R).length ∧ x.2.val = len ((formsOf forms.val).take x.1.val.length) ∧
      ∀ j (h : j < x.1.val.length), JobAt (formsOf forms.val) (upTo 72 fun r => (R r).flatten) ((List.range 72).flatMap R) j x.1.val[j] ⦄ := by
  set fs := formsOf forms.val with efs
  set own := (List.range 72).flatMap R with eown
  have split (r : ℕ) (hr : r < 72) : ∃ rest, own = (List.range r).flatMap R ++ R r ++ rest := by
    obtain ⟨k, hk⟩ : ∃ k, 72 = r + 1 + k := ⟨72 - (r + 1), by omega⟩
    exact ⟨_, by rw [eown, hk, List.range_add, List.flatMap_append, List.range_succ, List.flatMap_append, List.flatMap_singleton]⟩
  let I (n : ℕ) (x : alloc.vec.Vec (Array Usize 3#usize) × Usize) : Prop := x.1.val.length = n ∧ x.2.val = len (fs.take n) ∧
    ∀ j (h : j < x.1.val.length), JobAt fs (upTo 72 fun r => (R r).flatten) own j x.1.val[j]
  unfold late.jobs
  refine spec_bind hU.rows fun rows hrows => ?_
  have lrows : rows.val.length = 72 := hrows.length_eq.trans shapes_length
  have row (r : Usize) (hr : r.val < 72) : RowIs (rows.val[r.val]'(by omega)) (shape r.val) := by
    have := List.Forall₂.get hrows (by omega : r.val < _) (shapes_length ▸ hr)
    rwa [shape, List.getD_eq_getElem _ _ (shapes_length ▸ hr)]
  unfold late.jobs_loop0
  refine index_loop _ (fun r x => I ((List.range r).flatMap R).length x) _ _ _ _ (by simp) (by simp [I]) ?_ ?_
  · rintro r it it' ⟨jobs, a⟩ hr e hI
    have hr : r.val < 72 := by simpa [lrows] using hr
    obtain ⟨rest, eo⟩ := split r hr
    obtain ⟨-, -, hp, hcount⟩ := row r hr
    have lp : (rows.val[r.val]'(by omega)).primes.val.length = (R r.val).length := by rw [(hR r hr).1, ← hp, nats_length]
    have cmax : (shape r.val).count ≤ 61440 := by have := (shape_fine r hr).2.2.2.2.1; split at this <;> omega
    have pmax : (R r.val).length ≤ 34 := (hR r hr).1 ▸ (shape_fine r hr).2.1
    simp only [late.jobs_loop0.body, e, bind_tc_ok]
    step as ⟨r1, hr1⟩
    unfold late.jobs_loop0_loop0
    refine spec_bind (index_loop _ (fun i x => I (((List.range r.val).flatMap R).length + i) x)
      (fun x => I ((List.range (r.val + 1)).flatMap R).length x) _ _ (jobs, a) (by simp) (by simpa using hI) ?_ ?_) fun x hx => ?_
    · rintro i it it' ⟨jobs, a⟩ hi e ⟨h1, h2, h3⟩
      dsimp only at h1 h2 h3
      have hi : i.val < (R r.val).length := by simpa [hr1, lp] using hi
      have lt : jobs.val.length < own.length := by rw [eo, h1]; simp; omega
      have mem := hf _ (formAt_mem (fs := fs) (j := jobs.val.length) (by simp [efs, formsOf]; omega))
      have l1 := mem.len; have l2 := len_take_succ fs jobs.val.length; have l3 := len_take_le fs (jobs.val.length + 1)
      have fp := forms.property
      simp only [late.jobs_loop0_loop0.body, e, bind_tc_ok]
      step as ⟨v, hv⟩
      have ev : formOf v = formAt fs jobs.val.length := by
        rw [formAt_eq (by simp [efs, formsOf]; omega), hv]; simp [efs, formsOf]
      have cnt : (formOf v).count = v.count.val := rfl
      have bts : (formOf v).bits = v.bits.val := rfl
      refine spec_bind (vector_len (by rw [w, ← cnt, ← bts, ev]; omega)) fun n hn' => ?_
      step as ⟨r2, hr2⟩
      have := Nat.mul_le_mul (hi.le.trans pmax) cmax
      step as ⟨c, hc'⟩
      step as ⟨jobs1, hj1⟩
      have : a.val + n.val ≤ Usize.max := by rw [hn', ev, w]; rw [← h1] at h2; omega
      step as ⟨a1, ha1⟩
      refine ⟨_, rfl, by simp [hj1, h1]; omega, by dsimp only; rw [ha1, hn', ev, ← Nat.add_assoc, ← h1, l2, h2, h1], fun j hj => ?_⟩
      simp only [hj1, List.getElem_append]
      split
      · exact h3 _ _
      · have ej : j = jobs.val.length := by simp [hj1] at hj; omega
        have at' : own.getD j [] = (R r.val).getD i.val [] := by
          rw [eo, ej, h1, List.append_assoc, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left,
            List.getD_append _ _ _ _ hi]
        have cj : (formAt fs j).count = (shape r.val).count := by
          rw [← hc j (ej ▸ lt), at', List.getD_eq_getElem _ _ hi]; exact (hR r hr).2 _ (List.getElem_mem hi)
        have pc := flatten_piece (R r.val) i.val (hR r hr).2 hi
        refine ⟨r, c, a, by simp, by simpa using hr, ?_, ?_, by rw [h2, ej, h1]⟩ <;>
          rw [List.getD_eq_getElem _ _ (by simpa using hr), upTo_getElem, cj, hc', hr2, hcount]
        · exact pc.2
        · rw [pc.1, at']
    · rintro it it' ⟨jobs, a⟩ e hI
      simp only [late.jobs_loop0_loop0.body, e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [show r1.primes.len.val = (R r.val).length by simp [hr1, lp]] at hI
      rwa [show (List.range (r.val + 1)).flatMap R = (List.range r.val).flatMap R ++ R r.val by
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton], List.length_append]
    · exact (spec_ok _).2 ⟨_, rfl, hx⟩
  · rintro it it' ⟨jobs, a⟩ e hI
    simp only [late.jobs_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [show rows.len.val = 72 by simp [lrows]] at hI
    exact ⟨hI.1, hI.1 ▸ hI.2.1, hI.2.2⟩

omit X in theorem add_limbs_spec (w : Wide) (table : alloc.vec.Vec U8) (forms : Slice moulin_core.pack.Vector) (reply rows)
    (jobs : Slice (Array Usize 3#usize)) (B : ℕ → Bytes) (hl : forms.val.length = jobs.val.length) (few : jobs.val.length ≤ 64)
    (room : table.val.length ≤ 2 ^ 40)
    (h : ∀ k (hk : k < jobs.val.length), late.limb_bytes (forms.val[k]'(hl ▸ hk)) reply rows jobs.val[k] ⦃ y =>
      bytes y.val = B k ∧ y.val.length ≤ 2 ^ 20 ⦄) :
    late.add_limbs table forms reply rows jobs ⦃ y => bytes y.val = bytes table.val ++ (List.range jobs.val.length).flatMap B ∧
      y.val.length ≤ table.val.length + 2 ^ 26 ⦄ := by
  unfold late.add_limbs late.add_limbs_loop0
  refine spec_bind (index_loop _ (fun k (v : alloc.vec.Vec (alloc.vec.Vec U8)) => v.val.length = k ∧
      ∀ j (hj : j < v.val.length), bytes v.val[j].val = B j ∧ v.val[j].val.length ≤ 2 ^ 20)
    (fun v => v.val.length = jobs.val.length ∧ ∀ j (hj : j < v.val.length), bytes v.val[j].val = B j ∧ v.val[j].val.length ≤ 2 ^ 20)
    _ _ _ (by simp) (by simp) ?_ ?_) fun written hw => ?_
  · rintro k it it' v hk e ⟨h1, h2⟩
    have hk : k.val < jobs.val.length := by simpa using hk
    simp only [late.add_limbs_loop0.body, e, bind_tc_ok]
    step as ⟨f, hf⟩
    step as ⟨a, ha⟩
    refine spec_bind (hf ▸ ha ▸ h k hk) fun y hy => ?_
    step as ⟨v1, hv1⟩
    refine ⟨_, rfl, by simp [hv1, h1], fun j hj => ?_⟩
    simp only [hv1, List.getElem_append]
    split
    · exact h2 _ _
    · have : j = k.val := by simp [hv1] at hj; omega
      simpa [this] using hy
  · rintro it it' v e hv
    simp only [late.add_limbs_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hv⟩
  unfold late.add_limbs_loop1
  refine index_loop _ (fun k (v : alloc.vec.Vec U8) => bytes v.val = bytes table.val ++ (List.range k).flatMap B ∧
    v.val.length ≤ table.val.length + 2 ^ 20 * k) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro k it it' v hk e ⟨h1, h2⟩
    have hk : k.val < written.val.length := by simpa using hk
    have := hw.2 k hk
    simp only [late.add_limbs_loop1.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    refine spec_bind (extend_spec v _ (by rw [w, deref_val, hx]; omega)) fun v1 hv1 => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · rw [hv1, bytes_append, h1, deref_val, hx, this.1, List.range_succ, List.flatMap_append]; simp
    · rw [hv1, List.length_append, deref_val, hx]; omega
  · rintro it it' v e hv
    simp only [late.add_limbs_loop1.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [show written.len.val = jobs.val.length by simp [hw.1]] at hv
    exact ⟨hv.1, by omega⟩

/-- The uploaders' sums plus the rows and t on the opened values. -/
def sumsOf (U : Outside) (v : Public) (y : Bytes) : List (List ℕ) :=
  List.zipWith3 (fun f a b => List.zipWith (fun x y => (x + y) % f.modulus) a b) (ofUploaders 24) (read (ofUploaders 24) y)
    (formAll U v.seed v.opened v.gamma v.rho 0)
omit X in theorem sumsOf_length (v y) : (sumsOf U v y).length = 1397 :=
  (zip3_length _ _ _ _ (read_length _ _) (formAll_fine ..).length_eq.symm).trans uploads_length
omit X in theorem sumsOf_getD (v y) {j} (hj : j < 1397) : (sumsOf U v y).getD j [] = plus (formAt (ofUploaders 24) j)
    ((read (ofUploaders 24) y).getD j []) ((formAll U v.seed v.opened v.gamma v.rho 0).getD j []) :=
  zip3_getD _ _ _ _ _ _ _ _ j (uploads_length ▸ hj) (by rwa [read_length, uploads_length])
    (by rwa [← (formAll_fine ..).length_eq, uploads_length])
omit X in theorem sumsOf_fine (v y) {j} (hj : j < 1397) : ((sumsOf U v y).getD j []).length = (formAt (ofUploaders 24) j).count ∧
    ∀ x ∈ (sumsOf U v y).getD j [], x < (formAt (ofUploaders 24) j).modulus := by
  have hj' := uploads_length ▸ hj
  rw [sumsOf_getD _ _ hj]
  exact plus_fine (upload_form _ (formAt_mem hj')) (by rw [read_getD _ hj', read_count])
    (forall₂_getD (formAll_fine (U := U) v.seed v.opened v.gamma v.rho 0) ⟨0, 0, 0⟩ [] hj').1
omit X in theorem formAt_limb {j} (hj : j < 1396) : formAt (ofUploaders 24) j = formAt limbForms j :=
  List.getD_append _ _ _ _ (limbForms_size.1 ▸ hj)
omit X in theorem formAt_last : formAt (ofUploaders 24) 1396 = .mod q 1536 := by
  show (limbForms ++ [_]).getD _ _ = _
  rw [List.getD_append_right _ _ _ _ limbForms_size.1.le, limbForms_size.1]; rfl
omit X in theorem dropLast_getD (v y) {j} (hj : j < 1396) : (sumsOf U v y).dropLast.getD j [] = (sumsOf U v y).getD j [] := by
  have := sumsOf_length (U := U) v y
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by omega), List.getElem_dropLast]
omit X in theorem limbs_fine (v y) : List.Forall₂ (fun (f : Form) v => v.length = f.count ∧ ∀ x ∈ v, x < f.modulus) limbForms
    (sumsOf U v y).dropLast :=
  forall₂_of_getD ⟨0, 0, 0⟩ [] (by simp [sumsOf_length, limbForms_size.1]) fun j hj => by
    have hj := limbForms_size.1 ▸ hj
    have := sumsOf_fine (U := U) v y (j := j) (by omega)
    rwa [formAt_limb hj, ← dropLast_getD _ _ hj] at this
omit X in theorem last_eq (v y) : (sumsOf U v y).getLastD [] = (sumsOf U v y).getD 1396 [] := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, sumsOf_length, List.getD_eq_getElem?_getD]
omit X in theorem ints_slice {x : List I64} {n a b : ℕ} {f : ℕ → ℤ} (h : ints x = upTo n f) (hb : b ≤ n) :
    ints (x.slice a b) = upTo (b - a) fun k => f (a + k) := by
  rw [List.slice, ints, List.map_take, List.map_drop, ← ints, h]
  exact List.ext_getElem (by simp; omega) fun i h1 h2 => by simp

omit X in theorem ofFn_residues {n : ℕ} (l : List ℕ) (hl : l.length = n) (h : ∀ x ∈ l, x < q) :
    l = List.ofFn fun i : Fin n => ((l.getD i 0 : ℕ) : Fq).val :=
  List.ext_getElem (by rw [hl, List.length_ofFn]) fun i h1 h2 => by
    rw [List.getElem_ofFn, List.getD_eq_getElem _ _ h1, ZMod.val_cast_of_lt (h _ (List.getElem_mem h1))]
omit X in theorem add_rows_loop_spec (w : Wide) (forms : Slice moulin_core.pack.Vector) (reply : Slice U8) (rows : alloc.vec.Vec (alloc.vec.Vec U32))
    (jobs : alloc.vec.Vec (Array Usize 3#usize)) (v3 : alloc.vec.Vec U8) (i5 : Usize) (flat own) (hf : formsOf forms.val = ofUploaders 24)
    (hl : len (ofUploaders 24) ≤ reply.val.length) (hrows : rows.val.map (nats ·.val) = flat) (j1 : jobs.val.length = 1396)
    (j3 : ∀ j (h : j < jobs.val.length), JobAt (ofUploaders 24) flat own j jobs.val[j]) (e5 : i5.val = 22) (l3 : v3.val.length = 32) :
    late.Late.add_rows_loop ⟨0#usize, i5⟩ v3 forms reply rows jobs ⦃ x =>
      bytes x.val = bytes v3.val ++ (List.range 1396).flatMap (piece (ofUploaders 24) (bytes reply.val) own) ⦄ := by
  have w' : Usize.max = 2 ^ 64 - 1 := w
  have lf : forms.val.length = 1397 := by rw [← uploads_length, ← hf]; simp [formsOf]
  have c64 : late.LIMBS_AT_ONCE.val = 64 := by unfold late.LIMBS_AT_ONCE; rfl
  unfold late.Late.add_rows_loop
  let B := piece (ofUploaders 24) (bytes reply.val) own
  refine index_loop _ (fun k (x : alloc.vec.Vec U8) => bytes x.val = bytes v3.val ++ (List.range (min (64 * k) 1396)).flatMap B ∧
      x.val.length ≤ 32 + 2 ^ 26 * k) _ _ _ _ (by simp) (by simp [l3]) ?_ ?_
  · rintro k it it' x hk e ⟨h1, h2⟩
    simp only [late.Late.add_rows_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨k1, hk1⟩
    step as ⟨m, hm⟩
    rw [c64] at ha hm
    refine spec_bind (Pₘ := fun b : Usize => b.val = min (64 * (k.val + 1)) 1396) (by
      split <;> refine (spec_ok _).2 ?_ <;> scalar_tac) fun b hb => ?_
    step as ⟨fs, hfs, lfs⟩
    step as ⟨js, hjs, ljs⟩
    have lf' : fs.val.length = b.val - a.val := lfs
    have lj' : js.val.length = b.val - a.val := ljs
    refine spec_bind (add_limbs_spec w x fs reply _ js (fun i => B (a.val + i)) (by omega) (by omega) (by omega) fun i hi => ?_)
      fun y hy => (spec_ok _).2 ⟨_, rfl, ?_, by omega⟩
    · have hj : a.val + i < 1396 := by omega
      refine limb_bytes_spec w _ reply _ _ (by rw [uploads_length]; omega) ?_
        (upload_form _ (formAt_mem (by rw [uploads_length]; omega))) hl ?_
      · rw [formAt_eq (by rw [uploads_length]; omega)]; simp [hfs, ← hf, formsOf, List.slice]
      · rw [deref_val, hrows]
        have := j3 (a.val + i) (by omega)
        simpa [hjs, List.slice] using this
    · rw [hy.1, h1, List.append_assoc, lj', show min (64 * (k.val + 1)) 1396 = min (64 * k.val) 1396 + (b.val - a.val) by omega,
        List.range_add, List.flatMap_append, List.flatMap_map, show min (64 * k.val) 1396 = a.val by omega]
  · rintro it it' x e hx
    simp only [late.Late.add_rows_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [e5] using hx.1⟩

theorem add_rows_spec (hU : Lawful U) (s : late.Late) (v : Public) (forms : Slice moulin_core.pack.Vector) (reply : Slice U8)
    (hf : formsOf forms.val = ofUploaders 24) (hl : len (ofUploaders 24) ≤ reply.val.length) (ht : bytes s.public.table.val = v.seed)
    (ho : ints s.opened.val = upTo At.bits v.opened) (hρ : fixed 32 s.public.rho.val = v.rho) :
    late.Late.add_rows s forms reply ⦃ r => ∃ table t, r = { s with «public» := { s.public with table := table, t := t } } ∧
      bytes table.val = v.seed ++ write limbForms (sumsOf U v (bytes reply.val)).dropLast ∧
      Below q t.val fun i : Fin 1536 => ((((sumsOf U v (bytes reply.val)).getLastD []).getD i 0 : ℕ) : Fq) ⦄ := by
  obtain ⟨w, -, hH, -, hF⟩ := id hU
  have w' : Usize.max = 2 ^ 64 - 1 := w
  have lseed : v.seed.length = 32 := by simp [Public.seed, Wire.le, Wire.pack]
  have lt : s.public.table.val.length = 32 := by rw [← bytes_length, ht, lseed]
  have lo : s.opened.val.length = 222784 := by rw [← ints_length, ho, upTo_length]
  have lf : forms.val.length = 1397 := by rw [← uploads_length, ← hf]; simp [formsOf]
  have sane := (uploads_sane 24).2.1
  let R (r : ℕ) := formRow U v.seed v.opened v.gamma (shape r) 0
  have all : formAll U v.seed v.opened v.gamma v.rho 0 =
      (List.range 72).flatMap R ++ [List.ofFn fun i => (tPart U v.opened v.rho i).val] := by
    rw [formAll, zipIdx_shapes fun s r => formRow U v.seed v.opened v.gamma s ((0 : ℕ → ℕ → ℤ) r)]; rfl
  have fine := formAll_fine (U := U) v.seed v.opened v.gamma v.rho 0
  have lown : ((List.range 72).flatMap R).length = 1396 := by
    have := fine.length_eq; rw [all, uploads_length, List.length_append, List.length_singleton] at this; omega
  have get (j) (hj : j < 1396) : (formAll U v.seed v.opened v.gamma v.rho 0).getD j [] = ((List.range 72).flatMap R).getD j [] := by
    rw [all, List.getD_append _ _ _ _ (lown ▸ hj)]
  unfold late.Late.add_rows
  have sd : graupel.table.SEED.val = 32 := by unfold graupel.table.SEED; rfl
  step as ⟨z, back, hz, hback⟩
  step as ⟨s1, hs1, _⟩
  step as ⟨s2, hs2⟩
  step as ⟨r, r1, r2⟩
  step as ⟨s4, hs4, _⟩
  refine spec_bind (gamma_opened_spec s4 v (by rw [hs4, ints_slice ho (by rw [r2]), r1, r2])) fun g hg => ?_
  have es : bytes (back s2).val = v.seed := by
    rw [← ht, hback]; congr 1
    simp [hs2, hs1, List.slice, sd, List.take_of_length_le lt.le, Array.from_slice, lt]
  step as ⟨s6, hs6⟩
  refine spec_bind (rows_spec hU _ _ _ _ v.opened v.gamma 0 (by rw [deref_val, ho]) (by rw [deref_val, hg])
    (fun k => (opened_sizes v k).1.trans (by norm_num)) (fun k => (opened_sizes v k).2.1.trans (by norm_num)) (by simp)
    (.inl ⟨by rw [hs6]; rfl, rfl⟩)) fun rows hrows => ?_
  rw [es] at hrows
  refine spec_bind (jobs_spec hF w forms R (fun f h => upload_form f (hf ▸ h)) (hf ▸ sane) (fun r hr => ?_) (by omega)
    fun j hj => ?_) fun ⟨jobs, at'⟩ ⟨j1, j2, j3⟩ => ?_
  · have := formRow_fine (U := U) v.seed v.opened v.gamma 0 hr
    refine ⟨this.length_eq.symm, fun x hx => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact (List.Forall₂.get this (this.length_eq ▸ hi) hi).1
  · rw [lown] at hj
    rw [← get j hj, hf]
    exact (forall₂_getD fine ⟨0, 0, 0⟩ [] (by rw [uploads_length]; omega)).1
  dsimp only at j1 j2 j3
  rw [lown] at j1
  rw [hf] at j2 j3
  rw [j1] at j2
  step as ⟨r', r1', r2'⟩
  step as ⟨s7, hs7, _⟩
  refine spec_bind (t_part_spec hH _ s7 v.opened (by rw [hs7, ints_slice ho (by rw [r2']; decide), r1', r2']; rfl)
    fun k => (opened_sizes v k).1.trans (by norm_num)) fun t ht' => ?_
  rw [hρ] at ht'
  step as ⟨last, hlast⟩
  have el : formOf last = formAt (ofUploaders 24) 1396 := by
    rw [formAt_eq (by rw [uploads_length]; omega), hlast]; simp [← hf, formsOf, j1]
  have lm : Limb (formOf last) := el ▸ upload_form _ (formAt_mem (by rw [uploads_length]; omega))
  have l1 := lm.len; have l2 := len_take_succ (ofUploaders 24) 1396; have l3 := len_take_le (ofUploaders 24) (1396 + 1)
  rw [← el] at l2
  have cnt : (formOf last).count = last.count.val := rfl
  have bts : (formOf last).bits = last.bits.val := rfl
  refine spec_bind (vector_len (by rw [w, ← cnt, ← bts]; omega)) fun n hn => ?_
  step as ⟨e, he⟩
  refine spec_bind (slice_range reply (by omega) (by omega)) fun s8 hs8 => ?_
  have c1536 : last.count.val = 1536 := by rw [← cnt, el, formAt_last]; rfl
  refine spec_bind (added_spec w last s8 _ lm (by rw [← bytes_length, hs8, List.length_take, List.length_drop, bytes_length]; omega)
    (by rw [deref_val, ht'.length, c1536])) fun v1 hv1 => ?_
  have ev1 : nats v1.val = (sumsOf U v (bytes reply.val)).getD 1396 [] := by
    rw [hv1, sumsOf_getD _ _ (by omega), read_getD _ (by rw [uploads_length]; omega), ← el, hs8, he, hn, j2, Nat.add_sub_cancel_left,
      deref_val, ht', all, List.getD_append_right _ _ _ _ lown.le, lown, Nat.sub_self, List.getD_cons_zero]
  have f1 := sumsOf_fine (U := U) v (bytes reply.val) (j := 1396) (by omega)
  rw [formAt_last, ← ev1] at f1
  refine spec_bind (narrow_spec _ fun a ha => (f1.2 _ (List.mem_map_of_mem (by simpa using ha))).trans (by decide)) fun v2 hv2 => ?_
  refine spec_bind (len_ok w (fun f h => sane_fine w (Limb.sane (upload_form f (hf ▸ h)))) (by rw [hf]; omega)) fun n3 hn3 => ?_
  rw [hf] at hn3
  step as ⟨v3, hv3⟩
  have c64 : late.LIMBS_AT_ONCE.val = 64 := by unfold late.LIMBS_AT_ONCE; rfl
  step as ⟨i5, hi5⟩
  have e5 : i5.val = 22 := by rw [hi5, c64]; simp [j1]
  refine spec_bind (add_rows_loop_spec w forms reply rows jobs v3 i5 _ _ hf hl hrows j1 j3 e5 (by rw [hv3, lt]))
    fun v4 hv4 => (spec_ok _).2 ⟨v4, v2, rfl, ?_, ?_⟩
  · rw [hv4, hv3, ht, write_range _ _ (limbs_fine ..).length_eq.symm, limbForms_size.1]
    refine congrArg _ (List.flatMap_congr fun j hj => ?_)
    have hj := List.mem_range.1 hj
    rw [dropLast_getD _ _ hj, sumsOf_getD _ _ (by omega), get j hj, ← formAt_limb hj]; rfl
  · rw [Below, hv2, deref_val, last_eq, ← ev1]
    exact ofFn_residues _ f1.1 f1.2
end Assemble
end Refine.GraupelKeygen
