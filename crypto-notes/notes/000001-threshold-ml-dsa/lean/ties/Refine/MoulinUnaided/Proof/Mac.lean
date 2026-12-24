import Refine.MoulinUnaided.Statement.Rows
import Refine.MoulinUnaided.Proof.CoreField
import Refine.MoulinUnaided.Proof.Loops
/-! # src/mac.rs: rows and openings -/
noncomputable section
namespace Refine.MoulinUnaided
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin _root_.MoulinUnaided Rust moulin_unaided moulin_mpc Finset
variable {n w : ℕ} {first : Bool} {S : RowsOf n w} {a : Fin n → Fin w → F} {y₀ : Fin n → F}

theorem keys_val : mac.KEYS.val = 3 := by unfold mac.KEYS; rfl
theorem Stores.rows_le {R} (h : Stores R first S) : n ≤ Usize.max := h.keys.length ▸ R.keys.property
theorem Stores.size_le {R} (h : Stores R first S) : n * w ≤ Usize.max := h.ties.length ▸ R.ties.property
theorem Stores.one_word {R} (h : Stores R first S) : Word R.one (if first then 1 else 0 : Fp) := by
  unfold Word; rw [h.one]; cases first <;> rfl
theorem coords_group {m} (x : Fin m → Fp) {i : ℕ} (c : Fin 3) (h : 3 * i + c.val < m) :
    coords (group x i) c = x ⟨3 * i + c, h⟩ := by
  simp [group, h]
theorem ungroup_at {m} (v : Fin n → F) {r : ℕ} (hr : r < n) (c : Fin 3) (h : 3 * r + c.val < m) :
    ungroup v ⟨3 * r + c, h⟩ = coords (v ⟨r, hr⟩) c := by
  have h1 : (3 * r + c.val) / 3 = r := by omega
  have h2 : (3 * r + c.val) % 3 = c.val := by omega
  simp only [ungroup, h1, h2, hr, dif_pos]

variable [X : Ext]
theorem rows_rows {R} (h : Stores R first S) : mac.Rows.rows R ⦃ r => r.val = n ⦄ := by
  unfold mac.Rows.rows
  rw [secret_deref, bind_tc_ok]
  exact (spec_ok _).2 (by simpa using h.keys.length)
omit X in
theorem opening_rows {o} (h : Opens o first S a y₀) : mac.Opening.impl.rows o ⦃ r => r.val = n ⦄ :=
  (spec_ok _).2 (by simpa using h.known.length)

theorem rows_mask {n w R first} {S : RowsOf n w} (h : Stores R first S) {r k : Usize} (hr : r.val < n) (hk : k.val < w) :
    mac.Rows.mask R r k ⦃ m => Word m (S.mask ⟨r, hr⟩ ⟨k, hk⟩) ⦄ := by
  have lt := flat_lt hr hk
  have le := h.size_le
  unfold mac.Rows.mask
  rw [secret_deref, bind_tc_ok]
  refine spec_bind (Usize.mul_spec (by rw [h.width]; omega)) fun i hi => ?_
  rw [h.width] at hi
  refine spec_bind (Usize.add_spec (by omega)) fun j hj => ?_
  refine spec_mono (h.masks.upto.vec_index (i := j) (by omega)) fun m hm => hm.congr (flat_eq _ _ _ _ (by rw [hj, hi]))

omit X in
theorem element_spec {m} {l : Slice U64} {x : Fin m → Fp} (h : Below P l.val x) {i : Usize} (hi : 3 * i.val + 2 < m) :
    mac.element l i ⦃ e => Elt e (group x i) ⦄ := by
  have le : m ≤ Usize.max := h.length ▸ l.property
  have three := keys_val
  unfold mac.element
  refine spec_bind (Usize.mul_spec (by rw [three]; omega)) fun i1 h1 => ?_
  rw [three] at h1
  refine spec_bind (h.upto.slice_index (i := i1) (by omega)) fun f0 h0 => ?_
  refine spec_bind (Usize.mul_spec (by rw [three]; omega)) fun i2 h2 => ?_
  rw [three] at h2
  refine spec_bind (Usize.add_spec (by simp; omega)) fun i3 h3 => ?_
  replace h3 : i3.val = 3 * i.val + 1 := by simpa [h2] using h3
  refine spec_bind (h.upto.slice_index (i := i3) (by omega)) fun f1 h1' => ?_
  refine spec_bind (Usize.mul_spec (by rw [three]; omega)) fun i4 h4 => ?_
  rw [three] at h4
  refine spec_bind (Usize.add_spec (by simp; omega)) fun i5 h5 => ?_
  replace h5 : i5.val = 3 * i.val + 2 := by simpa [h4] using h5
  refine spec_bind (h.upto.slice_index (i := i5) (by omega)) fun f2 h2' => ?_
  refine (spec_ok _).2 (Elt.make (h0.congr ?_) (h1'.congr ?_) (h2'.congr ?_))
  · rw [coords_group x 0 (by simp; omega)]; exact congrArg x (Fin.ext h1)
  · rw [coords_group x 1 (by simp; omega)]; exact congrArg x (Fin.ext h3)
  · rw [coords_group x 2 hi]; exact congrArg x (Fin.ext h5)

/-! ## Forming an opening -/
omit X in
theorem combine_row {v f} {t : Fin n → Fin w → Fp} (hv : Below P v.val (flat t)) (hf : Elts f.val (flat a)) (r : Fin n)
    {i j : Usize} (hi : i.val = r.val * w) (hj : j.val = r.val * w + w) {s y} (hs : Elt s y) :
    mac.Rows.combine_loop0_loop0 ⟨i, j⟩ v f s ⦃ s' => Elt s' (y + ∑ k, a r k * el (t r k)) ⦄ := by
  unfold mac.Rows.combine_loop0_loop0
  refine sum_loop Elt _ _ hi hj hs (fun i k it it' s y hi e hs => ?_) fun it it' s e => ?_
  · simp only [mac.Rows.combine_loop0_loop0.body, e, bind_tc_ok]
    have lt : i.val < n * w := hi ▸ flat_lt r.isLt k.isLt
    refine spec_bind (hf.upto.vec_index lt) fun b hb => ?_
    refine spec_bind (hv.upto.vec_index lt) fun c hc => ?_
    rw [flat_eq _ lt r k hi] at hb hc
    refine spec_bind (f3_scale hb hc) fun d hd => ?_
    exact spec_bind (f3_add hs hd) fun s' h => (spec_ok _).2 ⟨s', rfl, h⟩
  · simp only [mac.Rows.combine_loop0_loop0.body, e, bind_tc_ok]; rfl

theorem combine_spec {R} (h : Stores R first S) {c : Slice _} (hc : Elts c.val y₀) {f} (hf : Elts f.val (flat a)) :
    mac.Rows.combine R f c ⦃ o => Opens o first S a y₀ ⦄ := by
  have le := h.size_le
  unfold mac.Rows.combine
  refine spec_bind (rows_rows h) fun rows hr => ?_
  refine spec_bind (Usize.mul_spec (by rw [hr, h.width]; exact le)) fun i hi => ?_
  have e1 : f.len = i := UScalar.eq_of_val_eq (by rw [hi, hr, h.width]; simpa using hf.length)
  have e2 : c.len = rows := UScalar.eq_of_val_eq (by rw [hr]; simpa using hc.length)
  simp only [massert, e1, e2, if_true, bind_tc_ok]
  refine spec_bind (Pₘ := fun p => Elts p.val fun r => y₀ r + ∑ k, a r k * el (S.tie r k)) ?_
    fun p hp => (spec_ok _).2 ⟨h, hf, hp⟩
  unfold mac.Rows.combine_loop0
  refine spec_mono (push_loop Elt (fun p : alloc.vec.Vec _ => p.val) _ _ hr rfl (fun r it it' p lt e hp => ?_)
    fun it it' s e => ?_) fun _ h => h.elts
  · simp only [mac.Rows.combine_loop0.body, e, bind_tc_ok]
    refine spec_bind (hc.upto.slice_index lt) fun y hy => ?_
    refine row_ends lt h.width h.rows_le le fun i j hi hj => ?_
    refine spec_bind (combine_row h.ties hf ⟨r, lt⟩ hi hj hy) fun y1 h1 => ?_
    have := h.rows_le
    exact spec_bind (alloc.vec.Vec.push_spec p y1 (by omega)) fun p' hp' => (spec_ok _).2 ⟨p', y1, rfl, hp', h1⟩
  · simp only [mac.Rows.combine_loop0.body, e, bind_tc_ok]; rfl

omit X in
theorem power_spec {k : Usize} (hk : k.val < 3) : mac.power k ⦃ e => Elt e (basis ⟨k, hk⟩) ⦄ := by
  unfold mac.power
  refine spec_bind (Array.update_spec _ k _ (by simpa using hk)) fun e he => (spec_ok _).2 ?_
  have z : moulin_core.field.F3.ZERO.val = [moulin_core.field.Fp.ZERO, moulin_core.field.Fp.ZERO, moulin_core.field.Fp.ZERO] := by
    unfold moulin_core.field.F3.ZERO; rfl
  have of {u v w : U64} (h : e.val = [u, v, w]) {y : F} (h' : Elt (Array.make 3#usize [u, v, w]) y) : Elt e y := by
    unfold Elt at h' ⊢; rw [h]; exact h'
  have hv : e.val = moulin_core.field.F3.ZERO.val.set k.val moulin_core.field.Fp.ONE := by rw [he, Array.set_val_eq]
  rw [z] at hv
  have one (i : Fin 3) : Word moulin_core.field.Fp.ONE (coords (basis i) i) := by rw [coords_basis, if_pos rfl]; exact fp_one
  have zero {i j : Fin 3} (h : i ≠ j) : Word moulin_core.field.Fp.ZERO (coords (basis i) j) := by
    rw [coords_basis, if_neg h]; exact fp_zero
  obtain h | h | h : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 := by omega
  · rw [show (⟨k, hk⟩ : Fin 3) = 0 from Fin.ext h]; rw [h] at hv
    exact of hv (Elt.make (one 0) (zero (by decide)) (zero (by decide)))
  · rw [show (⟨k, hk⟩ : Fin 3) = 1 from Fin.ext h]; rw [h] at hv
    exact of hv (Elt.make (zero (by decide)) (one 1) (zero (by decide)))
  · rw [show (⟨k, hk⟩ : Fin 3) = 2 from Fin.ext h]; rw [h] at hv
    exact of hv (Elt.make (zero (by decide)) (zero (by decide)) (one 2))

theorem elements_spec {R} (h : Stores R first S) {c : Slice _} (hc : Elts c.val y₀) (hw : w ≤ 3) :
    mac.Rows.elements R c ⦃ o => Opens o first S (fun _ k => basis (k.castLE hw)) y₀ ⦄ := by
  have le := h.size_le
  unfold mac.Rows.elements
  simp only [secret_deref, bind_tc_ok]
  refine spec_bind (Pₘ := fun f => Elts f.val (flat fun (_ : Fin n) (k : Fin w) => basis (k.castLE hw))) ?_
    fun f hf => combine_spec h hc hf
  unfold mac.Rows.elements_loop
  refine spec_mono (push_loop Elt (fun p : alloc.vec.Vec _ => p.val) _ _ (by simpa using h.masks.length) rfl
    (fun i it it' p lt e hp => ?_) fun it it' s e => ?_) fun _ h => h.elts
  · simp only [mac.Rows.elements_loop.body, e, bind_tc_ok]
    have pos : 0 < w := Nat.pos_of_ne_zero fun z => by simp [z] at lt
    refine spec_bind (Usize.rem_spec i (by rw [h.width]; omega)) fun k hk => ?_
    rw [h.width] at hk
    have := Nat.mod_lt i.val pos
    refine spec_bind (power_spec (k := k) (by omega)) fun b hb => ?_
    refine spec_bind (alloc.vec.Vec.push_spec p b (by omega)) fun p' hp' => (spec_ok _).2 ⟨p', b, rfl, hp', hb.congr ?_⟩
    exact congrArg basis (Fin.ext hk)
  · simp only [mac.Rows.elements_loop.body, e, bind_tc_ok]; rfl

theorem combine : Combine := fun _ _ _ _ _ _ _ h hc => ⟨fun _ _ hf => combine_spec h hc hf, elements_spec h hc⟩

/-! ## Shares and checks -/
variable {o : mac.Opening}
theorem shares_row {v f} {t : Fin n → Fin w → Fp} (hv : Below P v.val (flat t)) (hf : Elts f.val (flat a)) (r : Fin n)
    {i j : Usize} (hi : i.val = r.val * w) (hj : j.val = r.val * w + w) {s y} (hs : Elt s y) :
    mac.Opening.shares_loop0_loop0 ⟨i, j⟩ v f s ⦃ s' => Elt s' (y + ∑ k, a r k * el (t r k)) ⦄ := by
  unfold mac.Opening.shares_loop0_loop0
  refine sum_loop Elt _ _ hi hj hs (fun i k it it' s y hi e hs => ?_) fun it it' s e => ?_
  · simp only [mac.Opening.shares_loop0_loop0.body, e, bind_tc_ok, secret_deref]
    have lt : i.val < n * w := hi ▸ flat_lt r.isLt k.isLt
    refine spec_bind (hf.upto.vec_index lt) fun b hb => ?_
    refine spec_bind (hv.upto.vec_index lt) fun c hc => ?_
    rw [flat_eq _ lt r k hi] at hb hc
    refine spec_bind (f3_scale hb hc) fun d hd => ?_
    exact spec_bind (f3_add hs hd) fun s' h => (spec_ok _).2 ⟨s', rfl, h⟩
  · simp only [mac.Opening.shares_loop0_loop0.body, e, bind_tc_ok]; rfl

omit X in
theorem opening_eq (r : Fin n) :
    (y₀ r + ∑ k, a r k * el (S.tie r k)) * el (if first then 1 else 0) + ∑ k, a r k * el (S.mask r k) =
      (S.held first r).opening ⟨a r, 0⟩ + if first then y₀ r else 0 := by
  cases first <;> simp only [Held.opening, RowsOf.held, el, Bool.false_eq_true, if_true, if_false, map_add, map_zero, map_one,
    mul_add, sum_add_distrib, add_zero] <;> ring
omit X in
theorem check_eq (r : Fin n) (y : F) :
    0 + ∑ k, a r k * S.mac r k - (y - (y₀ r + ∑ k, a r k * el (S.tie r k))) * S.key r =
      (S.held first r).check ⟨a r, y - y₀ r⟩ := by
  simp only [Held.check, Claim.check, RowsOf.held, mul_add, sum_add_distrib, ← mul_assoc, ← sum_mul]
  ring

theorem term_row {v f} {t : Fin n → Fin w → F} (hv : Elts v.val (flat t)) (hf : Elts f.val (flat a)) (r : Fin n)
    {i j : Usize} (hi : i.val = r.val * w) (hj : j.val = r.val * w + w) {s y} (hs : Elt s y) :
    mac.Opening.term_loop ⟨i, j⟩ v f s ⦃ s' => Elt s' (y + ∑ k, a r k * t r k) ⦄ := by
  unfold mac.Opening.term_loop
  refine sum_loop Elt _ _ hi hj hs (fun i k it it' s y hi e hs => ?_) fun it it' s e => ?_
  · simp only [mac.Opening.term_loop.body, e, bind_tc_ok, secret_deref]
    have lt : i.val < n * w := hi ▸ flat_lt r.isLt k.isLt
    refine spec_bind (hf.upto.vec_index lt) fun b hb => ?_
    refine spec_bind (hv.upto.vec_index lt) fun c hc => ?_
    rw [flat_eq _ lt r k hi] at hb hc
    refine spec_bind (f3_mul hb hc) fun d hd => ?_
    exact spec_bind (f3_add hs hd) fun s' h => (spec_ok _).2 ⟨s', rfl, h⟩
  · simp only [mac.Opening.term_loop.body, e, bind_tc_ok]; rfl

theorem term_spec (h : Opens o first S a y₀) {r : Usize} (hr : r.val < n) {b y} (hb : Elt b y) :
    mac.Opening.term o r b ⦃ t => Elt t ((S.held first ⟨r, hr⟩).check ⟨a ⟨r, hr⟩, y - y₀ ⟨r, hr⟩⟩) ⦄ := by
  unfold mac.Opening.term
  refine row_ends hr h.rows.width h.rows.rows_le h.rows.size_le fun i j hi hj => ?_
  refine spec_bind (term_row h.rows.macs h.factors ⟨r, hr⟩ hi hj f3_zero) fun s hs => ?_
  refine spec_bind (h.known.upto.vec_index hr) fun p hp => ?_
  refine spec_bind (f3_sub hb hp) fun d hd => ?_
  rw [secret_deref, bind_tc_ok]
  refine spec_bind (h.rows.keys.upto.vec_index hr) fun k hk => ?_
  refine spec_bind (f3_mul hd hk) fun m hm => ?_
  exact spec_mono (f3_sub hs hm) fun _ ht => ht.congr (check_eq _ _)

theorem terms_spec (h : Opens o first S a y₀) {l : Slice _} {x : Fin (3 * n) → Fp} (hl : Below P l.val x) :
    mac.Opening.terms o l ⦃ δ => Elt δ (∑ r, (S.held first r).check ⟨a r, group x r - y₀ r⟩) ⦄ := by
  unfold mac.Opening.terms
  refine spec_bind (opening_rows h) fun rows hr => ?_
  unfold mac.Opening.terms_loop
  refine spec_mono (sum_loop Elt (fun r => (S.held first r).check ⟨a r, group x r - y₀ r⟩) _ (o := 0) rfl (by omega) f3_zero
    (fun i k it it' s y hi e hs => ?_) fun it it' s e => ?_) fun _ h => h.congr (zero_add _)
  · simp only [mac.Opening.terms_loop.body, e, bind_tc_ok]
    obtain ⟨k, hk⟩ := k
    obtain rfl : k = i.val := by simpa using hi.symm
    refine spec_bind (element_spec hl (by omega)) fun b hb => ?_
    refine spec_bind (term_spec h hk hb) fun t ht => ?_
    exact spec_bind (f3_add hs ht) fun s' h => (spec_ok _).2 ⟨s', rfl, h⟩
  · simp only [mac.Opening.terms_loop.body, e, bind_tc_ok]; rfl

theorem zero_terms_spec (h : Opens o first S a y₀) :
    mac.Opening.zero_terms o ⦃ δ => Elt δ (∑ r, (S.held first r).check ⟨a r, -y₀ r⟩) ⦄ := by
  unfold mac.Opening.zero_terms
  refine spec_bind (opening_rows h) fun rows hr => ?_
  unfold mac.Opening.zero_terms_loop
  refine spec_mono (sum_loop Elt (fun r => (S.held first r).check ⟨a r, -y₀ r⟩) _ (o := 0) rfl (by omega) f3_zero
    (fun i k it it' s y hi e hs => ?_) fun it it' s e => ?_) fun _ h => h.congr (zero_add _)
  · simp only [mac.Opening.zero_terms_loop.body, e, bind_tc_ok]
    obtain ⟨k, hk⟩ := k
    obtain rfl : k = i.val := by simpa using hi.symm
    refine spec_bind (term_spec h hk f3_zero) fun t ht => ?_
    rw [zero_sub] at ht
    exact spec_bind (f3_add hs ht) fun s' h => (spec_ok _).2 ⟨s', rfl, h⟩
  · simp only [mac.Opening.zero_terms_loop.body, e, bind_tc_ok]; rfl

theorem check_spec (h : Opens o first S a y₀) {l : Slice _} {x : Fin (3 * n) → Fp} (hl : Below P l.val x) :
    mac.Opening.check o l ⦃ δ => Elt δ (∑ r, (S.held first r).check ⟨a r, group x r - y₀ r⟩) ⦄ := terms_spec h hl
theorem check_zero_spec (h : Opens o first S a y₀) :
    mac.Opening.check_zero o ⦃ δ => Elt δ (∑ r, (S.held first r).check ⟨a r, -y₀ r⟩) ⦄ := zero_terms_spec h

theorem shares_spec (h : Opens o first S a y₀) (hn : 3 * n ≤ Usize.max) :
    mac.Opening.shares o ⦃ s => Below P s.val (n := 3 * n)
      (ungroup fun r => (S.held first r).opening ⟨a r, 0⟩ + if first then y₀ r else 0) ⦄ := by
  unfold mac.Opening.shares
  refine spec_bind (opening_rows h) fun rows hr => ?_
  refine spec_bind (Usize.mul_spec (by rw [keys_val, hr]; exact hn)) fun _ _ => ?_
  simp only [secret_new, bind_tc_ok]
  refine spec_bind (opening_rows h) fun rows hr => ?_
  unfold mac.Opening.shares_loop0
  refine spec_mono (fill_upto Word (fun p : alloc.vec.Vec U64 => p.val) 3 _ _ hr rfl (fun r it it' p lt e hp => ?_)
    fun it it' s e => ?_) fun _ h => h.below
  · simp only [mac.Opening.shares_loop0.body, e, bind_tc_ok]
    refine spec_bind (h.known.upto.vec_index lt) fun b hb => ?_
    refine spec_bind (f3_scale hb h.rows.one_word) fun y hy => ?_
    refine row_ends lt h.rows.width h.rows.rows_le h.rows.size_le fun i j hi hj => ?_
    refine spec_bind (shares_row h.rows.masks h.factors ⟨r, lt⟩ hi hj hy) fun y1 h1 => ?_
    replace h1 := h1.congr (opening_eq _)
    simp only [Std.lift, bind_tc_ok]
    have len : y1.to_slice.val.length = 3 := by simp
    refine spec_bind (secret_extend _ (fun _ => rfl) p y1.to_slice (by rw [len, hp.1]; omega)) fun p' hp' => ?_
    refine (spec_ok _).2 ⟨p', rfl, ?_⟩
    rw [hp']
    refine hp.append len fun c hc hk => ?_
    rw [ungroup_at _ lt ⟨c, hc⟩ hk]
    simpa only [Array.val_to_slice] using h1.at ⟨c, hc⟩
  · simp only [mac.Opening.shares_loop0.body, e, bind_tc_ok]; rfl

theorem check_each_spec (h : Opens o first S a y₀) :
    mac.Opening.check_each o ⦃ t => Elts t.val fun r => (S.held first r).check ⟨a r, -y₀ r⟩ ⦄ := by
  unfold mac.Opening.check_each
  refine spec_bind (opening_rows h) fun rows hr => ?_
  simp only [secret_new, bind_tc_ok]
  refine spec_bind (opening_rows h) fun rows hr => ?_
  unfold mac.Opening.check_each_loop
  refine spec_mono (push_loop Elt (fun p : alloc.vec.Vec _ => p.val) _ _ hr rfl (fun r it it' p lt e hp => ?_)
    fun it it' s e => ?_) fun _ h => h.elts
  · simp only [mac.Opening.check_each_loop.body, e, bind_tc_ok]
    refine spec_bind (term_spec h lt f3_zero) fun t ht => ?_
    rw [zero_sub] at ht
    have := h.rows.rows_le
    exact spec_bind (secret_push _ p t (by omega)) fun p' hp' => (spec_ok _).2 ⟨p', t, rfl, hp', ht⟩
  · simp only [mac.Opening.check_each_loop.body, e, bind_tc_ok]; rfl

theorem opens : Open := fun _ _ _ _ _ _ _ h hn =>
  ⟨shares_spec h hn, fun _ _ hl => check_spec h hl, check_zero_spec h, check_each_spec h⟩
end Refine.MoulinUnaided
