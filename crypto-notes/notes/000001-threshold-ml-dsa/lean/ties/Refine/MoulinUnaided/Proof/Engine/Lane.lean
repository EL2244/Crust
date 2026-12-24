import Refine.MoulinUnaided.Proof.Engine.Draws
import Refine.MoulinUnaided.Proof.Engine.Codes
/-! # src/crs.rs: four lanes of draws by rejection -/
noncomputable section
namespace Refine.MoulinUnaided.Engine
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust moulin_unaided moulin_mpc Finset Common
open _root_.Moulin.Engine Refine.MoulinUnaided.Ring
open Refine.MoulinUnaided.Wire (Calls Stream purpose ascii word)
open moulin_mpc.ring.prime (Modulus)
open moulin_core (Xof)

theorem lead_add (f : Xof) (a b : ℕ) : f.lead (a + b) = f.lead a + 256 ^ a * (f.past a).lead b := by
  simp only [Xof.lead, Xof.past, sum_range_add, mul_sum]
  exact congrArg _ (sum_congr rfl fun i _ => by ring)
theorem lead_lt (f : Xof) (n : ℕ) : f.lead n < 256 ^ n := by
  induction n with
  | zero => simp [Xof.lead]
  | succ n ih =>
    have := (f n).isLt
    rw [Xof.lead, sum_range_succ, pow_succ]
    change f.lead n + _ < _
    nlinarith
theorem xof_past (f : Xof) (a b : ℕ) : (f.past a).past b = f.past (a + b) := funext fun i => by simp [Xof.past, Nat.add_assoc]
theorem digits_eq (g : ℕ → ℕ) (n : ℕ) : Nat.ofDigits 256 (List.ofFn fun i : Fin n => g i) = ∑ i ∈ range n, g i * 256 ^ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ_last, Nat.ofDigits_append, sum_range_succ]
    simp only [Fin.val_castSucc, Fin.val_last, ih, List.length_ofFn, Nat.ofDigits_singleton, Nat.mul_comm]
theorem word_eq (b : ℕ) (f : Stream) (u : ℕ) : word b f u = (Xof.past f ((b + 7) / 8 * u)).lead ((b + 7) / 8) % 2 ^ b := by
  simp only [word, Xof.lead, Xof.past]
  rw [digits_eq fun i => (f ((b + 7) / 8 * u + i)).val]
/-- A lane of n places has read r bytes of the stream f and tried u words. It holds the bytes that are left. -/
structure Lane (m : ℕ) (f : Stream) (n r u : ℕ) (l : List U64) (held bits filled : ℕ) : Prop where
  len : l.length = n
  used : (Nat.size m + 7) / 8 * u ≤ r
  left : bits = 8 * (r - (Nat.size m + 7) / 8 * u)
  rest : held = (Xof.past f ((Nat.size m + 7) / 8 * u)).lead (r - (Nat.size m + 7) / 8 * u)
  count : filled = Nat.count (word (Nat.size m) f · < m) u
  le : filled ≤ n
  vals : ∀ j < filled, ((l[j]!).val : ℤ) = word (Nat.size m) f (Nat.nth (word (Nat.size m) f · < m) j)
theorem size_range {m : ℕ} (h : 2 ^ 33 < m ∧ m < 2 ^ 50) : 34 ≤ Nat.size m ∧ Nat.size m ≤ 50 :=
  ⟨Nat.lt_size.2 h.1.le, Nat.size_le.2 h.2⟩
theorem Lane.step {m f n r u l held bits filled} (h : Lane m f n r u l held bits filled) (hb : 8 * ((Nat.size m + 7) / 8) ≤ bits)
    (hn : filled < n) {x : U64} (hx : x.val = held % 2 ^ Nat.size m) : Lane m f n r (u + 1) (l.set filled x)
      (held / 2 ^ (8 * ((Nat.size m + 7) / 8))) (bits - 8 * ((Nat.size m + 7) / 8)) (filled + if x.val < m then 1 else 0) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  generalize hw : (Nat.size m + 7) / 8 = w at *
  obtain ⟨k, hk⟩ : ∃ k, r - w * u = w + k := ⟨r - w * u - w, by omega⟩
  have pw : 2 ^ (8 * w) = 256 ^ w := by rw [pow_mul]; norm_num
  have lt := lead_lt (Xof.past f (w * u)) w
  rw [hk, lead_add, xof_past] at h4
  have ex : x.val = word (Nat.size m) f u := by
    obtain ⟨c, hc⟩ : 2 ^ Nat.size m ∣ 256 ^ w := by rw [← pw]; exact pow_dvd_pow 2 (by omega)
    rw [hx, word_eq, hw, h4, hc, Nat.mul_assoc, Nat.add_mul_mod_self_left]
  refine ⟨by simpa using h1, by rw [hw, Nat.mul_succ]; omega, by rw [hw, Nat.mul_succ]; omega, ?_, ?_, by split <;> omega, fun j hj => ?_⟩
  · rw [hw, pw, h4, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt lt, Nat.zero_add, Nat.mul_succ]
    congr 1; omega
  · rw [Nat.count_succ, ← h5, ex]
  · by_cases c : j = filled
    · subst c
      have lt : word (Nat.size m) f u < m := by rw [← ex]; by_contra c; simp [c] at hj
      have e : Nat.nth (word (Nat.size m) f · < m) j = u := h5 ▸ Nat.nth_count (p := (word (Nat.size m) f · < m)) lt
      rw [e, ← ex]
      simp [show j < l.length by omega]
    · rw [← h7 j (by split at hj <;> omega)]
      simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)]
theorem drain_spec {p m f n r u} (hp : PrimeIs p m) (lane : Slice U64) (held : U128) (bits : U32) (filled : Usize)
    (h : Lane m f n r u lane.val held bits filled) : crs.drain p lane held bits filled ⦃ o =>
      ∃ u', Lane m f n r u' o.2.val o.1.1 o.1.2.1 o.1.2.2 ∧ (o.1.2.1.val < 8 * ((Nat.size m + 7) / 8) ∨ o.1.2.2.val = n) ⦄ := by
  have sz := size_range hp.range; have pb := hp.bits
  unfold crs.drain
  refine spec_bind (U32.add_spec (by scalar_tac)) fun i hi => spec_bind (U32.div_spec _ (by simp)) fun j hj =>
    spec_bind (U32.mul_spec (by scalar_tac)) fun w hw => ?_
  have hw' : w.val = 8 * ((Nat.size m + 7) / 8) := by scalar_tac
  refine spec_bind (m := crs.drain_loop _ _ _ _ _ _ _) (Pₘ := fun o => ∃ u', Lane m f n r u' o.1.val o.2.1 o.2.2.1 o.2.2.2 ∧
    (o.2.2.1.val < 8 * ((Nat.size m + 7) / 8) ∨ o.2.2.2.val = n)) ?_ (by rintro ⟨a, b, c, d⟩ h; exact (spec_ok _).2 h)
  unfold crs.drain_loop
  refine loop.spec_decr_nat (fun x => x.2.2.1.val) (fun x => ∃ u, Lane m f n r u x.1.val x.2.1 x.2.2.1 x.2.2.2) _ _ _ ?_ ⟨u, h⟩
  rintro ⟨lane, held, bits, filled⟩ ⟨u, h⟩
  dsimp only at h ⊢
  unfold crs.drain_loop.body
  have l1 := h.len; have l2 := h.le
  split
  · rename_i c1
    dsimp only
    split
    · rename_i c2
      have c1 : 8 * ((Nat.size m + 7) / 8) ≤ bits.val := by scalar_tac
      have c2 : filled.val < n := by scalar_tac
      step*
      · have := Bool.toNat_le (decide (x < p.value)); have := lane.property; omega
      · have mask : i5.val = 2 ^ Nat.size m - 1 := by
          rw [i5_post, i4_post, pb, Nat.shiftRight_eq_div_pow]
          generalize Nat.size m = b at sz
          obtain ⟨s1, s2⟩ := sz
          interval_cases b <;> simp [U64.rMax]
        have hx : x.val = held.val % 2 ^ Nat.size m := by
          rw [x_post, UScalar.val_and, mask, Nat.and_two_pow_sub_one_eq_mod, i3_post, UScalar.cast_val_eq]
          exact Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by simp; omega))
        refine ⟨⟨u + 1, ?_⟩, by omega⟩
        have e : i6.val = if x.val < m then 1 else 0 := by
          rw [i6_post, ← hp.value]; by_cases c : x.val < p.value.val <;> simp [c]
        rw [s_post, held1_post, bits1_post, filled1_post, e, hw', Nat.shiftRight_eq_div_pow]
        simpa using h.step c1 c2 hx
    · exact (spec_ok _).2 ⟨u, h, .inr (by scalar_tac)⟩
  · exact (spec_ok _).2 ⟨u, h, .inl (by scalar_tac)⟩

/-- A loop whose invariant counts its turns, which a bound B limits. -/
theorem counted_loop {σ β : Type} (body : σ → Result (ControlFlow σ β)) (I : ℕ → σ → Prop) (post : β → Prop) (B : ℕ)
    (hs : ∀ t s, I t s → body s ⦃ r => (∃ s', r = cont s' ∧ t < B ∧ I (t + 1) s') ∨ ∃ y, r = done y ∧ post y ⦄)
    (t : ℕ) (s : σ) (h : I t s) : loop body s ⦃ post ⦄ := by
  refine loop.spec_decr_nat (fun s => sInf {k | ∃ t, I t s ∧ k = B - t}) (fun s => ∃ t, I t s) _ _ _ ?_ ⟨t, h⟩
  rintro s ⟨t, h⟩
  obtain ⟨t, h, e⟩ := Nat.sInf_mem (s := {k | ∃ t, I t s ∧ k = B - t}) ⟨_, t, h, rfl⟩
  refine spec_mono (hs t s h) ?_
  rintro _ (⟨s', rfl, lt, h'⟩ | ⟨y, rfl, h'⟩)
  · refine ⟨⟨_, h'⟩, ?_⟩
    have := Nat.sInf_le (s := {k | ∃ t, I t s' ∧ k = B - t}) ⟨_, h', rfl⟩
    omega
  · exact h'
theorem Lane.feed {m f n r u l held bits filled} (h : Lane m f n r u l held bits filled) :
    Lane m f n (r + 8) u l (held + 2 ^ bits * (Xof.past f r).lead 8) (bits + 64) filled := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨h1, by omega, by omega, ?_, h5, h6, h7⟩
  rw [show r + 8 - (Nat.size m + 7) / 8 * u = r - (Nat.size m + 7) / 8 * u + 8 by omega, lead_add, xof_past, ← h4, h3, pow_mul,
    Nat.add_sub_cancel' h2]
  norm_num
theorem Lane.held_lt {m f n r u l held bits filled} (h : Lane m f n r u l held bits filled) : held < 2 ^ bits := by
  rw [h.rest, h.left, pow_mul]; exact lead_lt _ _
/-- The values of a lane of n places for prime number g. -/
def lane (g n : ℕ) (f : Stream) : ℕ → ℤ := pooled (Nat.size (prime g)) (prime g) (8 * (2 * n + 1024) / ((Nat.size (prime g) + 7) / 8)) f
/-- A lane that is full, or that has read all its bytes, holds the first of these values, and the others are 0. -/
theorem Lane.done {g f n r u l held bits filled} (h : Lane (prime g) f n r u l held bits filled) (le : r ≤ 8 * (2 * n + 1024))
    (fin : filled = n ∨ r = 8 * (2 * n + 1024) ∧ bits < 8 * ((Nat.size (prime g) + 7) / 8)) {j} (hj : j < n) :
    lane g n f j = if j < filled then ((l[j]!).val : ℤ) else 0 := by
  have sz := size_range (@prime_range g)
  have h2 := h.used; have h3 := h.left
  rw [lane, pooled]
  generalize hw : (Nat.size (prime g) + 7) / 8 = w at *
  have pos : 0 < w := by omega
  have up : u ≤ 8 * (2 * n + 1024) / w := (Nat.le_div_iff_mul_le pos).2 (by rw [Nat.mul_comm]; omega)
  by_cases c : j < filled
  · rw [if_pos c, if_pos (c.trans_le (h.count ▸ Nat.count_monotone _ up)), h.vals j c]
  · obtain ⟨rfl, few⟩ := fin.resolve_left (by omega)
    have e : 8 * (2 * n + 1024) / w = u := Nat.div_eq_of_lt_le (by rw [Nat.mul_comm]; omega) (by rw [Nat.add_mul u, Nat.mul_comm u]; omega)
    rw [if_neg c, e, ← h.count, if_neg c]
theorem Lane.congr {m f n r u l l' held bits filled} (h : Lane m f n r u l held bits filled) (hl : l'.length = n)
    (e : ∀ j < n, l'[j]! = l[j]!) : Lane m f n r u l' held bits filled :=
  ⟨hl, h.used, h.left, h.rest, h.count, h.le, fun j hj => e j (hj.trans_le h.le) ▸ h.vals j hj⟩
/-- Lane k after t words: it is full, or it has read them all and holds less than a word. -/
def Filling (ps : List Usize) (f : ℕ → Stream) (n t : ℕ) (v : List U64) (filled : List Usize) (held : List U128) (bits : List U32)
    (k : ℕ) : Prop := (ps[k]!).val < 4 → ∃ r u, Lane (prime ps[k]!) (f k) n r u (v.slice (n * k) (n * k + n)) held[k]! bits[k]! filled[k]! ∧
  r ≤ 8 * t ∧ ((filled[k]!).val = n ∨ r = 8 * t ∧ (bits[k]!).val < 8 * ((Nat.size (prime ps[k]!) + 7) / 8))
theorem slice_length {α : Type} {v : List α} {a b : ℕ} (h : b ≤ v.length) : (v.slice a b).length = b - a := by
  simp [List.slice]; omega
theorem fill_turn {f : ℕ → Stream} (ps : Std.Array Usize 4#usize) (d : Usize) (t : ℕ) (words : Std.Array U64 4#usize)
    (hw : ∀ k < 4, (words.val[k]!).val = (Xof.past (f k) (8 * t)).lead 8) (v : Slice U64) (filled held bits) (hv : v.val.length = 4 * d.val)
    (h : ∀ k < 4, Filling ps.val f d t v.val filled.val held.val bits.val k) :
    crs.fill_loop0_loop0 ⟨0#usize, 4#usize⟩ ps v d filled held bits false words ⦃ o => o.1.val.length = 4 * d.val ∧
      (∀ k < 4, Filling ps.val f d (t + 1) o.1.val o.2.1.val o.2.2.1.val o.2.2.2.1.val k) ∧
      if o.2.2.2.2 then True else ∀ k < 4, (ps.val[k]!).val < 4 → (o.2.1.val[k]!).val = d.val ⦄ := by
  unfold crs.fill_loop0_loop0
  refine index_loop _ (fun i (o : Slice U64 × Std.Array Usize 4#usize × Std.Array U128 4#usize × Std.Array U32 4#usize × Bool) =>
    o.1.val.length = 4 * d.val ∧ (∀ k < 4, Filling ps.val f d (if k < i then t + 1 else t) o.1.val o.2.1.val o.2.2.1.val o.2.2.2.1.val k) ∧
      if o.2.2.2.2 then True else ∀ k < i, (ps.val[k]!).val < 4 → (o.2.1.val[k]!).val = d.val) _ _ _ _ (by simp)
    ⟨hv, by simpa using h, by simp⟩ ?_ ?_
  · rintro i it it' ⟨v, filled, held, bits, missing⟩ hi e ⟨hv, h, hm⟩
    have hi : i.val < 4 := hi
    dsimp only at hv h hm ⊢
    unfold crs.fill_loop0_loop0.body
    simp only [e, bind_tc_ok]
    have skip (c : (ps.val[i.val]!).val < 4 → (filled.val[i.val]!).val = d.val) : v.val.length = 4 * d.val ∧
        (∀ k < 4, Filling ps.val f d (if k < i.val + 1 then t + 1 else t) v.val filled.val held.val bits.val k) ∧
        if missing then True else ∀ k < i.val + 1, (ps.val[k]!).val < 4 → (filled.val[k]!).val = d.val := by
      refine ⟨hv, fun k hk => ?_, ?_⟩
      · by_cases ki : k = i.val
        · subst ki
          intro a; obtain ⟨r, u, l, le, -⟩ := h _ hk a; exact ⟨r, u, l, by simp at le ⊢; omega, .inl (c a)⟩
        · simpa [show k < i.val + 1 ↔ k < i.val by omega] using h k hk
      · cases missing
        · intro k hk; by_cases ki : k = i.val
          · exact ki ▸ c
          · exact hm k (by omega)
        · exact hm
    refine spec_bind (At.arr ps hi) fun g hg => ?_
    split
    · rename_i c1
      refine spec_bind (At.arr filled hi) fun a ha => ?_
      have c1 : (ps.val[i.val]!).val < 4 := by rw [← hg]; scalar_tac
      obtain ⟨r, u, l, -, hr⟩ := h _ hi c1
      split
      · rename_i c2
        have c2 : (filled.val[i.val]!).val < d.val := by rw [← ha]; scalar_tac
        have top := v.property
        have : d.val * (i.val + 1) ≤ d.val * 4 := Nat.mul_le_mul_left _ hi
        have : d.val * (i.val + 1) = d.val * i.val + d.val := rfl
        obtain ⟨rfl, hb⟩ : r = 8 * t ∧ (bits.val[i.val]!).val < 8 * ((Nat.size (prime ps.val[i.val]!) + 7) / 8) := by
          simpa using hr.resolve_left (by omega)
        have sz := size_range (@prime_range ps.val[i.val]!)
        step*
        · rw [← get_of i8_post]; omega
        have e5 := get_of i5_post; have e6 := get_of i6_post; have e8 := get_of i8_post
        have lt := l.held_lt; have fed := l.feed
        rw [← hw _ hi, e5, e6, e8] at fed; rw [e5, e8] at lt; rw [e8] at hb
        have hall : all.val = i5.val + 2 ^ i8.val * i6.val := by
          have : i6.val * 2 ^ i8.val < 2 ^ 64 * 2 ^ 64 :=
            Nat.mul_lt_mul'' (by scalar_tac) (Nat.pow_lt_pow_right (by norm_num) (by omega))
          have e7 : i7.val = i6.val := by rw [i7_post, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by scalar_tac)
          rw [all_post, UScalar.val_or, i9_post, e7, Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; scalar_tac), Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt lt, Nat.shiftLeft_eq]
          ring
        refine spec_bind primes_spec fun pa hpa => spec_bind (At.arr ps hi) fun g hg => spec_bind (At.arr pa (hg ▸ c1)) fun p hp =>
          spec_bind (At.arr bits hi) fun b hb' => spec_bind (U32.add_spec (by rw [hb', e8]; scalar_tac)) fun b2 hb2 =>
          spec_bind (At.arr filled hi) fun a ha => spec_bind (drain_spec (m := prime ps.val[i.val]!) (f := f i) (n := d) (r := 8 * t + 8)
            (u := u) (by rw [hp, hg]; exact hpa _ c1) lane all b2 a ?_) ?_
        · rw [lane_post, hall, ha, hb2, hb', e8, i2_post, i4_post, i3_post, this]; exact fed
        rintro ⟨⟨h1, b1, f1⟩, lane1⟩ ⟨u1, l1, end1⟩
        dsimp only at l1 end1
        step*
        have fit : d.val * i.val + d.val ≤ v.val.length := by omega
        have pat : Patch v.val (index_mut_back lane1).val (d.val * i.val) d (fun j x => x = lane1.val[j - d.val * i.val]!) := by
          rw [lane_post2, i2_post, show (v.setSlice! (d.val * i.val) lane1.val).val = v.val.setSlice! (d.val * i.val) lane1.val by
            simp [Slice.setSlice!]]
          exact .slice l1.len fit fun j _ => by rw [Nat.add_sub_cancel_left]
        have own {α : Type} [Inhabited α] (x : Std.Array α 4#usize) (y : α) : (x.set i y).val[i.val]! = y := by
          simp [List.getElem?_set_self (show i.val < x.val.length by scalar_tac)]
        have other {α : Type} [Inhabited α] (x : Std.Array α 4#usize) (y : α) (k) (c : k ≠ i.val) : (x.set i y).val[k]! = x.val[k]! := by
          simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)]
        have e17 : i17 = f1 := by rw [← get_of i17_post, filled1_post, own]
        subst a1_post a2_post filled1_post e17
        refine ⟨_, rfl, pat.1.trans hv, fun k hk c => ?_, ?_⟩ <;> dsimp only
        · have : d.val * (k + 1) ≤ d.val * 4 := Nat.mul_le_mul_left _ hk
          have : d.val * (k + 1) = d.val * k + d.val := rfl
          have len : ((index_mut_back lane1).val.slice (d.val * k) (d.val * k + d.val)).length = d.val := by
            rw [slice_length (by rw [pat.1]; omega)]; omega
          by_cases ki : k = i.val
          · subst ki
            rw [own, own, own, if_pos (by omega)]
            refine ⟨_, _, l1.congr len fun j hj => ?_, le_rfl, end1.symm.imp id fun x => ⟨rfl, x⟩⟩
            rw [sliced_at (by omega), pat.2.1 _ (by omega) (by omega), Nat.add_sub_cancel_left]
          · rw [other _ _ _ ki, other _ _ _ ki, other _ _ _ ki]
            obtain ⟨r, u, l, hr⟩ := h k hk c
            refine ⟨r, u, l.congr len fun j hj => ?_, by simpa [show k < i.val + 1 ↔ k < i.val by omega] using hr⟩
            rw [sliced_at (by omega), sliced_at (by omega)]
            refine pat.2.2 _ ?_
            rcases Nat.lt_or_gt_of_ne ki with c | c
            · have := Nat.mul_le_mul_left d.val (show k + 1 ≤ i.val from c); omega
            · have := Nat.mul_le_mul_left d.val (show i.val + 1 ≤ k from c); omega
        · by_cases c : i17.val < d.val
          · rw [if_pos (by simp [c])]; trivial
          · have := l1.le
            cases missing
            · rw [if_neg (by simp; scalar_tac)]
              intro k hk; by_cases ki : k = i.val
              · intro; rw [ki, own]; omega
              · rw [other _ _ _ ki]; exact hm k (by omega)
            · simpa using hm
      · rename_i c2
        exact (spec_ok _).2 ⟨_, rfl, skip fun _ => by have := l.le; rw [← ha] at this ⊢; scalar_tac⟩
    · rename_i c1
      exact (spec_ok _).2 ⟨_, rfl, skip fun c => by rw [← hg] at c; scalar_tac⟩
  · rintro it it' ⟨v, filled, held, bits, missing⟩ e ⟨hv, h, hm⟩
    unfold crs.fill_loop0_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hv, fun k hk => by simpa [hk] using h k hk, hm⟩
/-- The places from filled k on in each lane are set to 0. -/
theorem clear_spec (ps filled : Std.Array Usize 4#usize) (d : Usize) (v : Slice U64) (hv : v.val.length = 4 * d.val) :
    crs.fill_loop1 ⟨0#usize, 4#usize⟩ ps v d filled ⦃ o => o.val.length = 4 * d.val ∧ ∀ k < 4, (ps.val[k]!).val < 4 → ∀ j < d.val,
      ((o.val[d.val * k + j]!).val : ℤ) = if j < (filled.val[k]!).val then ((v.val[d.val * k + j]!).val : ℤ) else 0 ⦄ := by
  have top := v.property
  have apart {k l j i : ℕ} (hj : j < d.val) (hi : i < d.val) (e : d.val * l + i = d.val * k + j) : l = k ∧ i = j := by
    have a := at_row (n := d.val) (c := l) hi; have b := at_row (n := d.val) (c := k) hj
    rw [e] at a; omega
  unfold crs.fill_loop1
  refine index_loop _ (fun l (o : Slice U64) => o.val.length = 4 * d.val ∧ ∀ k < 4, (ps.val[k]!).val < 4 → ∀ j < d.val,
    ((o.val[d.val * k + j]!).val : ℤ) = if k < l ∧ (filled.val[k]!).val ≤ j then 0 else ((v.val[d.val * k + j]!).val : ℤ)) _ _ _ _ (by simp)
    ⟨hv, by simp⟩ ?_ ?_
  · rintro l it it' o hl e ⟨len, h⟩
    have hl : l.val < 4 := hl
    simp only [crs.fill_loop1.body, e, bind_tc_ok]
    refine spec_bind (At.arr ps hl) fun g hg => ?_
    split
    swap
    · refine (spec_ok _).2 ⟨_, rfl, len, fun k hk c j hj => (h k hk c j hj).trans (if_congr ?_ rfl rfl)⟩
      have : k ≠ l.val := fun e => by subst e; scalar_tac
      omega
    refine spec_bind (At.arr filled hl) fun a ha => ?_
    refine spec_bind (Pₘ := fun o' : Slice U64 => o'.val.length = 4 * d.val ∧ ∀ k < 4, ∀ j < d.val,
      o'.val[d.val * k + j]! = if k = l.val ∧ a.val ≤ j then 0#u64 else o.val[d.val * k + j]!) ?_ fun o' ⟨len', h'⟩ =>
      (spec_ok _).2 ⟨_, rfl, len', fun k hk c j hj => ?_⟩
    · unfold crs.fill_loop1_loop0
      refine span_loop stepsSize _ (fun i (o' : Slice U64) => o'.val.length = 4 * d.val ∧ ∀ k < 4, ∀ j < d.val,
        o'.val[d.val * k + j]! = if k = l.val ∧ a.val ≤ j ∧ j < i then 0#u64 else o.val[d.val * k + j]!) _ _ _ _
        ⟨len, fun k _ j _ => (if_neg (by omega)).symm⟩ ?_ ?_
      · rintro i it it' o' lo hi e ⟨len', h'⟩
        have : d.val * (l.val + 1) ≤ d.val * 4 := Nat.mul_le_mul_left _ hl
        have : d.val * (l.val + 1) = d.val * l.val + d.val := rfl
        simp only [crs.fill_loop1_loop0.body, e, bind_tc_ok]
        step as ⟨i1, h1⟩
        step as ⟨i2, h2⟩
        refine spec_bind (At.slice_set o' (by omega) _) fun s hs => (spec_ok _).2 (.inl ⟨_, rfl, by simp [hs, len'], fun k hk j hj => ?_⟩)
        rw [hs, At.get_set, h2, h1]
        split
        · rename_i c
          obtain ⟨rfl, rfl⟩ := apart hj hi c.1
          rw [if_pos ⟨rfl, lo, by omega⟩]
        · rename_i c
          have : ¬ (k = l.val ∧ j = i.val) := fun ⟨a, b⟩ => c ⟨by rw [a, b], by omega⟩
          rw [h' k hk j hj]; exact if_congr (by omega) rfl rfl
      · rintro it it' o' e ⟨len', h'⟩
        simp only [crs.fill_loop1_loop0.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, len', fun k hk j hj => (h' k hk j hj).trans (if_congr (by omega) rfl rfl)⟩
    · rw [h' k hk j hj]
      by_cases c' : k = l.val ∧ a.val ≤ j
      · rw [if_pos c', if_pos ⟨by omega, by rw [c'.1, ← ha]; exact c'.2⟩]; rfl
      · rw [if_neg c', h k hk c j hj]
        refine if_congr ⟨fun x => ⟨by omega, x.2⟩, fun x => ⟨?_, x.2⟩⟩ rfl rfl
        by_contra n
        exact c' ⟨by omega, by rw [ha, ← show k = l.val by omega]; exact x.2⟩
  · rintro it it' o e ⟨len, h⟩
    simp only [crs.fill_loop1.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, len, fun k hk c j hj => (h k hk c j hj).trans ?_⟩
    by_cases x : j < (filled.val[k]!).val
    · rw [if_neg (by omega), if_pos x]
    · rw [if_pos ⟨hk, by omega⟩, if_neg x]
variable [X : Ext] in
theorem fill_spec (s : moulin_core.hash.Four) (ps : Std.Array Usize 4#usize) (v : Slice U64) {n : ℕ} (few : n ≤ 16384)
    (hv : v.val.length = 4 * n) : crs.fill s ps v ⦃ o => o.val.length = 4 * n ∧ ∀ k < 4, (ps.val[k]!).val < 4 → ∀ j < n,
      ((o.val[n * k + j]!).val : ℤ) = lane ps.val[k]! n (s.lanes k) j ⦄ := by
  have big := usize_big; have tries := tries_val
  unfold crs.fill
  refine spec_bind (Usize.div_spec _ (by simp)) fun d hd => ?_
  obtain rfl : d.val = n := by simp at hd; omega
  refine spec_bind (Usize.mul_spec (by simp; omega)) fun i1 h1 => spec_bind (Usize.add_spec (by simp at h1; omega)) fun R hR => ?_
  have eR : R.val = 2 * d.val + 1024 := by simp at h1; omega
  unfold crs.fill_loop0
  refine spec_bind (counted_loop _ (fun t (o : moulin_core.hash.Four × Slice U64 × Std.Array Usize 4#usize × Std.Array U128 4#usize ×
      Std.Array U32 4#usize × Bool × Usize) => o.1.lanes = (fun k => (s.lanes k).past (8 * t)) ∧ o.2.1.val.length = 4 * d.val ∧
      (∀ k < 4, Filling ps.val s.lanes d t o.2.1.val o.2.2.1.val o.2.2.2.1.val o.2.2.2.2.1.val k) ∧ t + o.2.2.2.2.2.2.val = 2 * d.val + 1024 ∧
      if o.2.2.2.2.2.1 then True else ∀ k < 4, (ps.val[k]!).val < 4 → (o.2.2.1.val[k]!).val = d.val)
    (fun (o : Slice U64 × Std.Array Usize 4#usize) => o.1.val.length = 4 * d.val ∧ ∀ k : ℕ, k < 4 → (ps.val[k]!).val < 4 → ∀ j < d.val,
      lane (ps.val[k]!).val d.val (s.lanes k) j = if j < (o.2.val[k]!).val then ((o.1.val[d.val * k + j]!).val : ℤ) else 0)
    (2 * d.val + 1024) ?_ 0 _ ⟨funext fun k => funext fun i => by simp [Xof.past], hv, fun k hk _ => ?_, by simp [eR], trivial⟩) ?_
  · rintro t ⟨st, v, filled, held, bits, missing, room⟩ ⟨h1, hv, h, left, hm⟩
    dsimp only at h1 hv h hm left ⊢
    unfold crs.fill_loop0.body
    cases missing
    · refine (spec_ok _).2 (.inr ⟨_, rfl, hv, fun k hk c j hj => ?_⟩)
      obtain ⟨r, u, l, le, -⟩ := h k hk c
      rw [l.done (by omega) (.inl (hm k hk c)) hj, sliced_at (by omega)]
    rw [if_pos rfl]
    split
    · rename_i gt
      have some : 0 < room.val := gt
      refine spec_bind (four_spec st) ?_
      rintro ⟨words, st'⟩ ⟨w1, w2⟩
      refine spec_bind (fill_turn ps d t words (by simpa [h1] using w1) v filled held bits hv h) ?_
      rintro ⟨v, filled, held, bits, missing⟩ h'
      refine spec_bind (Usize.sub_spec (show (1#usize).val ≤ room.val from some)) fun room' hr => (spec_ok _).2 (.inl ⟨_, rfl, by omega, ?_, h'.1, h'.2.1, ?_, h'.2.2⟩)
      · dsimp only at w2 ⊢
        funext k; rw [w2, h1]; exact xof_past _ _ _
      · have : room'.val = room.val - 1 := hr.1
        dsimp only; omega
    · rename_i gt
      have none : room.val = 0 := Nat.eq_zero_of_not_pos gt
      refine (spec_ok _).2 (.inr ⟨_, rfl, hv, fun k hk c j hj => ?_⟩)
      obtain ⟨r, u, l, le, fin⟩ := h k hk c
      rw [l.done (by omega) (fin.imp id fun x => ⟨by omega, x.2⟩) hj, sliced_at (by omega)]
  · rintro ⟨v', filled⟩ ⟨len, h⟩
    exact spec_mono (clear_spec ps filled d v' len) fun o ho => ⟨ho.1, fun k hk c j hj => (ho.2 k hk c j hj).trans (h k hk c j hj).symm⟩
  · have : d.val * (k + 1) ≤ d.val * 4 := Nat.mul_le_mul_left _ hk
    have : d.val * (k + 1) = d.val * k + d.val := rfl
    have sz := size_range (@prime_range ps.val[k]!)
    have z {ty : UScalarTy} (x : UScalar ty) : (Array.repeat 4#usize x).val[k]! = x := by interval_cases k <;> simp [Array.repeat]
    refine ⟨0, 0, ?_, le_rfl, .inr ⟨rfl, by dsimp only; rw [z]; show 0 < _; omega⟩⟩
    dsimp only
    rw [z, z, z]
    exact ⟨by rw [slice_length (by omega)]; omega, by simp, by simp, by simp [Xof.lead], by simp, by simp, fun j hj => by simp at hj⟩
end Refine.MoulinUnaided.Engine
