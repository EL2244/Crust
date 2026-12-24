import Refine.MoulinUnaided.Proof.Scale
import Refine.MoulinUnaided.Proof.Scalar
/-! # src/batch/lifting.rs -/
noncomputable section
namespace Refine.MoulinUnaided
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin _root_.MoulinUnaided Rust moulin_unaided moulin_mpc Finset

theorem coordinates : moulin_core.dist.COORDINATES.val = 2816 := by unfold moulin_core.dist.COORDINATES; rfl
theorem packed_val : online.PACKED = ok 768#usize := size_ok (by
  unfold online.PACKED mac.KEYS placement.DIGIT_ROWS; step*)
theorem el_injective : Function.Injective el := (algebraMap Fp F).injective
theorem Word.unique {ty m} {w : UScalar ty} {a b : ZMod m} [NeZero m] (h : Word w a) (h' : Word w b) : a = b :=
  h.cast.symm.trans h'.cast
theorem abs_le_size {n} {v : Fin n → ℤ} {b : ℕ} (h : size v ≤ b) (i) : |v i| ≤ b := by
  have := (le_sup (f := fun i => (v i).natAbs) (mem_univ i)).trans h
  rw [← Int.natCast_natAbs]; exact_mod_cast this
theorem Upto.set {α β : Type} [Inhabited α] {R : α → β → Prop} {n : ℕ} {l : List α} {x y : Fin n → β} (h : Upto R n l x)
    {i : ℕ} (hi : i < n) {a : α} (ha : R a (y ⟨i, hi⟩)) (e : ∀ j : Fin n, j.val ≠ i → x j = y j) : Upto R n (l.set i a) y := by
  refine ⟨by simp [h.1], fun j hj => ?_⟩
  have hl : j.val < l.length := h.1 ▸ hj
  rw [getElem!_pos _ j.val (by simpa using hl), List.getElem_set]
  split
  · rwa [show j = ⟨i, hi⟩ from Fin.ext (by dsimp only; omega)]
  · rw [← e j (by omega)]; exact h.at hj

/-- The ties of x, read from the stored rows. -/
theorem tie_slot {R first} {S : RowsOf 1 3201} (hS : Stores R first S) {pub : Vec 5 Fp × Vec 6 Fp}
    (h : Below P (R.ties.val.take 2816) (Fin.append (slots pub.1) (slots pub.2))) {n : ℕ} (hn : n < 2816) :
    S.tie 0 ⟨n, by omega⟩ = slotAt (coef pub) n := by
  have w := (word_take (n := 5 * 256 + 6 * 256) h hn).2
  rw [append_slots] at w
  exact ((hS.ties.at ⟨n, by omega⟩).congr (flat_eq _ _ 0 ⟨n, by omega⟩ (by simp))).unique w

theorem has_zeros (n : Usize) : Has (Array.repeat n moulin_core.field.Fp.ZERO).to_slice.val n.val fun _ => 0 :=
  ⟨by simp, fun i hi => by
    rw [Array.val_to_slice, Array.repeat_val, getElem!_pos _ _ (by simpa using hi), List.getElem_replicate]; exact fp_zero⟩
theorem pack_bits {a b : ℕ} (ha : a < 2 ^ 14) : a ||| b <<< 21 = a + 2 ^ 21 * b := by
  rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt (by omega : a < 2 ^ 21), Nat.shiftLeft_eq]; ring

theorem key_clone (k : moulin_core.fips.PublicKey) : moulin_core.fips.PublicKey.Insts.CoreCloneClone.clone k = ok k := by
  have arr {N} (a : Array U8 N) : core.array.CloneArray.clone core.clone.CloneU8 a = ok a :=
    Second.eq_ok (Array.clone_spec fun _ _ => rfl)
  have vec (v : alloc.vec.Vec U32) : alloc.vec.CloneVec.clone moulin_core.field.Fq.Insts.CoreCloneClone v = ok v := by
    have : Slice.clone moulin_core.field.Fq.Insts.CoreCloneClone.clone v.slice = ok v.slice :=
      Second.eq_ok (spec_mono (Slice.clone_spec fun _ _ => rfl) fun _ h => h.symm)
    unfold alloc.vec.CloneVec.clone
    rw [this, bind_tc_ok]
  simp only [moulin_core.fips.PublicKey.Insts.CoreCloneClone.clone, moulin_core.fips.Matrix.Insts.CoreCloneClone.clone, arr, vec,
    bind_tc_ok]
theorem words_to_vec (s : Slice U64) :
    alloc.slice.Slice.to_vec moulin_core.field.Fp.Insts.CoreCloneClone s ⦃ v => v.val = s.val ⦄ :=
  spec_mono (alloc.slice.Slice.to_vec_spec _ s fun _ _ => rfl) fun _ h => by rw [h]; rfl

variable [X : Ext]
/-! ## The loops of hide_commitment -/
theorem mask_loop {rows : online.AttemptRows} {first} {S : RowsOf 1 3201} (hS : Stores rows.test first S) {f : ℕ → Fp}
    (h : ∀ n (hn : n < 2816), S.mask 0 ⟨n, by omega⟩ = f n) {v : alloc.vec.Vec U64} (hv : v.val = []) :
    batch.lifting.hide_commitment_loop0 ⟨0#usize, moulin_core.dist.COORDINATES⟩ rows v ⦃ r => r.1 = rows ∧ Has r.2.val 2816 f ⦄ := by
  have big : 10000 ≤ Usize.max := by scalar_tac
  unfold batch.lifting.hide_commitment_loop0
  refine index_loop _ (fun i (p : alloc.vec.Vec U64) => Upto Word i p.val fun n : Fin 2816 => f n) _ _ _ _ (by simp)
    (hv ▸ Upto.nil) ?_ ?_
  · intro i it it' p hi e hp
    rw [coordinates] at hi
    simp only [batch.lifting.hide_commitment_loop0.body, e, bind_tc_ok]
    refine spec_bind (rows_mask hS (r := 0#usize) (k := i) (by decide) (by omega)) fun m hm => ?_
    refine spec_bind (secret_push _ p m (by rw [hp.1]; omega)) fun p' hp' => (spec_ok _).2 ⟨p', rfl, ?_⟩
    rw [hp']; exact hp.push hi (hm.congr (h i hi))
  · intro it it' p e hp
    rw [coordinates] at hp
    simp only [batch.lifting.hide_commitment_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, hp.1, fun i hi => hp.2 ⟨i, hi⟩ hi⟩

/-- One lifted value. -/
theorem lifted_spec {x : alloc.vec.Vec U64} {f} (hx : Has x.val 2816 f) {i : Usize} (hi : i.val < 2816) {d : Slice I64} {n}
    {e : Fin n → ℤ} (hd : IntsAre d.val e) (he : size e ≤ 2 ^ 62) {j : Usize} (hj : j.val < n) {β} {k : U32 → Result β} {post}
    (h : ∀ r, Word r ((roundDiv (q * (f i).val + e ⟨j, hj⟩) : ℤ) : Fq) → k r ⦃ post ⦄) :
    (do let a ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U64) x i
        let b ← Slice.index_usize d j
        let c ← lift (IScalar.cast .I128 b)
        let r ← moulin_core.lift.round_to_q a c
        k r) ⦃ post ⦄ := by
  have len := hx.1
  step as ⟨a, ha⟩
  have wa : Word a (f i) := by have := hx.2 i hi; rwa [getElem!_pos _ _ (by omega), ← ha] at this
  refine spec_bind (hd.upto.slice_index hj) fun b hb => ?_
  step as ⟨c, hc⟩
  have hc' : c.val = e ⟨j, hj⟩ := by rw [← hb, hc]; simp
  refine spec_bind (round_to_q_spec wa (by rw [hc']; exact_mod_cast abs_le_size he _)) fun r hr => h r (hc' ▸ hr)

theorem nonce_loop {x : alloc.vec.Vec U64} {f} (hx : Has x.val 2816 f) {d : Slice I64} {e : Vec 5 ℤ} (hd : IntsAre d.val e)
    (he : size e ≤ 2 ^ 62) {v : alloc.vec.Vec U32} (hv : v.val = []) :
    batch.lifting.hide_commitment_loop1 ⟨0#usize, 1280#usize⟩ d x v ⦃ y =>
      Below q y.val fun i : Fin (5 * 256) => ((roundDiv (q * (f i).val + e i) : ℤ) : Fq) ⦄ := by
  have big : 10000 ≤ Usize.max := by scalar_tac
  unfold batch.lifting.hide_commitment_loop1
  refine spec_mono (push_loop Word (fun p : alloc.vec.Vec U32 => p.val) (n := 5 * 256) _ _ rfl hv
    (fun i it it' p lt e hp => ?_) fun it it' s e => ?_) fun _ h => h.below
  · simp only [batch.lifting.hide_commitment_loop1.body, e, bind_tc_ok, secret_deref]
    refine lifted_spec hx (by omega) hd he lt fun r hr => ?_
    exact spec_bind (secret_push _ p r (by omega)) fun p' hp' => (spec_ok _).2 ⟨p', r, rfl, hp', hr⟩
  · simp only [batch.lifting.hide_commitment_loop1.body, e, bind_tc_ok]; rfl

theorem second_loop {x : alloc.vec.Vec U64} {f} (hx : Has x.val 2816 f) {d : Slice I64} {e : Vec 6 ℤ} (hd : IntsAre d.val e)
    (he : size e ≤ 2 ^ 62) {w : alloc.vec.Vec U32} {a : Vec 6 Fq} (hw : Below q w.val a) :
    batch.lifting.hide_commitment_loop2 ⟨0#usize, 1536#usize⟩ d x w ⦃ r =>
      Below q r.val (a + fun i : Fin (6 * 256) => ((roundDiv (q * (f (1280 + i)).val + e i) : ℤ) : Fq)) ⦄ := by
  have big : 10000 ≤ Usize.max := by scalar_tac
  unfold batch.lifting.hide_commitment_loop2
  refine index_loop _ (fun j (p : alloc.vec.Vec U32) => Upto Word (6 * 256) p.val fun i : Fin (6 * 256) =>
    if i.val < j then a i + ((roundDiv (q * (f (1280 + i)).val + e i) : ℤ) : Fq) else a i) _ _ _ _ (by simp)
    (by simpa using hw.upto) ?_ ?_
  · intro i it it' p hi e hp
    replace hi : i.val < 6 * 256 := hi
    have len := hp.1
    simp only [batch.lifting.hide_commitment_loop2.body, e, bind_tc_ok, secret_deref, Second.len_l]
    refine spec_bind (hp.vec_index hi) fun u hu => ?_
    simp only [lt_irrefl, if_false] at hu
    refine spec_bind (Usize.add_spec (by simp; omega)) fun j hj => ?_
    have hj' : j.val = 1280 + i.val := by simpa using hj
    refine lifted_spec hx (by omega) hd he hi fun r hr => spec_bind (fq_add hu hr) fun t ht => ?_
    simp only [moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok]
    change (_ >>= _) ⦃ _ ⦄
    rw [alloc.vec.Vec.index_mut_slice_index]
    refine spec_bind (alloc.vec.Vec.index_mut_usize_spec p i (by simpa [len] using hi)) ?_
    rintro ⟨_, back⟩ ⟨-, hback⟩
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hback, alloc.vec.Vec.set_val_eq]
    refine hp.set hi (by rw [if_pos (by simp), ← hj']; exact ht) fun g hg => ?_
    exact if_congr (by omega) rfl rfl
  · intro it it' p e hp
    simp only [batch.lifting.hide_commitment_loop2.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨p, rfl, hp.below.congr (funext fun i => if_pos i.isLt)⟩

theorem pack_loop {rows : online.AttemptRows} {first} {S : RowsOf 256 3} (hS : Stores rows.digits first S) {mw : Fin 768 → Fp}
    (h : ∀ g k, S.mask g k = mw ⟨3 * g + k, by omega⟩) {w : alloc.vec.Vec U32} {a : Vec 6 Fq} (hw : Below q w.val a)
    {v : alloc.vec.Vec U64} (hv : v.val = []) :
    batch.lifting.hide_commitment_loop3 ⟨0#usize, 768#usize⟩ rows w v ⦃ r => Below P r.val (pack (phase a) - mw) ⦄ := by
  have big : 10000 ≤ Usize.max := by scalar_tac
  have three := keys_val
  unfold batch.lifting.hide_commitment_loop3
  refine spec_mono (push_loop Word (fun p : alloc.vec.Vec U64 => p.val) (n := 768) _ _ rfl hv
    (fun i it it' p lt e hp => ?_) fun it it' s e => ?_) fun _ h => h.below
  · simp only [batch.lifting.hide_commitment_loop3.body, e, bind_tc_ok, secret_deref]
    refine spec_bind (Usize.mul_spec (by simp; omega)) fun i1 h1 => ?_
    replace h1 : i1.val = 2 * i.val := by simpa using h1
    refine spec_bind (hw.upto.vec_index (i := i1) (by omega)) fun u hu => spec_bind (phase_spec hu) fun p0 hp0 => ?_
    step as ⟨c0, hc0⟩
    refine spec_bind (Usize.mul_spec (by simp; omega)) fun i4 h4 => ?_
    replace h4 : i4.val = 2 * i.val := by simpa using h4
    refine spec_bind (Usize.add_spec (by simp; omega)) fun i5 h5 => ?_
    replace h5 : i5.val = 2 * i.val + 1 := by simpa [h4] using h5
    refine spec_bind (hw.upto.vec_index (i := i5) (by omega)) fun u' hu' => spec_bind (phase_spec hu') fun p1 hp1 => ?_
    step as ⟨c1, hc1⟩
    step as ⟨sh, hsh⟩
    step as ⟨pk, hpk⟩
    have l0 : p0.val < 2 ^ 14 := hp0 ▸ Nat.mod_lt _ (by norm_num)
    have l1 : p1.val < 2 ^ 14 := hp1 ▸ Nat.mod_lt _ (by norm_num)
    have e0 : c0.val = p0.val := by rw [hc0]; simp
    have e1 : c1.val = p1.val := by rw [hc1]; simp
    have esh : sh.val = p1.val <<< 21 := by
      rw [hsh, e1]; exact Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; simp [U64.size, U64.numBits]; omega)
    have epk : pk.val = p0.val + 2 ^ 21 * p1.val := by rw [hpk, UScalar.val_or, e0, esh, pack_bits l0]
    refine spec_bind (fp_reduce pk) fun f2 h2 => ?_
    refine spec_bind (Usize.div_spec i (by rw [three]; omega)) fun g hg => ?_
    refine spec_bind (Usize.rem_spec i (by rw [three]; omega)) fun k hk => ?_
    rw [three] at hg hk
    refine spec_bind (rows_mask hS (r := g) (k := k) (by omega) (by omega)) fun m hm => spec_bind (fp_sub h2 hm) fun t ht => ?_
    refine spec_bind (secret_push _ p t (by omega)) fun p' hp' => (spec_ok _).2 ⟨p', t, rfl, hp', ht.congr ?_⟩
    rw [h, epk, hp0, hp1, Pi.sub_apply]
    refine congrArg₂ _ ?_ (congrArg mw (Fin.ext (by dsimp only; omega)))
    simp only [pack, phase, ZMod.val_natCast, h1, h5]
    push_cast; rfl
  · simp only [batch.lifting.hide_commitment_loop3.body, e, bind_tc_ok]; rfl

/-! ## The three steps -/
section Steps
variable {me : Fetched} {party first : Bool} {k : Size} {pk : PK} {d : KeyVec} {dw : Fin 768 → Fp} {a : Slot} {params}
omit X in
theorem lift_low (x : Vec 5 Fp × Vec 6 Fp) (i : Fin (5 * 256)) : (liftAt k i : Fp) * coef x i = k.lift₁ * x.1 i := by
  have := i.isLt
  rw [coef_low, liftAt, if_pos (by omega)]; simp
omit X in
theorem lift_high (x : Vec 5 Fp × Vec 6 Fp) (i : Fin (6 * 256)) :
    (liftAt k (1280 + i) : Fp) * coef x (1280 + i) = k.lift₂ * x.2 i := by
  rw [coef_high, liftAt, if_neg (by omega)]

theorem hide_spec (hk : ParamsAre params k) {m rows} {pad : Slice U64} {e₁ e₂ : Slice I64} (hm : MatrixIs m pk.rho pk.A)
    (hr : RowsAre (settingOf me party first k pk d dw a) (me.pub a) rows)
    (hp : Below P pad.val (Fin.append (me.pads.1 a).1 (me.pads.1 a).2)) (h1 : IntsAre e₁.val (me.dithers a).1)
    (h2 : IntsAre e₂.val (me.dithers a).2) (s1 : size (me.dithers a).1 ≤ 2 ^ 62) (s2 : size (me.dithers a).2 ≤ 2 ^ 62) :
    batch.lifting.hide_commitment params m rows pad e₁ e₂ ⦃ r => Below q r.1.val (me.lifted first k a).1 ∧
      Below P r.2.val (packed pk.A (me.lifted first k a) - (me.batch.2.2 a).2.2) ⦄ := by
  obtain ⟨S, hS, test⟩ := hr.test
  obtain ⟨D, hD, digits, bare⟩ := hr.digits
  let x : Vec 5 Fp × Vec 6 Fp := (fun j => (me.batch.2.2 a).2.1 (.inl (.inl j)), fun j => (me.batch.2.2 a).2.1 (.inl (.inr j)))
  let u := x - if first then me.pub a else 0
  have masks (n : ℕ) (hn : n < 2816) : S.mask 0 ⟨n, by omega⟩ = slotAt (coef u) n := by
    have value := congrFun (congrArg (·.2.1) test) ⟨n, by omega⟩
    dsimp only at value
    rw [inSlots_el] at value
    replace value : S.mask 0 ⟨n, _⟩ + (if first then S.tie 0 ⟨n, _⟩ else 0) = _ := el_injective value
    rw [tie_slot hS hr.ties hn, inSlots_coef _ hn] at value
    rw [eq_sub_of_add_eq value]
    cases first
    · simp only [u, Bool.false_eq_true, if_false, sub_zero]; rfl
    · simp only [u, if_true, coef_sub, slotAt_sub]; rfl
  have l0 : pad.len = moulin_core.dist.COORDINATES := UScalar.eq_of_val_eq (by rw [coordinates]; simpa using hp.upto.1)
  have l1 : e₁.len = 1280#usize := UScalar.eq_of_val_eq (by simpa using h1.upto.1)
  have l2 : e₂.len = 1536#usize := UScalar.eq_of_val_eq (by simpa using h2.upto.1)
  have hp' : Has pad.val 2816 (coef (me.pads.1 a)) :=
    (Has.of_below (n := 5 * 256 + 6 * 256) hp).congr fun i hi => by rw [dif_pos hi, append_coef]
  unfold batch.lifting.hide_commitment
  simp only [massert, l0, l1, l2, Second.len_l, Second.len_k, packed_val, if_true, bind_tc_ok, secret_new, secret_deref,
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, Std.lift, alloc.vec.Vec.deref_mut]
  refine spec_bind (mask_loop hS masks rfl) ?_
  rintro ⟨_, x1⟩ ⟨rfl, hx1⟩
  refine spec_bind (scale_up_spec hk (s := x1.slice) hx1 hp') fun s hs => ?_
  replace hs : Has (⟨s⟩ : alloc.vec.Vec U64).val 2816 fun i => (liftAt k i : Fp) * coef (me.nonce first a) i :=
    hs.congr fun i _ => by rw [← coef_add]; rfl
  refine spec_bind (nonce_loop hs h1 s1 rfl) fun y hy => ?_
  replace hy : Below q y.val (me.lifted first k a).1 := hy.congr (funext fun i => by rw [lift_low]; rfl)
  refine spec_bind (times_spec hm (v := y.deref) (by simpa using hy)) fun w hw => ?_
  refine spec_bind (second_loop hs h2 s2 hw) fun w1 hw1 => ?_
  replace hw1 : Below q w1.val (pk.A.app (me.lifted first k a).1 + (me.lifted first k a).2) :=
    hw1.congr (congrArg _ (funext fun i => by rw [lift_high]; rfl))
  refine spec_bind (pack_loop hD (mw := (me.batch.2.2 a).2.2) (fun g j => ?_) hw1 rfl) fun t ht => (spec_ok _).2 ⟨hy, ht⟩
  have : D.mask g j + (if first then D.tie g j else 0) = _ := el_injective ((digits g).2 j)
  rwa [bare, Pi.zero_apply, Pi.zero_apply, ite_self, add_zero] at this

theorem attempt_spec (hk : ParamsAre params k) {rows} {y : alloc.vec.Vec U32} {sums : Slice U64}
    (hr : RowsAre (settingOf me party first k pk d dw a) (me.pub a) rows) (hy : party → Below q y.val (me.lifted first k a).1)
    (hs : Below P sums.val dw) :
    batch.lifting.attempt params rows y sums ⦃ t => AttemptIs (settingOf me party first k pk d dw a) t ⦄ := by
  have big : 10000 ≤ Usize.max := by scalar_tac
  obtain ⟨S, hS, test⟩ := hr.test
  unfold batch.lifting.attempt
  refine spec_bind (Pₘ := fun r => r.1 = rows ∧ Has r.2.val 2816 (slotAt (coef (me.pub a)))) ?_ ?_
  · unfold batch.lifting.attempt_loop0
    refine index_loop _ (fun i (p : alloc.vec.Vec U64) => Upto Word i p.val fun n : Fin 2816 => slotAt (coef (me.pub a)) n)
      _ _ _ _ (by simp) Upto.nil ?_ ?_
    · intro i it it' p hi e hp
      rw [coordinates] at hi
      simp only [batch.lifting.attempt_loop0.body, e, bind_tc_ok]
      refine spec_bind (rows_tie hS (r := 0#usize) (k := i) (by decide) (by omega)) fun m hm => ?_
      refine spec_bind (alloc.vec.Vec.push_spec p m (by rw [hp.1]; omega)) fun p' hp' => (spec_ok _).2 ⟨p', rfl, ?_⟩
      rw [hp']; exact hp.push hi (hm.congr (tie_slot hS hr.ties hi))
    · intro it it' p e hp
      rw [coordinates] at hp
      simp only [batch.lifting.attempt_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, rfl, hp.1, fun i hi => hp.2 ⟨i, hi⟩ hi⟩
  rintro ⟨_, x1⟩ ⟨rfl, hx1⟩
  simp only [Std.lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
  have zeros := has_zeros 2816#usize
  refine spec_bind (scale_up_spec hk (s := x1.slice) hx1 zeros) fun s hs' => ?_
  refine spec_bind (Pₘ := fun p => Below q p.val fun i : Fin (5 * 256 + 6 * 256) =>
    ((roundDiv (q * ((liftAt k i : Fp) * coef (me.pub a) i).val + 0) : ℤ) : Fq)) ?_ fun p hp => ?_
  · unfold batch.lifting.attempt_loop1
    refine spec_mono (push_loop Word (fun p : alloc.vec.Vec U32 => p.val) (n := 5 * 256 + 6 * 256) _ _ coordinates rfl
      (fun i it it' p lt e hp => ?_) fun it it' s e => ?_) fun _ h => h.below
    · simp only [batch.lifting.attempt_loop1.body, e, bind_tc_ok]
      have len : (⟨s⟩ : alloc.vec.Vec U64).val.length = 2816 := hs'.1
      step as ⟨u, hu⟩
      have wu : Word u ((liftAt k i : Fp) * coef (me.pub a) i) := by
        have := (hs'.2 i (by omega)).congr (b := (liftAt k i : Fp) * coef (me.pub a) i) (congrArg _ (add_zero _))
        rw [getElem!_pos _ _ (by rw [hs'.1]; omega)] at this
        rw [hu]; exact this
      refine spec_bind (round_to_q_spec wu (e := 0#i128) (by simp)) fun r hr => ?_
      exact spec_bind (alloc.vec.Vec.push_spec p r (by omega)) fun p' hp' => (spec_ok _).2 ⟨p', r, rfl, hp', hr⟩
    · simp only [batch.lifting.attempt_loop1.body, e, bind_tc_ok]; rfl
  refine spec_bind (words_to_vec sums) fun v hv => (spec_ok _).2 ⟨hv ▸ hs, hr.digits.imp fun _ h => ⟨h.1, h.2.1⟩, hr.test, hr.cells,
    hr.cover, ⟨liftVec k.lift₂ (me.pub a).2 0, hp.congr (funext fun i => ?_), rfl⟩, hy⟩
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [Fin.append_left, Fin.val_castAdd, lift_low]; rfl
  · rw [Fin.append_right, Fin.val_natAdd, lift_high]; rfl

theorem loaded_spec (hk : ParamsAre params k) {key} {sums : Slice U64} (hkey : KeyIs key pk)
    (hs : Below P (sums.val.take 2944) d.values) :
    batch.lifting.loaded key params sums ⦃ l => LoadedIs (settingOf me party first k pk d dw a) l ⦄ := by
  have big : 10000 ≤ Usize.max := by scalar_tac
  have len : 2944 ≤ sums.val.length := (word_take hs (i := 0) (by omega)).1
  have coords := coordinates
  have gram : placement.GRAM.val = 128 := by unfold placement.GRAM; rfl
  unfold batch.lifting.loaded
  step as ⟨s, s1, s2⟩
  refine spec_bind (words_to_vec s) fun v hv => ?_
  simp only [Std.lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
  have hv' : Below P v.slice.val fun i : Fin (11 * 256) => coef (d.s1, d.s2) i := by
    refine Has.below (f := coef (d.s1, d.s2)) ⟨by show v.val.length = _; rw [hv]; simpa [coords] using s2, fun i hi => ?_⟩ fun _ => rfl
    show Word v.val[i]! _
    rw [hv, s1, coords, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Nat.zero_add]
    refine (word_take hs (i := i) (by omega)).2.congr ?_
    unfold coef
    split
    · rfl
    · exact congrArg d.values (Fin.ext (by dsimp only; omega))
  refine spec_bind (forward_each_spec hv') fun t ht => ?_
  refine spec_bind (Usize.add_spec (by omega)) fun i hi => ?_
  step as ⟨g, g1, g2⟩
  refine spec_bind (words_to_vec g) fun w hw => ?_
  simp only [key_clone, moulin_core.fips.PublicKey.impl.matrix, bind_tc_ok]
  obtain ⟨table, e, -⟩ := spec_imp_exists (table_returns hkey.1)
  rw [e, bind_tc_ok]
  refine (spec_ok _).2 ⟨hkey, e, hk, ht.congr (funext fun j => ?_), ?_⟩
  · refine Eq.trans (slots_at _ (coef (d.s1, d.s2)) 0 (fun j => by simp) j) (Eq.trans ?_ (append_slots (d.s1, d.s2) j).symm)
    exact congrArg _ (by omega)
  · refine Upto.below ⟨by show w.val.length = _; rw [hw]; simp at g2; omega, fun j hj => ?_⟩
    show Word w.val[j.val]! _
    rw [hw, g1, coords, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
    exact (word_take hs (i := 2816 + j) (by omega)).2
end Steps

theorem lifting : Lifting := fun _ _ _ _ _ _ _ _ _ hk =>
  ⟨fun _ _ _ _ _ => hide_spec hk, fun _ _ _ => attempt_spec hk, fun _ _ => loaded_spec hk⟩
end Refine.MoulinUnaided
