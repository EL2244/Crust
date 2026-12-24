import Refine.Frazil.Proof.Sources.Base
import Refine.SeedEngine.Proof.Pieces
import Refine.SeedEngine.Proof.Fq
/-! # Spares, and the sums modulo P -/
noncomputable section
namespace Refine.Frazil.Sources
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Classical
open frazil.sources (Want Expanded)
open Refine.SeedEngine.Large (P room IsP pointP RedSix elsSix elSix Fp inSix sixFrom)
open Refine.Mldsa (read)
variable [X : Ext]

omit X in
omit X in
theorem at_spec {T : Type} [Inhabited T] (a : Slice T) (i : Usize) (h : i.val < a.val.length) :
    Slice.index_usize a i ⦃ r => r = a.val[i.val]! ⦄ :=
  spec_mono (Slice.index_usize_spec a i h) fun _ e => by rw [e, getElem!_pos]
omit X in
/-- A run of n places, to read and to write. -/
theorem window {T : Type} [Inhabited T] (s : Slice T) (a b : Usize) (n : ℕ) (hb : b.val = a.val + n) (h : b.val ≤ s.val.length) :
    core.slice.index.SliceIndexRangeUsizeSlice.index_mut ⟨a, b⟩ s ⦃ w back => w.val.length = n ∧
      (∀ c < n, w.val[c]! = s.val[a.val + c]!) ∧ ∀ w' : Slice T, w'.val.length = n → (back w').val.length = s.val.length ∧
        ∀ j, (back w').val[j]! = if a.val ≤ j ∧ j < a.val + n then w'.val[j - a.val]! else s.val[j]! ⦄ := by
  step as ⟨w, back, h1, h2, h3⟩
  have h2 : w.val.length = b.val - a.val := h2
  refine ⟨by omega, fun c hc => by rw [h1, List.getElem!_slice _ _ _ _ (by omega)], fun w' hw => ⟨by rw [h3, Slice.setSlice!_val, List.length_setSlice!], fun j => ?_⟩⟩
  rw [h3, Slice.setSlice!_val]
  split
  · rw [List.getElem!_setSlice!_middle _ _ _ _ (by omega)]
  · rw [List.getElem!_setSlice!_same _ _ _ _ (by omega)]
omit X in
theorem window_read {T : Type} [Inhabited T] (s : Slice T) (a b : Usize) (n : ℕ) (hb : b.val = a.val + n) (h : b.val ≤ s.val.length) :
    core.slice.index.SliceIndexRangeUsizeSlice.index ⟨a, b⟩ s ⦃ w => w.val.length = n ∧
      ∀ c < n, w.val[c]! = s.val[a.val + c]! ⦄ := by
  step as ⟨w, h1, h2⟩
  have h2 : w.val.length = b.val - a.val := h2
  exact ⟨by omega, fun c hc => by rw [h1, List.getElem!_slice _ _ _ _ (by omega)]⟩

omit X in
theorem cast128 (x : U64) : (UScalar.cast .U128 x).val = x.val := by scalar_tac
omit X in
theorem over_top (x room : U64) (h : 2 ^ 63 ≤ room.val) (hx : room.val ≤ x.val) :
    2 ^ 63 ≤ (x &&& ~~~ core.num.U64.wrapping_sub x room).val := by
  have bx : x.val < 2 ^ 64 := x.hBounds
  have hw : (core.num.U64.wrapping_sub x room).val = x.val - room.val := by
    rw [core.num.U64.wrapping_sub, UScalar.wrapping_sub_val_eq, Scalar.size_eq]
    simp only [UScalarTy.numBits]; omega
  have hn : (~~~ core.num.U64.wrapping_sub x room).val = 2 ^ 64 - 1 - (x.val - room.val) := by
    rw [← hw]; exact BitVec.toNat_not
  rw [UScalar.val_and]
  refine Nat.ge_two_pow_of_testBit ?_
  rw [Nat.testBit_and, Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (by omega) bx,
    Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (by omega) (by omega)]
  rfl
omit X in
theorem refused_spec (x : Slice U64) (room : U64) (h : 2 ^ 63 ≤ room.val) :
    sources.refused x room ⦃ b => b = false → ∀ j < x.val.length, (x.val[j]!).val < room.val ⦄ := by
  unfold sources.refused sources.refused_loop
  refine spec_bind (index_loop _ (fun k (o : U64) => o.val < 2 ^ 63 → ∀ j < k, (x.val[j]!).val < room.val)
    (fun o => o.val < 2 ^ 63 → ∀ j < x.val.length, (x.val[j]!).val < room.val) _ _ _ (by simp) (by simp) ?_ ?_) fun o ho => ?_
  · intro i it it' o hi e q
    have hi : i.val < x.val.length := by simpa using hi
    simp only [sources.refused_loop.body, e, bind_tc_ok, lift]
    step with at_spec x i hi as ⟨a, ha⟩
    step with at_spec x i hi as ⟨b, hb⟩
    refine ⟨_, rfl, fun c j hj => ?_⟩
    rw [UScalar.val_or] at c
    have c1 := lt_of_le_of_lt Nat.left_le_or c
    have c2 := lt_of_le_of_lt Nat.right_le_or c
    by_cases g : j = i.val
    · subst g
      by_contra n
      have := over_top a room h (by rw [ha]; omega)
      rw [hb, ← ha] at c2; omega
    · exact q c1 j (by omega)
  · intro it it' o e q
    simp only [sources.refused_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using q⟩
  · step as ⟨t, ht⟩
    step as ⟨u, hu⟩
    intro c
    refine ho ?_
    have bo : o.val < 2 ^ 64 := o.hBounds
    by_contra n
    have : u = 1#u64 := UScalar.eq_of_val_eq (by rw [hu, ht, Nat.shiftRight_eq_div_pow]; simp; omega)
    simp [this] at c

theorem mend_at {aes} (R : Real X aes) {k x nm} (hx : Opens x k nm) (a block : Usize) (words : Slice U64) (bound : U64)
    (ha : a.val < k.sets.val.length) (hb : block.val < 2 ^ 56) (hw : words.val.length < 2 ^ 56) (h : 2 ^ 63 ≤ bound.val) :
    sources.mend x a block words bound ⦃ r => r.val.length = words.val.length ∧ ∀ j < words.val.length, (r.val[j]!).val =
      if (words.val[j]!).val < bound.val then (words.val[j]!).val
      else spareUnder aes k.terms.long (pieceKey k nm a.val) (4 * block.val + 2 * j) bound.val ⦄ := by
  have M := usize_max R.words
  unfold sources.mend
  step with refused_spec words bound h as ⟨b, hr⟩
  have key : ∀ n : Usize, n.val ≤ words.val.length → (∀ j, n.val ≤ j → j < words.val.length → (words.val[j]!).val < bound.val) →
      sources.mend_loop ⟨0#usize, n⟩ x a block words bound ⦃ r => r.val.length = words.val.length ∧ ∀ j < words.val.length, (r.val[j]!).val =
        if (words.val[j]!).val < bound.val then (words.val[j]!).val
        else spareUnder aes k.terms.long (pieceKey k nm a.val) (4 * block.val + 2 * j) bound.val ⦄ := by
    intro n hn rest
    unfold sources.mend_loop
    refine index_loop _ (fun t (r : Slice U64) => r.val.length = words.val.length ∧ (∀ j < t, (r.val[j]!).val =
      if (words.val[j]!).val < bound.val then (words.val[j]!).val
      else spareUnder aes k.terms.long (pieceKey k nm a.val) (4 * block.val + 2 * j) bound.val) ∧ ∀ j, t ≤ j → r.val[j]! = words.val[j]!)
      _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro i it it' y hi e ⟨l, q, o⟩
      simp only [sources.mend_loop.body, e, bind_tc_ok]
      step with at_spec y i (by omega) as ⟨v, hv⟩
      rw [o _ le_rfl] at hv
      step as ⟨c, hc⟩
      split
      · have g : bound.val ≤ v.val := by simpa [hc] using ‹c = true›
        step as ⟨i2, e2⟩
        step as ⟨i3, e3⟩
        step as ⟨i4, e4⟩
        step with pieces_spare_under_spec R.cipher hx a ha i4 bound as ⟨z, hz⟩
        step as ⟨s, hs⟩
        refine ⟨_, rfl, by simp [hs, l], fun j hj => ?_, fun j hj => ?_⟩ <;> rw [hs, Slice.set_val_eq, get_set _ _ _ _ (by omega)]
        · split
          · subst j; rw [← hv, if_neg (by omega), hz, e4, e2, e3]
          · exact q j (by omega)
        · rw [if_neg (by omega), o j (by omega)]
      · have g : v.val < bound.val := by simpa [hc] using ‹¬ c = true›
        refine (spec_ok _).2 ⟨_, rfl, l, fun j hj => ?_, fun j hj => o j (by omega)⟩
        by_cases c : j = i.val
        · subst c; rw [o _ le_rfl, ← hv, if_pos g]
        · exact q j (by omega)
    · rintro it it' y e ⟨l, q, o⟩
      simp only [sources.mend_loop.body, e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, l, fun j hj => ?_⟩
      by_cases c : j < n.val
      · exact q j c
      · rw [o j (by omega), if_pos (rest j (by omega) hj)]
  cases b
  · simp only [Bool.false_eq_true, if_false, bind_tc_ok]
    exact key _ (by simp) fun j _ hj => hr rfl j hj
  · simp only [if_true, bind_tc_ok]
    exact key _ (by simp) fun j h1 h2 => by simp at h1; omega
theorem mend_spec {aes} (R : Real X aes) {k x nm} (_ : Seeded k) (hx : Opens x k nm) (a block : Usize) (words : Slice U64) (bound : U64)
    (ha : a.val < k.sets.val.length) (hb : block.val < 2 ^ 56) (hw : words.val.length < 2 ^ 56) (h : 2 ^ 63 ≤ bound.val) :
    sources.mend x a block words bound ⦃ r => nats r.val = (nats words.val).mapIdx fun i v =>
      if v < bound.val then v else spareUnder aes k.terms.long (pieceKey k nm a.val) (4 * block.val + 2 * i) bound.val ⦄ :=
  spec_mono (mend_at R hx a block words bound ha hb hw h) fun r ⟨l, q⟩ => List.ext_getElem (by simp [l]) fun j h1 h2 => by
    have hj : j < words.val.length := by simpa using h2
    have := q j hj
    rw [getElem!_pos r.val j (by omega), getElem!_pos words.val j hj] at this
    simpa [nats] using this
/-- String c of the value at this block, in set number a. -/
def six (σ : Source) (w : Want) (c a : ℕ) : ℕ := σ.eight P a (4 * w.block.val + 2 * c)
theorem strings_spec {σ : Source} (R : Real X σ.aes) (hk : Seeded σ.keys) {x} (hx : Opens x σ.keys σ.title) (a : Usize)
    (ha : a.val < σ.keys.sets.val.length) (p : Slice Want) (hp : Placed p.val) (part : Slice (Array U8 8#usize)) (words : Slice U64)
    (hw : words.val.length = 6 * p.val.length) (hl : words.val.length ≤ part.val.length)
    (h : ∀ i < p.val.length, ∀ c < 6, bytes (part.val[6 * i + c]!).val = read (σ.tape a.val) (16 * (p.val[i]!).block.val + 8 * c) 8) :
    sources.strings x a p part words ⦃ r => r.val.length = 6 * p.val.length ∧
      ∀ i < p.val.length, ∀ c < 6, (r.val[6 * i + c]!).val = six σ p.val[i]! c a.val ⦄ := by
  have M := usize_max R.words
  have pl := hp.1
  unfold sources.strings sources.strings_loop0
  refine spec_bind (Gaps.slice_loop _ (fun j (v : U64) => v.val = number (bytes (part.val[j]!).val)) words ?_ ?_) fun w ⟨lw, qw⟩ => ?_
  · intro i it it' y hi e ly _
    simp only [sources.strings_loop0.body, e, bind_tc_ok, lift]
    step with at_spec part i (by omega) as ⟨b, hb⟩
    step as ⟨s, hs⟩
    exact ⟨core.num.U64.from_le_bytes b, by rw [u64_from_le, hb], by rw [hs]⟩
  · intro it it' y e
    simp [sources.strings_loop0.body, e]
  have plain : ∀ i < p.val.length, ∀ c < 6, six σ p.val[i]! c a.val = if (w.val[6 * i + c]!).val < room P then (w.val[6 * i + c]!).val else
      spareUnder σ.aes σ.keys.terms.long (pieceKey σ.keys σ.title a.val) (4 * (p.val[i]!).block.val + 2 * c) (room P) := fun i hi c hc => by
    rw [qw _ (by omega), h i hi c hc, six, Source.eight, show 4 * (4 * (p.val[i]!).block.val + 2 * c) = 16 * (p.val[i]!).block.val + 8 * c by omega]
  have top : 2 ^ 63 ≤ room P := by rw [Large.room_eq]; norm_num
  step with Large.room_spec as ⟨ρ, hρ⟩
  step with refused_spec w ρ (by omega) as ⟨b, hr⟩
  have key : ∀ n : Usize, n.val ≤ p.val.length → (∀ j, 6 * n.val ≤ j → j < w.val.length → (w.val[j]!).val < room P) →
      sources.strings_loop1 ⟨0#usize, n⟩ x a p w ⦃ r => r.val.length = 6 * p.val.length ∧
        ∀ i < p.val.length, ∀ c < 6, (r.val[6 * i + c]!).val = six σ p.val[i]! c a.val ⦄ := by
    intro n hn rest
    unfold sources.strings_loop1
    refine index_loop _ (fun t (r : Slice U64) => r.val.length = 6 * p.val.length ∧
      (∀ i < t, ∀ c < 6, (r.val[6 * i + c]!).val = six σ p.val[i]! c a.val) ∧ ∀ j, 6 * t ≤ j → r.val[j]! = w.val[j]!)
      _ _ _ _ (by simp) ⟨by omega, by simp, by simp⟩ ?_ ?_
    · rintro i it it' y hi e ⟨l, q, o⟩
      simp only [sources.strings_loop1.body, e, bind_tc_ok]
      step with at_spec p i (by omega) as ⟨v, hv⟩
      step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      step as ⟨i3, e3⟩
      step with window y i1 i3 6 (by omega) (by omega) as ⟨s, back, ls, qs, hback⟩
      step with Large.room_spec as ⟨ρ', hρ'⟩
      have hb : v.block.val < 2 ^ 55 := hp.2 v (by rw [hv, getElem!_pos p.val _ (by omega)]; exact List.getElem_mem _)
      step with mend_at R hx a v.block s ρ' ha (by omega) (by omega) (by omega) as ⟨z, lz, qz⟩
      obtain ⟨lb, qb⟩ := hback z (by omega)
      refine ⟨_, rfl, by omega, fun j hj c hc => ?_, fun j hj => by rw [qb, if_neg (by omega), o j (by omega)]⟩
      rw [qb]
      split
      · obtain rfl : j = i.val := by omega
        rw [show 6 * i.val + c - i1.val = c by omega, qz c (by omega), qs c hc, e1, o _ (by omega), plain _ (by omega) c hc, hρ', hv]
      · exact q j (by omega) c hc
    · rintro it it' y e ⟨l, q, o⟩
      simp only [sources.strings_loop1.body, e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, l, fun i hi c hc => ?_⟩
      by_cases g : i < n.val
      · exact q i g c hc
      · rw [o _ (by omega), plain i hi c hc, if_pos (rest _ (by omega) (by omega))]
  cases b
  · simp only [Bool.false_eq_true, if_false, bind_tc_ok]
    exact key _ (by simp) fun j _ hj => hρ ▸ hr rfl j hj
  · simp only [if_true, bind_tc_ok]
    exact key _ (by simp) fun j h1 h2 => by simp at h1; omega
/-- The totals after the first a sets lie under n 2^113. -/
def Totals (σ : Source) (p : List Want) (a n : ℕ) (t : List U128) : Prop := t.length = 12 * p.length ∧ (∀ x ∈ t, x.val < n * 2 ^ 113) ∧
  ∀ i < p.length, ∀ c < 6,
    ((t[12 * i + c]!).val : Fp) = ∑ b ∈ Finset.range a with σ.set b &&& (p[i]!).owner.val = 0, six σ p[i]! c b * phi pointP 0 (σ.signed b) σ.me ∧
    ((t[12 * i + 6 + c]!).val : Fp) = ∑ b ∈ Finset.range a with σ.set b &&& (p[i]!).owner.val = 0, (six σ p[i]! c b : Fp)
omit X in
theorem add_six_spec (s : Slice U128) (part : Slice U64) (w : U128) (hs : s.val.length = 12) (hp : part.val.length = 6) (hw : w.val < 2 ^ 49)
    (h : ∀ j < 12, (s.val[j]!).val < 2 ^ 127) : sources.add_six s part w ⦃ r => r.val.length = 12 ∧ ∀ c < 6,
      (r.val[c]!).val = (s.val[c]!).val + (part.val[c]!).val * w.val ∧ (r.val[6 + c]!).val = (s.val[6 + c]!).val + (part.val[c]!).val ⦄ := by
  unfold sources.add_six sources.add_six_loop
  refine index_loop _ (fun t (r : Slice U128) => r.val.length = 12 ∧ (∀ c < t,
    (r.val[c]!).val = (s.val[c]!).val + (part.val[c]!).val * w.val ∧ (r.val[6 + c]!).val = (s.val[6 + c]!).val + (part.val[c]!).val) ∧
    ∀ c < 6, t ≤ c → r.val[c]! = s.val[c]! ∧ r.val[6 + c]! = s.val[6 + c]!) _ _ _ _ (by simp) ⟨hs, by simp, by simp⟩ ?_ ?_
  · rintro c it it' y hc e ⟨l, q, o⟩
    have hc : c.val < 6 := hc
    have := usize_big
    obtain ⟨o1, o2⟩ := o c.val hc le_rfl
    simp only [sources.add_six_loop.body, e, bind_tc_ok, lift]
    step with at_spec y c (by omega) as ⟨u, hu⟩
    step with at_spec part c (by omega) as ⟨v, hv⟩
    step as ⟨y1, h1⟩
    have l1 : y1.val.length = 12 := by simp [h1, l]
    step as ⟨i, ei⟩
    step with at_spec y1 i (by omega) as ⟨u', hu'⟩
    step with at_spec part c (by omega) as ⟨v', hv'⟩
    step as ⟨j, ej⟩
    step as ⟨y2, h2⟩
    have bv : v.val < 2 ^ 64 := v.hBounds
    have bv' : v'.val < 2 ^ 64 := v'.hBounds
    have pv : v.val * w.val < 2 ^ 64 * 2 ^ 49 := Nat.mul_lt_mul'' bv hw
    have cv := cast128 v
    have cv' := cast128 v'
    rw [h1, Slice.set_val_eq, get_set _ _ _ _ (by omega), if_neg (by omega), ei, o2] at hu'
    rw [o1] at hu
    have b1 := h c.val (by omega)
    have b2 := h (6 + c.val) (by omega)
    rw [← hu] at b1
    rw [← hu'] at b2
    have a1 : (core.num.U128.wrapping_add u (core.num.U128.wrapping_mul (UScalar.cast .U128 v) w)).val = u.val + v.val * w.val := by
      rw [core.num.U128.wrapping_add, UScalar.wrapping_add_val_eq, core.num.U128.wrapping_mul, UScalar.wrapping_mul_val_eq, Large.size128'', cv,
        Nat.mod_eq_of_lt (a := v.val * w.val) (by omega), Nat.mod_eq_of_lt (by omega)]
    have a2 : (core.num.U128.wrapping_add u' (UScalar.cast .U128 v')).val = u'.val + v'.val := by
      rw [core.num.U128.wrapping_add, UScalar.wrapping_add_val_eq, Large.size128'', cv', Nat.mod_eq_of_lt (by omega)]
    have get : ∀ d, y2.val[d]! = if d = 6 + c.val then core.num.U128.wrapping_add u' (UScalar.cast .U128 v') else
        if d = c.val then core.num.U128.wrapping_add u (core.num.U128.wrapping_mul (UScalar.cast .U128 v) w) else y.val[d]! := fun d => by
      rw [h2, Slice.set_val_eq, get_set _ _ _ _ (by omega), h1, Slice.set_val_eq, get_set _ _ _ _ (by omega), ej]
    refine ⟨_, rfl, by simp [h2, l1], fun d hd => ?_, fun d hd hd' => ?_⟩
    · by_cases g : d = c.val
      · subst g
        rw [get, get, if_neg (by omega), if_pos rfl, if_pos rfl, a1, a2, hu, hu', hv, hv']
        exact ⟨rfl, rfl⟩
      · rw [get, get, if_neg (by omega), if_neg g, if_neg (by omega), if_neg (by omega)]
        exact q d (by omega)
    · rw [get, get, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      exact o d hd (by omega)
  · rintro it it' y e ⟨l, q, -⟩
    simp only [sources.add_six_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, l, q⟩
omit X in
theorem all_lt {t : List U128} {B : ℕ} : (∀ x ∈ t, x.val < B) ↔ ∀ j < t.length, (t[j]!).val < B :=
  ⟨fun h j hj => h _ (by rw [getElem!_pos t j hj]; exact List.getElem_mem _), fun h x hx => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    simpa [getElem!_pos t j hj] using h j hj⟩
/-- The sums of the first k values hold set number a, and the others are those of t. -/
def Adding (σ : Source) (p : List Want) (a n : ℕ) (t : List U128) (k : ℕ) (r : List U128) : Prop :=
  r.length = 12 * p.length ∧ (∀ j < 12 * k, (r[j]!).val < (n + 1) * 2 ^ 113) ∧
  (∀ i < k, ∀ c < 6, ((r[12 * i + c]!).val : Fp) = ∑ b ∈ Finset.range (a + 1) with σ.set b &&& (p[i]!).owner.val = 0,
      six σ p[i]! c b * phi pointP 0 (σ.signed b) σ.me ∧
    ((r[12 * i + 6 + c]!).val : Fp) = ∑ b ∈ Finset.range (a + 1) with σ.set b &&& (p[i]!).owner.val = 0, (six σ p[i]! c b : Fp)) ∧
  ∀ j, 12 * k ≤ j → r[j]! = t[j]!
section
variable {σ : Source} {p : List Want} {a n k : ℕ} {t y : List U128}
omit X
theorem Adding.start (h : t.length = 12 * p.length) : Adding σ p a n t 0 t :=
  ⟨h, fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩
theorem Adding.stop (h : Adding σ p a n t p.length y) : Totals σ p (a + 1) (n + 1) y :=
  ⟨h.1, all_lt.2 fun j hj => h.2.1 j (h.1 ▸ hj), h.2.2.1⟩
theorem Adding.skip (ht : Totals σ p a n t) (h : Adding σ p a n t k y) (hk : k < p.length) (g : ¬ σ.set a &&& (p[k]!).owner.val = 0) :
    Adding σ p a n t (k + 1) y := by
  obtain ⟨lt, bt, qt⟩ := ht
  obtain ⟨l, b, q, o⟩ := h
  rw [all_lt] at bt
  refine ⟨l, fun j hj => ?_, fun j hj c hc => ?_, fun j hj => o j (by omega)⟩
  · by_cases d : j < 12 * k
    · exact b j d
    · rw [o j (by omega)]
      exact (bt j (by omega)).trans_le (Nat.mul_le_mul_right _ (Nat.le_succ n))
  · by_cases d : j = k
    · subst d
      have := qt _ hk c hc
      simp only [Finset.sum_filter, Finset.sum_range_succ, if_neg g, add_zero] at this ⊢
      rwa [o _ (by omega), o _ (by omega)]
    · exact q j (by omega) c hc
theorem Adding.add (ht : Totals σ p a n t) (h : Adding σ p a n t k y) (hk : k < p.length) (g : σ.set a &&& (p[k]!).owner.val = 0)
    {w : ℕ} (hw : w < 2 ^ 49) (ew : (w : Fp) = phi pointP 0 (σ.signed a) σ.me) (x : ℕ → U64) (hx : ∀ c < 6, (x c).val = six σ p[k]! c a)
    {z r : List U128} (lr : r.length = y.length) (qr : ∀ j, r[j]! = if 12 * k ≤ j ∧ j < 12 * k + 12 then z[j - 12 * k]! else y[j]!)
    (qz : ∀ c < 6, (z[c]!).val = (t[12 * k + c]!).val + (x c).val * w ∧ (z[6 + c]!).val = (t[12 * k + (6 + c)]!).val + (x c).val) :
    Adding σ p a n t (k + 1) r := by
  obtain ⟨lt, bt, qt⟩ := ht
  obtain ⟨l, b, q, o⟩ := h
  rw [all_lt] at bt
  refine ⟨by omega, fun j hj => ?_, fun j hj c hc => ?_, fun j hj => by rw [qr, if_neg (by omega), o j (by omega)]⟩
  · rw [qr]
    split
    · by_cases d : j - 12 * k < 6
      · have bw : (x (j - 12 * k)).val < 2 ^ 64 := (x _).hBounds
        have := Nat.mul_lt_mul'' bw hw
        have := bt (12 * k + (j - 12 * k)) (by omega)
        rw [(qz _ d).1]; omega
      · have bw : (x (j - 12 * k - 6)).val < 2 ^ 64 := (x _).hBounds
        have := bt (12 * k + (6 + (j - 12 * k - 6))) (by omega)
        rw [show j - 12 * k = 6 + (j - 12 * k - 6) by omega, (qz _ (by omega)).2]; omega
    · exact b j (by omega)
  · by_cases d : j = k
    · subst d
      obtain ⟨z1, z2⟩ := qz c hc
      obtain ⟨t1, t2⟩ := qt _ hk c hc
      rw [qr, qr, if_pos (by omega), if_pos (by omega), show 12 * j + c - 12 * j = c by omega,
        show 12 * j + 6 + c - 12 * j = 6 + c by omega, z1, z2, hx c hc, ← Nat.add_assoc]
      simp only [Finset.sum_filter, Finset.sum_range_succ, if_pos g] at t1 t2 ⊢
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, t1, t2, ew]
      exact ⟨rfl, rfl⟩
    · rw [qr, qr, if_neg (by omega), if_neg (by omega)]
      exact q j (by omega) c hc
end
omit X in
theorem add_p_spec (W : Words64) {σ : Source} (p : Slice Want) (hp : Placed p.val) {a n : ℕ} (hn : n ≤ 2 ^ 14) (U : U32) (hU : U.val = σ.set a)
    (weight : U64) (hw : IsP weight (phi pointP 0 (σ.signed a) σ.me)) (words : Slice U64) (hl : words.val.length = 6 * p.val.length)
    (h : ∀ i < p.val.length, ∀ c < 6, (words.val[6 * i + c]!).val = six σ p.val[i]! c a) (t : Slice U128) (ht : Totals σ p.val a n t.val)
    (without : U64) : sources.add_p σ.keys p (U, weight) words t without ⦃ r => Totals σ p.val (a + 1) (n + 1) r.val ⦄ := by
  have M := usize_max W
  have pl := hp.1
  have wp : weight.val < 2 ^ 49 := hw.1.trans (by rw [Large.P_eq]; norm_num)
  have lt := ht.1
  have bt : ∀ j < t.val.length, (t.val[j]!).val < 2 ^ 127 := fun j hj =>
    (all_lt.1 ht.2.1 j hj).trans_le ((Nat.mul_le_mul_right _ hn).trans (by norm_num))
  unfold sources.add_p sources.add_p_loop
  dsimp only
  refine index_loop _ (fun k (r : Slice U128) => Adding σ p.val a n t.val k r.val) (fun r : Slice U128 => Totals σ p.val (a + 1) (n + 1) r.val) _ _ _ (by simp) (Adding.start lt) ?_ ?_
  · rintro i it it' y hi e inv
    have hi : i.val < p.val.length := by simpa using hi
    have l := inv.1
    simp only [sources.add_p_loop.body, e, bind_tc_ok, lift]
    step with at_spec p i hi as ⟨v, hv⟩
    step with gives_spec σ.keys v U without as ⟨g, hg⟩
    rw [hU, hv] at hg
    split <;> rename_i g0
    · step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      step as ⟨i3, e3⟩
      step with window y i1 i3 12 (by omega) (by omega) as ⟨s, back, ls, qs, hback⟩
      step as ⟨i4, e4⟩
      step as ⟨i5, e5⟩
      step as ⟨i6, e6⟩
      step with window_read words i4 i6 6 (by omega) (by omega) as ⟨s1, ls1, qs1⟩
      have cw := cast128 weight
      have old : ∀ d < 12, s.val[d]! = t.val[12 * i.val + d]! := fun d hd => by rw [qs d hd, e1, inv.2.2.2 _ (by omega)]
      step with add_six_spec s s1 (UScalar.cast .U128 weight) ls ls1 (by omega) (fun d hd => old d hd ▸ bt _ (by omega)) as ⟨z, lz, qz⟩
      obtain ⟨lb, qb⟩ := hback z lz
      refine ⟨_, rfl, inv.add ht hi (hg.1 g0) wp hw.2 (s1.val[·]!) (z := z.val) (fun c hc => by rw [qs1 c hc, e4, h _ hi c hc]) lb
        (fun j => by rw [qb, e1]) fun c hc => ?_⟩
      rw [← old c (by omega), ← old _ (by omega), ← cw]
      exact qz c hc
    · exact (spec_ok _).2 ⟨_, rfl, inv.skip ht hi fun c => g0 (hg.2 c)⟩
  · intro it it' y e inv
    simp only [sources.add_p_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, Adding.stop inv⟩
omit X in
theorem fold_spec {σ : Source} {p : List Want} {a n : ℕ} (t : Slice U128) (ht : Totals σ p a n t.val) :
    sources.fold t ⦃ r => Totals σ p a 1 r.val ⦄ := by
  obtain ⟨lt, -, qt⟩ := ht
  unfold sources.fold sources.fold_loop
  refine spec_mono (Gaps.slice_loop _ (fun j (v : U128) => v.val = (t.val[j]!).val % P) t ?_ ?_) fun r ⟨l, q⟩ =>
    ⟨by omega, all_lt.2 fun j hj => ?_, fun i hi c hc => ?_⟩
  · intro i it it' y hi e ly same
    simp only [sources.fold_loop.body, e, bind_tc_ok, lift]
    step with at_spec y i (by omega) as ⟨v, hv⟩
    step with Large.reduce_long_spec v as ⟨z, hz⟩
    step as ⟨s, hs⟩
    exact ⟨UScalar.cast .U128 z, by rw [← same, ← hv, ← hz, cast128], by rw [hs]⟩
  · intro it it' y e
    simp [sources.fold_loop.body, e]
  · rw [q j (by omega)]
    exact (Nat.mod_lt _ Large.P_pos).trans (by rw [Large.P_eq]; norm_num)
  · rw [q _ (by omega), q _ (by omega), ZMod.natCast_mod, ZMod.natCast_mod]
    exact qt i hi c hc
omit X in
theorem six_spec (t : Slice U128) (h : 6 ≤ t.val.length) : sources.six t ⦃ r => ∀ c < 6, IsP r.val[c]! ((t.val[c]!).val : Fp) ⦄ := by
  unfold sources.six sources.six_loop
  refine spec_bind (fill_loop _ (fun c x => IsP x ((t.val[c]!).val : Fp)) 0#usize 6#usize _ (by simp) (by simp) ?_ ?_)
    fun r h => (spec_ok _).2 fun c hc => h.1 c (by simp) hc
  · intro i it it' y _ hi e _ _
    have hi : i.val < 6 := hi
    simp only [sources.six_loop.body, e, bind_tc_ok]
    step with at_spec t i (by omega) as ⟨v, hv⟩
    step with Large.reduce_longP v as ⟨z, hz⟩
    step as ⟨s, hs⟩
    exact ⟨z, hv ▸ hz, by rw [hs]⟩
  · intro it it' y e
    simp [sources.six_loop.body, e]
omit X in
theorem phi_six (U j : ℕ) : phi (fun j => inSix (pointP j)) 0 U j = inSix (phi pointP 0 U j) := by
  have e : ∀ s : Finset ℕ, ∀ f : ℕ → Fp, inSix (∏ u ∈ s, f u) = ∏ u ∈ s, inSix (f u) := fun s f => map_prod (AdjoinRoot.of _) f s
  rw [phi, phi, e]
  refine Finset.prod_congr rfl fun u hu => ?_
  have lt := (mem_members.1 hu).1
  have un : IsUnit ((0 : Fp) - pointP u) := by
    simpa [pointP] using Large.isUnit_sub_P (a := 0) (b := u + 1) Large.P_pos (by rw [Large.P_eq]; omega) (by omega)
  rw [Large.inSix_mul, Large.inSix_sub]
  congr 1
  refine inverse_eq ?_
  rw [← Large.inSix_zero, ← Large.inSix_sub, ← Large.inSix_mul, Ring.mul_inverse_cancel _ un, Large.inSix_one]
omit X in
theorem piece_six (σ : Source) (w : Want) (b : ℕ) :
    σ.pieceSix w.block.val b = ∑ c ∈ Finset.range 6, inSix (six σ w c b : Fp) * Large.genS ^ c := by
  rw [Source.pieceSix, sixFrom]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [getElem!_pos _ c (by simpa using hc), List.getElem_map, List.getElem_range, Source.value, ← Large.inSix_nat, ZMod.natCast_mod, six]
omit X in
theorem sixes_of {u : List (Array U64 6#usize)} {p : List Want} {y : Want → Large.Six} (l : u.length = p.length)
    (h : ∀ i < p.length, Large.IsSix u[i]! (y p[i]!)) : RedSix u ∧ elsSix u = p.map y := by
  refine ⟨fun x hx => ?_, List.ext_getElem (by simp [elsSix, l]) fun i h1 h2 => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    simpa [getElem!_pos u i hi] using (h i (by omega)).1
  · have hi : i < p.length := by simpa using h2
    have := (h i hi).2
    rw [getElem!_pos u i (by omega), getElem!_pos p i hi] at this
    simpa [elsSix] using this
omit X in
/-- The last loop of expand_under. -/
theorem sixes_spec (W : Words64) {σ : Source} (p : Slice Want) (hp : Placed p.val) {n : ℕ} (t : zeroize.Zeroizing (alloc.vec.Vec U128))
    (ht : Totals σ p.val σ.keys.sets.val.length n t.val.val) (u v : alloc.vec.Vec seed_engine.large.Six)
    (hu : u.val.length = p.val.length) (hv : v.val.length = p.val.length) :
    sources.expand_under_loop1 ⟨0#usize, p.len⟩ t u v ⦃ u' v' =>
      (RedSix u'.val ∧ elsSix u'.val = p.val.map fun w => σ.pointSix w.block.val w.owner.val) ∧
      RedSix v'.val ∧ elsSix v'.val = p.val.map fun w => σ.ownSix w.block.val w.owner.val ⦄ := by
  have M := usize_max W
  have pl := hp.1
  obtain ⟨lt, -, qt⟩ := ht
  unfold sources.expand_under_loop1
  refine index_loop _ (fun k (x : alloc.vec.Vec seed_engine.large.Six × alloc.vec.Vec seed_engine.large.Six) =>
    x.1.val.length = p.val.length ∧ x.2.val.length = p.val.length ∧ ∀ i < k,
      Large.IsSix x.1.val[i]! (σ.pointSix (p.val[i]!).block.val (p.val[i]!).owner.val) ∧
      Large.IsSix x.2.val[i]! (σ.ownSix (p.val[i]!).block.val (p.val[i]!).owner.val)) _ _ _ _ (by simp) ⟨hu, hv, by simp⟩ ?_ ?_
  · rintro i it it' ⟨y, z⟩ hi e ⟨l1, l2, q⟩
    dsimp only at l1 l2 q
    have hi : i.val < p.val.length := by simpa using hi
    simp only [sources.expand_under_loop1.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    step as ⟨i1, e1⟩
    step as ⟨s, hs, ls⟩
    step with six_spec s (by rw [hs]; simp; omega) as ⟨a, ha⟩
    step as ⟨_, back, _, hback⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨s', hs', ls'⟩
    step with six_spec s' (by rw [hs']; simp; omega) as ⟨b, hb⟩
    step as ⟨_, back', _, hback'⟩
    refine ⟨_, rfl, by simp [hback, l1], by simp [hback', l2], fun j hj => ?_⟩
    dsimp only
    rw [hback, hback', alloc.vec.Vec.set_val_eq, alloc.vec.Vec.set_val_eq, get_set _ _ _ _ (by omega), get_set _ _ _ _ (by omega)]
    split
    · subst j
      refine ⟨Large.isSix_of _ ha ?_, Large.isSix_of _ hb ?_⟩
      · rw [Source.pointSix, Source.overSix, Source.signersForm, Source.giving]
        simp only [piece_six, phi_six, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c hc => ?_
        rw [hs, List.getElem!_drop, e1, (qt _ hi c (by simpa using hc)).1, inSix, map_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun b _ => by rw [map_mul, inSix, inSix]; ring
      · rw [Source.ownSix, Source.total, Source.giving]
        simp only [piece_six]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c hc => ?_
        rw [hs', List.getElem!_drop, e3, e2, (qt _ hi c (by simpa using hc)).2, inSix, map_sum, Finset.sum_mul]
        rfl
    · exact q j (by omega)
  · rintro it it' ⟨y, z⟩ e ⟨l1, l2, q⟩
    simp only [sources.expand_under_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, sixes_of l1 fun i hi => (q i (by simpa using hi)).1, sixes_of l2 fun i hi => (q i (by simpa using hi)).2⟩

end Refine.Frazil.Sources
