import Refine.OutsideTables.Proof.Sums.Base
import Refine.SeedEngine.Proof.Wire
/-! # The single parts of a message, and their lengths -/
noncomputable section
namespace Refine.OutsideTables.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Refine.SeedEngine.Proof Classical
open outside_tables.profile (Profile)
open outside_tables.forms (Both)
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Refine.SeedEngine.Large
open Refine.Frazil (signed residues IsPick deg slotK)
open outside_tables.order (Order)
open seed_engine (Abort)

theorem contains_spec (s : Slice Usize) (a : Usize) : core.slice.Slice.contains core.cmp.PartialEqUsize s a ⦃ b => (b = true ↔ a.val ∈ nats s.val) ⦄ := by
  rw [contains_eq _ (fun x y => by simp [core.cmp.impls.PartialEqUsize.eq]), spec_ok]
  simp only [decide_eq_true_eq]
  exact ⟨fun h => List.mem_map.2 ⟨a, h, rfl⟩, fun h => by obtain ⟨x, hx, e⟩ := List.mem_map.1 h; rwa [← UScalar.eq_of_val_eq e]⟩
theorem flag_val {b : Bool} {a O} (h : b = true ↔ a ∈ O) : (UScalar.cast_fromBool .Usize b).val = ifIn a O 1 := by
  unfold ifIn
  cases b
  · rw [if_neg (by simpa using h)]; rfl
  · rw [if_pos (h.1 rfl)]; simp
theorem ifIn_mul (a O n) : ifIn a O 1 * n = ifIn a O n := by unfold ifIn; split <;> simp
theorem ifIn_le (a O n) : ifIn a O n ≤ n := by unfold ifIn; split <;> simp
theorem narrow_place : Array.index_usize frazil.profile.PLACES 1#usize ⦃ r => r.val = 1536 ⦄ :=
  Frazil.Proof.places_spec 1#usize (by simp)
theorem branch_ok {T : Type} (x : T) : core.result.Result.Insts.CoreOpsTry.branch (E := Abort) (.Ok x) = ok (.Continue x) := rfl
theorem branch_err {T : Type} (e : Abort) : core.result.Result.Insts.CoreOpsTry.branch (T := T) (.Err e) = ok (.Break (.Err e)) := rfl
/-- An empty part adds nothing, and any other comes from a sender. -/
theorem part_cases {S R : Type} [AddMonoid R] {rel : S → R → Prop} {v : R} {x : S} {o : Option R} {a O n} (b : Slice U8) (hb : b.val.length = ifIn a O n)
    (hn : 0 < n) (hx : rel x v) {f : Result (core.result.Result Unit Abort × S)} (hf : a ∈ O → b.val.length = n → f ⦃ r y => Added rel v o r y ⦄) :
    (do let e ← core.slice.Slice.is_empty b; if e then ok (.Ok (), x) else f) ⦃ r y => Added rel v (opt a O o) r y ⦄ := by
  unfold ifIn at hb
  step as ⟨e, he⟩
  replace he : e = true ↔ b.val.length = 0 := by simpa using he
  unfold opt
  split <;> rename_i c
  · have : a ∉ O := fun m => by rw [if_pos m] at hb; have := he.1 c; omega
    rw [if_neg this]
    exact (spec_ok _).2 (.inl ⟨0, rfl, rfl, by rwa [add_zero]⟩)
  · have : a ∈ O := by by_contra m; rw [if_neg m] at hb; exact c (he.2 hb)
    rw [if_pos this] at hb ⊢
    exact hf this hb
theorem isQ_one' : IsQ 1#u32 1 := Residue.isQ_one
theorem refused {S R : Type} [Add R] {rel : S → R → Prop} {v : R} {β : Type} {o : Option β} {f : β → R} (x : S) (h : o = none) :
    (ok (.Err Abort.Malformed, x) : Result (core.result.Result Unit Abort × S)) ⦃ r y => Added rel v (o.map f) r y ⦄ :=
  (spec_ok _).2 (.inr ⟨by rw [h]; rfl, rfl⟩)
/-- The words hold the sums of digits. -/
def HoldsDigits (x : Slice U32) (J : ℕ → ℕ) : Prop := Holds (m := q) 1536 x.val fun i => J i

variable (W : Words64)
include W
theorem add_digits_spec (b : Slice U8) (bits : Usize) (t : Slice U32) {a O J} (h1 : 0 < bits.val) (h2 : bits.val ≤ 13) (hb : b.val.length = ifIn a O (192 * bits.val))
    (ht : HoldsDigits t J) : hand.add_digits b bits t ⦃ r y =>
      Added HoldsDigits J (opt a O ((unpack bits.val 1536 (bytes b.val)).map fun l (i : ℕ) => l[i]!)) r y ⦄ := by
  refine part_cases b hb (by omega) ht fun _ _ => spec_bind narrow_place fun n en => ?_
  refine spec_bind (take_values_spec W b n bits (by omega) (by omega)) fun r hr => ?_
  rw [en] at hr
  rcases Take.cases hr with ⟨rfl, u⟩ | ⟨r, y, rfl, u, hy⟩ <;> simp only [branch_ok, branch_err, bind_tc_ok, Take.passed_on]
  · exact refused _ u
  obtain ⟨-, ly, lt, -⟩ := Batch.Proof.Codes.unpack_some u
  have small : ∀ x ∈ y, x < q := fun x hx => (lt x hx).trans_le ((Nat.pow_le_pow_right two_pos h2).trans (by decide))
  refine spec_bind (scaled_spec _ _ t (by rw [deref_val]; exact holds_cast hy ly small) isQ_one' ht) fun z hz => (spec_ok _).2 (.inl ⟨_, by rw [u]; rfl, rfl, ?_⟩)
  exact Holds.congr hz fun i _ => by simp [cast]
theorem add_long_spec (b : Slice U8) (t : Slice U32) {a O} {v : ℕ → Fq} (hb : b.val.length = ifIn a O 3680) (ht : Holds 1280 t.val v) :
    hand.add_long b t ⦃ r y => Added (fun (x : Slice U32) v => Holds 1280 x.val v) v (opt a O ((unpackQ 1280 (bytes b.val)).map cast)) r y ⦄ := by
  refine part_cases (rel := fun (x : Slice U32) v => Holds 1280 x.val v) (x := t) b hb (by omega) ht fun _ _ => spec_bind long_place fun n en => ?_
  refine spec_bind (take_residues_spec W b n (by omega)) fun r hr => ?_
  rw [en] at hr
  rcases Take.cases hr with ⟨rfl, u⟩ | ⟨r, y, rfl, u, hy⟩ <;> simp only [branch_ok, branch_err, bind_tc_ok, Take.passed_on]
  · exact refused _ u
  obtain ⟨-, ly, lt, -⟩ := Batch.Proof.Codes.unpackQ_some u
  refine spec_bind (scaled_spec _ _ t (by rw [deref_val]; exact holds_cast hy ly lt) isQ_one' ht) fun z hz => (spec_ok _).2 (.inl ⟨_, by rw [u]; rfl, rfl, ?_⟩)
  exact Holds.congr hz fun i _ => by simp
theorem add_wraps_spec (b : Slice U8) (c : Usize) (t : Both) {a O v} (h1 : 0 < c.val) (h2 : c.val < 2 ^ 32) (hb : b.val.length = ifIn a O (32 * c.val))
    (ht : Has (0, c.val) t v) : hand.add_wraps b c t ⦃ r y => Added (Has (0, c.val)) v (opt a O (readVals (0, c.val) (bytes b.val))) r y ⦄ := by
  refine part_cases b hb (by omega) ht fun _ _ => spec_bind (take_at W (by simp) h2 b _ (isLens_make 0#usize c)) fun r hr => ?_
  rcases Take.cases hr with ⟨rfl, u⟩ | ⟨r, y, rfl, u, hy⟩ <;> simp only [branch_ok, branch_err, bind_tc_ok, Take.passed_on]
  · exact (spec_ok _).2 (.inr ⟨u, rfl⟩)
  refine spec_bind (add_same ht hy (w := 1) ⟨isP_one, elK_one⟩) fun z hz => (spec_ok _).2 (.inl ⟨_, u, rfl, ?_⟩)
  rwa [show scalar ((1 : Vals).1 0) ((1 : Vals).2 0) = 1 from rfl, mul_one] at hz
variable {p : Profile} (h : Row p)
include h
theorem add_rows_spec (O : Slice Usize) (a : Usize) (b : Slice U8) (w : Usize) (t : Slice U64) {v : ℕ → Fp} (hO : ∀ l ∈ nats O.val, l < p.m.val)
    (hw : w.val = 1 ∨ w.val = 4) (hb : b.val.length = ifIn a.val (nats O.val) (valLen (w.val * rows p, 0))) (ht : Holds (256 * w.val) t.val v) :
    hand.add_rows p (O, a) b w t ⦃ r y => Added (fun (x : Slice U64) v => Holds (256 * w.val) x.val v) v (opt a.val (nats O.val)
      ((unpackP (w.val * rows p) (bytes b.val)).map fun l => spread p (nats O.val) a.val w.val (cast l))) r y ⦄ := by
  have few := rows_le h; have M := umax W
  have small : 0 < w.val * rows p ∧ w.val * rows p ≤ 1024 := by rcases hw with e | e <;> rw [e] <;> omega
  refine part_cases (rel := fun (x : Slice U64) v => Holds (256 * w.val) x.val v) (x := t) b hb (by unfold valLen; omega) ht fun m _ => spec_bind (rows_spec W h) fun n en => ?_
  step as ⟨k, ek⟩
  rw [en] at ek
  refine spec_bind (takeP_spec W b k (by omega)) fun r hr => ?_
  rw [ek] at hr
  rcases Take.cases hr with ⟨rfl, u⟩ | ⟨r, y, rfl, u, hy⟩ <;> simp only [branch_ok, branch_err, bind_tc_ok, Take.passed_on]
  · exact refused _ u
  exact spec_bind (spread_spec W h O a _ w t hO (hO _ m) hw (by rw [deref_val]; exact holds_cast hy (unpackP_length u) (unpackP_lt u)) ht)
    fun z hz => (spec_ok _).2 (.inl ⟨_, by rw [u]; rfl, rfl, hz⟩)
/-- A row for side 0 or 1 of the kits of a bundle. -/
theorem add_kits_spec (O : Slice Usize) (a : Usize) (b : Slice U8) (side : Usize) (lens) (kits : Slice (Array Both 2#usize)) {v : ℕ → Vals × Vals}
    (hO : ∀ l ∈ nats O.val, l < p.m.val) (hs : side.val < 2) (l : Lens) (el : l = if side.val = 0 then wireLens p else productLens p) (hl : IsLens lens l)
    (hb : b.val.length = ifIn a.val (nats O.val) (valLen l)) (hk : Each (HasKit p) (slots p) kits.val v) :
    hand.add_kits p (O, a) b (side, lens) kits ⦃ r y => Added (fun (x : Slice (Array Both 2#usize)) v => Each (HasKit p) (slots p) x.val v) v
      (opt a.val (nats O.val) ((readVals l (bytes b.val)).map fun x s => let t := x * weightAt p (nats O.val) a.val s
        if side.val = 0 then (t, 0) else (0, t))) r y ⦄ := by
  have z := sizes h
  have big : l.1 < 2 ^ 32 ∧ l.2 < 2 ^ 32 ∧ 0 < l.2 := by rw [el]; split <;> simp only [wireLens, productLens] <;> omega
  refine part_cases (rel := fun (x : Slice (Array Both 2#usize)) v => Each (HasKit p) (slots p) x.val v) (x := kits) b hb (by unfold valLen; omega) hk
    fun m _ => spec_bind (take_at W big.1 big.2.1 b _ hl) fun r hr => ?_
  rcases Take.cases hr with ⟨rfl, u⟩ | ⟨r, y, rfl, u, hy⟩ <;> simp only [branch_ok, branch_err, bind_tc_ok, Take.passed_on]
  · exact refused _ u
  unfold hand.add_kits_loop
  refine spec_bind (write_loop (ρ := HasKit p) (fun z : Slice (Array Both 2#usize) => z.val) (fun _ _ => True) 0 v
    (v + fun s => let t := y * weightAt p (nats O.val) a.val s; if side.val = 0 then (t, 0) else (0, t)) _
    (fun z : Slice (Array Both 2#usize) => Each (HasKit p) (slots p) z.val
      (v + fun s => let t := y * weightAt p (nats O.val) a.val s; if side.val = 0 then (t, 0) else (0, t))) _ _ (by simp [hk.1]) hk trivial ?_ ?_)
    fun z hz => (spec_ok _).2 (.inl ⟨_, by rw [u]; rfl, rfl, hz⟩)
  · rintro s it it' z hi hb en - lz ⟨k0, k1, ek, h0, h1⟩
    simp only [Nat.zero_add] at hi ek h0 h1 ⊢
    simp only [hand.add_kits_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (Slice.index_mut_usize_spec z s hi) ?_
    rintro ⟨kit, back⟩ ⟨ekit, rfl⟩
    refine spec_bind (Array.index_mut_usize_spec kit side (by simpa using hs)) ?_
    rintro ⟨x, back⟩ ⟨ex, rfl⟩
    rw [← ekit] at ek
    refine spec_bind (set_spec W h O fun l hl => by have := hO l hl; omega) fun U hU => ?_
    refine spec_bind (weight_at W h U a s (hO _ m) (by omega) hU hO) fun c hc => ?_
    rcases (by omega : side.val = 0 ∨ side.val = 1) with e | e
    · simp only [e, ek, List.getElem_cons_zero, if_true] at ex el ⊢
      subst el ex
      refine spec_bind (add_same h0 hy hc) fun x' hx => (spec_ok _).2 ⟨_, kit.set side x', rfl, by simp, ⟨x', k1, by simp [ek, e], hx, by simpa using h1⟩, trivial⟩
    · simp only [e, ek, List.getElem_cons_succ, List.getElem_cons_zero, one_ne_zero, if_false] at ex el ⊢
      subst el ex
      refine spec_bind (add_same h1 hy hc) fun x' hx => (spec_ok _).2 ⟨_, kit.set side x', rfl, by simp, ⟨k0, x', by simp [ek, e], by simpa using h0, hx⟩, trivial⟩
  · rintro it it' z en - hz
    simp only [hand.add_kits_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, patch_all (by simpa [hk.1] using hz)⟩

theorem sizes_spec (o : Order) (y a : Usize) (ht : o.turn.val < 2 ^ 32) (hy : y.val < 2 ^ 32) :
    hand.sizes p o.turn y a ⦃ r => nats r.val = attemptLens p o a.val y.val ++ bundleLens p o a.val y.val ⦄ := by
  have z := sizes h; have few := rows_le h; have M := umax W
  obtain ⟨m0, m1, em⟩ : ∃ x y, p.makers.val = [x, y] := by
    have := p.makers.property
    match h : p.makers.val, this with
    | [x, y], _ => exact ⟨x, y, rfl⟩
  have e0 : makers p 0 = m0.val := by simp [makers, em, nats]
  unfold hand.sizes
  refine spec_bind (makers_spec W h _ y ht hy) fun A hA => spec_bind (senders_spec W h _ y ht hy) fun B hB => ?_
  have lA : A.val.length = makers p 1 := by simpa [makersOf] using congrArg List.length hA
  refine spec_bind (contains_spec _ a) fun b0 h0 => ?_
  simp only [lift, bind_tc_ok]
  refine spec_bind (contains_spec _ a) fun b1 h1 => ?_
  step as ⟨i, ei⟩
  simp only [em, List.getElem_cons_zero] at ei
  subst ei
  step as ⟨s2, e2, _⟩
  refine spec_bind (contains_spec _ a) fun b2 h2 => spec_bind (keepers_spec W h) fun n en => ?_
  step as ⟨s3, e3, _⟩
  refine spec_bind (contains_spec _ a) fun b3 h3 => ?_
  rw [deref_val, hB] at h0; rw [deref_val, hA] at h1
  rw [show nats s2.val = makersOf p 0 o.turn.val y.val by
    rw [makersOf, ← arc_take _ (c := makers p 1) (by omega), e2, ← makersOf, ← hA, e0]; simp [List.slice, nats]] at h2
  rw [show nats s3.val = keepersOf p o.turn.val y.val by
    rw [keepersOf, ← arc_take _ (c := makers p 1) (by omega), e3, ← makersOf, ← hA, ← en]; simp [List.slice, nats]] at h3
  have f0 := flag_val h0; have f1 := flag_val h1; have f2 := flag_val h2; have f3 := flag_val h3
  have l0 := f0 ▸ ifIn_le _ _ 1; have l1 := f1 ▸ ifIn_le _ _ 1; have l2 := f2 ▸ ifIn_le _ _ 1; have l3 := f3 ▸ ifIn_le _ _ 1
  have times (x n : Usize) (hx : x.val ≤ 1) : x * n ⦃ (r : Usize) => r.val = x.val * n.val ⦄ :=
    Usize.mul_spec (by have := n.hBounds; have := Nat.mul_le_mul_right n.val hx; scalar_tac)
  step as ⟨c1, g1⟩
  refine spec_bind narrow_place fun k ek => spec_bind (SeedEngine.Proof.bytes_spec W k _ (by omega) (by omega)) fun d ed => ?_
  refine spec_bind (times _ d (by rw [g1]; exact l1)) fun r0 q0 => ?_
  step as ⟨c2, g2⟩
  refine spec_bind (times _ _ (by rw [g2]; exact l2)) fun r1 q1 => spec_bind (rows_spec W h) fun t et => ?_
  refine spec_bind (bytes_at W (l := (t.val, 0)) (by omega) (by simp) _ (isLens_make ..)) fun d2 ed2 => spec_bind (times _ _ l0) fun r2 q2 => ?_
  refine spec_bind (rows_spec W h) fun t' et' => ?_
  refine spec_bind (Usize.mul_spec (by simp; omega)) fun t4 et4 => ?_
  replace et4 : t4.val = 4 * t'.val := et4
  refine spec_bind (bytes_at W (l := (t4.val, 0)) (by omega) (by simp) _ (isLens_make ..)) fun r3 q3 => ?_
  step as ⟨c3, g3⟩
  refine spec_bind (times _ _ (by rw [g3]; exact l3)) fun r4 q4 => spec_bind (keepers_spec W h) fun n' en' => ?_
  have g3' : (UScalar.cast_fromBool .Usize c3).val = ifIn a.val (keepersOf p o.turn.val y.val) 1 := by rw [g3]; exact f3
  have : r4.val ≤ 64 := by rw [q4, g3', ifIn_mul]; exact ifIn_le ..
  have := Nat.mul_le_mul this (show n'.val ≤ 9 by omega)
  refine spec_bind (Usize.mul_spec (by omega)) fun r5 q5 => ?_
  refine spec_bind (wires_spec W h) fun w hw => spec_bind (bytes_at W (by simp only [wireLens]; omega) (by simp only [wireLens]; omega) _ hw) fun d5 ed5 => ?_
  refine spec_bind (times _ _ l0) fun r6 q6 => spec_bind (products_spec W h) fun w' hw' => ?_
  refine spec_bind (bytes_at W (by simp only [productLens]; omega) (by simp only [productLens]; omega) _ hw') fun r7 q7 => (spec_ok _).2 ?_
  have g1' : (UScalar.cast_fromBool .Usize c1).val = ifIn a.val (makersOf p 1 o.turn.val y.val) 1 := by rw [g1]; exact f1
  have g2' : (UScalar.cast_fromBool .Usize c2).val = ifIn a.val (makersOf p 0 o.turn.val y.val) 1 := by rw [g2]; exact f2
  show [r0.val, r1.val, r2.val, r3.val, r5.val, r6.val, r7.val] = _
  rw [q0, q1, q2, q3, q5, q4, q6, q7, g1', g2', g3', f0, ed, ed2, ed5, et4, et, et', en', ek, mul_assoc,
    show (1536 * p.digits.val + 7) / 8 = 192 * p.digits.val by omega]
  simp only [ifIn_mul]; rfl

end Refine.OutsideTables.Proof
