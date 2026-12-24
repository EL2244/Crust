import Refine.MoulinCore.Proof.All.Known
import Refine.MoulinCore.Proof.All.Meets
open Common Common.ExpandA Moulin Moulin.Proof MoulinMajority
/-! # The witnesses -/
noncomputable section
namespace Refine.MoulinCore
open Rust hiding span_loop slice_eq array_eq usize_big
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games moulin_core Refine.Moulin Finset Refine.MoulinCore.Keccak
open Refine.Moulin.Fips (Expands)

/-- A slice of a short list. -/
def short {α : Type} (l : List α) (h : l.length < 2 ^ 16 := by simp) : Slice α := .from l (by have := Code.usize_big; omega)
@[simp] theorem short_val {α : Type} (l : List α) (h) : (short l h).val = l := Slice.from_val ..

theorem formed_met : FormedMet := fun Y => by
  obtain ⟨s, es, f, e⟩ := spec_imp_exists (shake_code 136#usize rate136 (short []))
  have a : s.sponge.at.val = 136 := congrArg (·.sponge.place) e
  obtain ⟨g, eg, fg, -⟩ := spec_imp_exists ((lanes_hold standard Y).join (short [s]) (by simp) (by simpa using ⟨f, a⟩) fun _ => rfl)
  exact ⟨_, s, short [s], g, short_val .., es, f, a, short_val .., eg, fg⟩
theorem five_drawn : five.drawn q 1 0 = 5 := by
  have p : (five.kept q 23 3 2).map (·.1) <+: (five.kept q 23 3 (wordsFor 1)).map (·.1) := (kept_prefix (by decide)).map _
  obtain ⟨l, e⟩ := p
  rw [Xof.drawn, show q.log2 + 1 = 23 by decide +kernel, show (q.log2 + 8) / 8 = 3 by decide +kernel, Xof.vals, ← e,
    show (five.kept q 23 3 2).map (·.1) = [5] by decide +kernel]
  rfl
set_option linter.constructorNameAsVariable false in
theorem draws_met : DrawsMet := by
  refine ⟨.inl (by decide +kernel), .inr (by decide +kernel), fun X => ?_⟩
  have o : Unread (hash.opened 136#usize five) five := rfl
  obtain ⟨⟨x, s'⟩, e, h⟩ := spec_imp_exists ((draws X).draw 3#usize _ _ 8380417#u64 23#u32 o.is (by decide) (by decide) (by decide))
  have ex : ∃ i < 1026, five.word (23#u32).val (3#usize).val i < (8380417#u64).val := ⟨1, by decide, by decide +kernel⟩
  rw [dif_pos ex, (Nat.find_eq_iff ex).2 ⟨⟨(by decide : 1 < 1026), by decide +kernel⟩, by decide +kernel⟩] at h
  obtain rfl : x = 5#u64 := UScalar.eq_of_val_eq (h.1.trans (by decide +kernel))
  have o' : Unread (hash.opened 136#usize fun _ => 255) fun _ => 255 := rfl
  obtain ⟨⟨y, t'⟩, e', h'⟩ := spec_imp_exists ((draws X).draw 3#usize _ _ 8380417#u64 23#u32 o'.is (by decide) (by decide) (by decide))
  rw [dif_neg (by simp [Xof.word, Xof.past, Xof.lead, Finset.sum_range_succ])] at h'
  obtain rfl : y = 8380417#u64 := h'.1
  have big := Code.usize_big
  obtain ⟨r, er, l, g, v⟩ := spec_imp_exists (draws_into_xof fqLaws (.inl (by decide +kernel)) ⟨short [hash.opened 136#usize five]⟩
    1#usize (short [0#u32]) (short [0#usize]) (short [false]) (fun _ => five) (by simp) (by simp; omega)
    (fun l hl => by obtain rfl : l = 0 := by simpa using hl
                    exact o) (by simp [FqOk]) (by simp) (by simp) (by simp))
  refine ⟨_, s', _, t', o, e, o', e', _, _, _, _, r, ?_, ?_, ?_, ?_, er, ?_⟩
  iterate 4 simp
  obtain ⟨y, ey⟩ := List.length_eq_one_iff.1 l
  have v0 := v 0 (by simp)
  have g0 := g y (by simp [ey])
  simp [ey, addedAt, five_drawn, fqOf] at v0
  rw [ey]
  refine congrArg (· :: []) (UScalar.eq_of_val_eq ?_)
  rw [← ZMod.val_cast_of_lt g0, v0]
  decide +kernel
theorem opens_met : OpensMet := by
  have big := Code.usize_big
  have nd : (numL ((short [1#u8, 2#u8, 3#u8]).val.map (·.val)) : List Fq).Nodup := by rw [short_val]; decide +kernel
  have run (x : List U32) (hx : x.length = 3) (g : ∀ a ∈ x, FqOk a) := spec_imp_exists ((sharing fqLaws).opens
    (short [1#u8, 2#u8, 3#u8]) 1#usize (short x (by omega)) 1 (by simp) nd (by rw [short_val]; exact g) (by simp [hx]) (by simp [hx]) (by simp [hx]; omega)).1
  obtain ⟨a, ea, ha⟩ := run [7#u32, 9#u32, 11#u32] rfl (by simp [FqOk, q])
  obtain ⟨b, eb, hb⟩ := run [7#u32, 9#u32, 12#u32] rfl (by simp [FqOk, q])
  simp only [short_val, Opened, OnCurve, numL, colL] at ha hb
  cases a with
  | none =>
    obtain ⟨g, hg, no⟩ := ha
    obtain rfl : g = 0 := by omega
    exact absurd ⟨fun k => if k = 0 then 5 else 2, by decide +kernel⟩ no
  | some v =>
    obtain ⟨good, len, h⟩ := ha
    obtain ⟨c, hc, hv⟩ := h 0 one_pos
    obtain ⟨y, ey⟩ := List.length_eq_one_iff.1 len
    have c0 := hc 0 (by simp)
    have c1 := hc 1 (by simp)
    have y5 := hv 0 one_pos
    simp [ey, Finset.sum_range_succ, fqOf] at c0 c1 y5
    have five : ((y.val : ℕ) : Fq) = 5 := by rw [y5]; linear_combination -2 * c0 + c1
    refine ⟨_, _, short [7#u32, 9#u32, 12#u32], v, by simp [nats], by simp [nats], by simp [nats], ?_, ea, ?_⟩
    · rw [ey, nats, List.map_singleton, ← ZMod.val_cast_of_lt (good y (by simp [ey])), five]; decide +kernel
    · cases b with
      | none => exact eb
      | some w =>
        obtain ⟨c, hc, -⟩ := hb.2.2 0 one_pos
        have c0 := hc 0 (by simp)
        have c1 := hc 1 (by simp)
        have c2 := hc 2 (by simp)
        simp [Finset.sum_range_succ, fqOf] at c0 c1 c2
        exact absurd (show (1 : Fq) = 0 by linear_combination c0 - 2 * c1 + c2) (by decide +kernel)
theorem row_met : RowMet := by
  obtain ⟨k, e, ⟨a, b, -, -, -, -, c, d, f, -⟩, -⟩ := spec_imp_exists sets.small
  refine ⟨k, e, ⟨?_, ?_⟩, f, by decide, by decide, by decide, by decide⟩
  · obtain ⟨x, y, h⟩ := List.length_eq_two.1 k.scales.property
    simp only [at2, h, List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ, Fin.val_zero, Fin.val_one] at a b
    simp [IntsAre, ints, h, a, b]
  · obtain ⟨x, y, h⟩ := List.length_eq_two.1 k.window.property
    simp only [at2, h, List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ, Fin.val_zero, Fin.val_one] at c d
    simp [nats, h, c, d]
theorem packing_met : PackingMet := by
  have big := Code.usize_big
  obtain ⟨b0, bits, hb0⟩ := spec_imp_exists fqLaws.bits_eq
  obtain rfl : b0 = 23#u32 := UScalar.eq_of_val_eq (hb0.trans (by decide +kernel))
  obtain ⟨w, ew, hw⟩ := spec_imp_exists (packing.write fqLaws _ bits (short [1#u32, 8380416#u32]) (by simp [FqOk, q]) (by simp; omega))
  replace hw : bytes w.val = [1, 0, 0, 0, 240, 63] := hw.trans (by rw [short_val]; decide +kernel)
  have lw : w.val.length = 6 := by simpa using congrArg List.length hw
  obtain ⟨r, er, g, hr⟩ := spec_imp_exists (packing.read fqLaws _ bits (by decide) w.deref (by rw [Code.deref_val, lw]; omega)).1
  have fit (b : Slice U8) := spec_imp_exists (packing.fits (short [⟨2#usize, 23#u32, 8380417#u64⟩]) b
    (by simp [Bits.Sane]; omega) (by simp [Bits.lenAll, Bits.lenOf]; omega))
  obtain ⟨a, ea, ha⟩ := fit w.deref
  obtain ⟨b, eb, hb⟩ := fit (short (List.replicate 6 255#u8))
  rw [Code.deref_val, hw] at hr ha
  rw [lw] at hr
  simp only [short_val, Bits.FitsAll, Bits.Held] at ha hb
  refine ⟨_, w, r, _, _, by simp [nats], ew, hw, er, ?_, short_val .., ha.2 (by decide +kernel) ▸ ea, by rw [short_val]; rfl,
    (Bool.eq_false_iff.2 fun h => absurd (hb.1 h) (by decide +kernel)) ▸ eb⟩
  refine List.map_injective_iff.2 (fun _ _ => UScalar.eq_of_val_eq) (?_ : r.val.map (·.val) = _)
  have := congrArg (List.map ZMod.val) hr
  rw [List.map_map, List.map_congr_left (f := ZMod.val ∘ fqLaws.val) (g := (·.val)) fun x hx => ZMod.val_cast_of_lt (g x hx)] at this
  rw [this, short_val]; decide +kernel
theorem gauss_met : GaussMet := fun X => by
  obtain ⟨law, e, h⟩ := spec_imp_exists (gaussians X).wide
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  have ws : Draw.weightsOf law = Sampler.weights 13 0 := by rw [Draw.weightsOf, h1, h2]
  generalize es : Array.repeat 4#usize (hash.opened 136#usize fun _ => 255) = s
  have u (j : ℕ) (hj : j < s.val.length) : Unread s.val[j] fun _ => 255 := by
    have m := List.getElem_mem hj
    generalize s.val[j] = y at m ⊢
    rw [← es, Array.repeat_val] at m
    exact List.eq_of_mem_replicate m
  obtain ⟨v, ev, hv⟩ := spec_imp_exists ((gaussians X).sample s law 1#usize (fun _ _ => 255) u (by omega) (by rw [ws]; decide +kernel) (by decide))
  exact ⟨law, _, v, e, by omega, by rw [ws]; decide +kernel, u, ev, hv.trans (by rw [ws]; decide +kernel)⟩
theorem picks_met : PicksMet := fun X => by
  obtain ⟨k, ek, row, -⟩ := row_met
  obtain ⟨m, -, hm⟩ := @spec_imp_exists _ _ _ ((steps standard).expand (arr 32#usize 0) expands_met.choose (by
    rw [show Rust.fixed 32 (arr 32#usize 0).val = 0 from Rust.fixed_arr 32#usize 0]; exact expands_met.choose_spec))
  obtain ⟨t, -, ht⟩ := spec_imp_exists ((picks X).table m _ _ hm)
  have rep {α : Type} (n : ℕ) (hn : n < 2 ^ 16) (a : α) : ∃ s : Slice α, s.val = List.replicate n a :=
    ⟨short _ (by rwa [List.length_replicate]), short_val ..⟩
  obtain ⟨x, ex⟩ := rep 1536 (by decide) 0#u16
  have ph : Steer.Phased x.val 0 := ⟨by rw [ex, List.length_replicate], fun j hj _ => by rw [ex, List.getElem!_replicate _ hj]; rfl⟩
  obtain ⟨o, eo, -⟩ := spec_imp_exists ((picks X).choice t _ Class.c32.row 122#i32 (arr 64#usize 0) _ 0 ht rfl rfl ph)
  have c0 : IntsAre (Array.repeat 256#usize 0#i64).val (0 : Fin 256 → ℤ) := by
    rw [IntsAre, ints, Array.repeat_val, List.map_replicate, Pi.zero_def, List.ofFn_const]; rfl
  obtain ⟨d, ed⟩ := rep 2816 (by decide) 0#u64
  have d0 : Below Moulin.P d.val (0 : Fin 2816 → Fp) := by
    rw [Below, nats, ed, List.map_replicate]; exact (List.ofFn_const ..).symm
  obtain ⟨v, ev, hv⟩ := spec_imp_exists (Refine.MoulinCore.statistic.factors .Scaled k _ _ _ 0 _ 0 row (by decide) c0 (by simp)
    (by convert c0 using 1; funext i; simp [Shared.Gauss.times]) (by convert d0 using 1; funext i; simp [slot, Proof.ntt]))
  exact ⟨t, _, _, _, o, k, _, _, v, ht, ph, eo, ek, c0, d0, ev, by
    rw [← List.length_map (·.val), show v.val.map (·.val) = _ from hv, List.length_ofFn]⟩
/-- Bytes whose challenge has weight 49 and passes the filter, and this challenge. -/
def sparse : List ℕ := [211, 0, 229, 68, 20, 47, 89, 39, 61, 88, 185, 255, 228, 5, 20, 151, 79, 181, 142, 113, 74, 132, 112, 53, 22, 214, 129, 190, 208, 163, 47, 62, 172, 168, 135, 95, 146, 157, 67, 186, 230, 200, 133, 19, 138, 24, 87, 21, 14, 149, 152, 180, 201, 231, 143, 104, 174, 142, 43]
def sparseC : List ℤ := [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, -1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 1, 0, 1, 0, 0, -1, 0, 0, 0, 1, 1, 0, 0, -1, 0, 0, 1, 0, 1, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]
theorem sparse_ball : sampleInBall (fun i => Fin.ofNat 256 (sparse.getD i.val 0)) = fun k => sparseC.getD k.val 0 := by
  have : ∀ k : Fin 256, sampleInBall (fun i => Fin.ofNat 256 (sparse.getD i.val 0)) k = sparseC.getD k.val 0 := by decide +kernel
  exact funext this
theorem picked_of (X : moulin_core.Ext) (c₀ : Fin 256 → ℤ) (ball : ∀ y, sampleInBall (X.H y) = c₀) (pass : Proof.Filter c₀)
    (weight : (List.ofFn c₀).countP (· ≠ 0) = 49) : PickedMet := by
  obtain ⟨t, A, mu, x, -, -, -, -, -, ht, ph, -⟩ := picks_met standard
  obtain ⟨o, eo, ho⟩ := spec_imp_exists ((picks X).choice t _ Class.c32.row 122#i32 mu _ 0 ht rfl rfl ph)
  have c (j) : Steer.chalAt Class.c32.row X.H A (bytes mu.val) 0 j = c₀ := ball _
  rw [Steer.steerOf, show first _ = some 0 by rw [first, List.finRange_succ, List.find?_cons_of_pos (by rw [c]; exact decide_eq_true pass)],
    Option.map_some, c] at ho
  cases ho with | some h =>
  exact ⟨X, t, A, mu, x, _, ht, ph, eo, by rw [show ints _ = List.ofFn c₀ from h.2.2.2.1]; exact weight⟩
theorem sparse_pass : Proof.Filter fun k => sparseC.getD k.val 0 := by unfold Proof.Filter; decide +kernel
theorem picked_met : PickedMet :=
  picked_of { standard with shake256 := fun _ i => Fin.ofNat 256 (sparse.getD i 0) } _
    (fun _ => (congrArg sampleInBall (funext fun _ => rfl)).trans sparse_ball) sparse_pass (by decide +kernel)

section
open Refine.Moulin.Code
theorem decodes_some {P y r p} (h : Decodes P y r) (hp : ShortParts p) (e : encode p = y) (c : P p) : ∃ v, r = some v ∧ Parts y v.val p := by
  cases r with
  | none => exact absurd e (h p hp c)
  | some v => obtain ⟨p', a, b, -, d⟩ := h; exact ⟨v, rfl, encode_inj b hp (d.trans e.symm) ▸ a⟩
theorem decodes_none {P y r p} (h : Decodes P y r) (hp : ShortParts p) (e : encode p = y) (c : ¬ P p) : r = none := by
  cases r with
  | none => rfl
  | some v => obtain ⟨p', -, b, c', d⟩ := h; exact absurd (encode_inj b hp (d.trans e.symm) ▸ c') c
theorem not_least (p : List Bytes) (hp : ShortParts p) : encode p ≠ [2, 0, 8, 7] := fun e => by
  cases p with
  | nil => cases e
  | cons s p =>
    have d := digits_le (x := 8 * s.length) (by have := (short_cons.1 hp).1; omega)
    have k := highFirst_digits (8 * s.length)
    rw [encode_cons, one, leftEncode_cons, List.cons_append, List.cons_append, List.cons.injEq, List.append_assoc] at e
    have two : Code.digits (8 * s.length) = 2 := by have := congrArg Fin.val e.1; simp only [Fin.val_ofNat] at this; omega
    rw [(List.append_inj (s₂ := [0, 8]) (t₂ := [7]) e.2 (by simp [two])).1] at k
    rw [← k] at two
    exact absurd two (by decide)
theorem spans_met : SpansMet := by
  have hp : ShortParts [[7], []] := by simp [ShortParts]
  have e : encode [[7], []] = bytes (short [1#u8, 8#u8, 7#u8, 1#u8, 0#u8]).val := by rw [short_val]; decide +kernel
  have big := usize_big
  have yes {f : Result _} {P} (h : f ⦃ r => Decodes P (bytes (short [1#u8, 8#u8, 7#u8, 1#u8, 0#u8]).val) r ⦄) (c : P [[7], []]) :
      ∃ v, f = ok (some v) ∧ Parts (bytes (short [1#u8, 8#u8, 7#u8, 1#u8, 0#u8]).val) v.val [[7], []] := by
    obtain ⟨r, er, h⟩ := spec_imp_exists h
    obtain ⟨v, rfl, h'⟩ := decodes_some h hp e c
    exact ⟨v, er, h'⟩
  have no {f : Result _} {P} (h : f ⦃ r => Decodes P (bytes (short [1#u8, 8#u8, 7#u8, 1#u8, 0#u8]).val) r ⦄) (c : ¬ P [[7], []]) :
      f = ok none := by
    obtain ⟨r, er, h⟩ := spec_imp_exists h
    rw [er, decodes_none h hp e c]
  refine ⟨short [1#u8, 8#u8, 7#u8, 1#u8, 0#u8], short [2#u8, 0#u8, 8#u8, 7#u8], short [1#usize, 0#usize], short [0#usize, 1#usize],
    by rw [short_val]; rfl, by rw [short_val]; rfl, by rw [short_val]; rfl, by rw [short_val]; rfl, ?_, ?_⟩ <;> simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  · exact ⟨yes (spans_spec _ _) rfl, yes (spans_most_spec _ _) (by decide),
      yes (spans_as_spec _ _ (by simp [nats]) (by rw [short_val]; exact (show Code.total [1, 0] = 5 by decide +kernel).le.trans (by omega)))
        (by rw [short_val]; rfl)⟩
  · refine ⟨no (spans_spec _ _) (by decide), no (spans_most_spec _ _) (by decide),
      no (spans_as_spec _ _ (by simp [nats]) (by rw [short_val]; exact (show Code.total [0, 1] = 5 by decide +kernel).le.trans (by omega)))
        (by rw [short_val]; decide), ?_⟩
    obtain ⟨r, er, h⟩ := spec_imp_exists (spans_most_spec (short [2#u8, 0#u8, 8#u8, 7#u8]) 3#usize)
    cases r with
    | none => exact er
    | some v => obtain ⟨p, -, b, -, d⟩ := h; rw [short_val] at d; exact absurd d (not_least p b)
end
open Refine.Moulin.Fips
theorem accepts_zero (pk : PK) (mu : Bytes) (ct : Bytes) (h : Vec 6 Bool) :
    Moulin.Fips.Accepts (fun _ => 0) pk mu ⟨ct, 0, h⟩ ↔ ct = take 48 0 :=
  and_iff_right (by
    show size (centred 0) < _
    rw [size, Finset.sup_lt_iff (by decide)]
    intro i _
    simp [centred])
/-- Words for values mod 16. -/
theorem exists_words (v : Vec 6 (ZMod 16)) : ∃ w : Slice I64, IntsAre w.val fun i => (v i).val :=
  ⟨short (List.ofFn fun i => ⟨BitVec.ofNat 64 (v i).val⟩) (by rw [List.length_ofFn]; decide), by
    rw [short_val, IntsAre, ints, List.map_ofFn]
    refine congrArg _ (funext fun i => ?_)
    have := (v i).val_lt
    show (BitVec.ofNat 64 (v i).val).toInt = _
    rw [BitVec.toInt_eq_toNat_of_lt (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]⟩

theorem signs_met : SignsMet := by
  let X : moulin_core.Ext := ⟨0, 0, 0, 0, 0⟩
  have hH : X.H = fun _ => 0 := rfl
  have hA : Expands X (Rust.fixed 32 (arr 32#usize 0).val) fun _ _ => Rust.Ntt.intt (rej 0) := fun r s =>
    ⟨0, fun _ => rfl, by decide +kernel, (Rust.Ntt.ntt_intt _).symm⟩
  generalize (fun _ _ => Rust.Ntt.intt (rej 0) : Mat) = A at hA
  obtain ⟨m, em, hm⟩ := spec_imp_exists (expand_spec (arr 32#usize 0) hA)
  obtain ⟨t, ht⟩ : ∃ t : alloc.vec.Vec U32, Below q t.val (0 : Vec 6 Fq) :=
    ⟨⟨short (List.replicate 1536 0#u32) (by rw [List.length_replicate]; decide)⟩, by
      rw [Code.vec_mk_val, short_val, Below, nats, List.map_replicate]
      exact (List.ofFn_const (6 * 256) 0).symm⟩
  obtain ⟨k, ek, hk⟩ := spec_imp_exists (Moulin.Fips.new_spec hm ht)
  obtain ⟨z, hz⟩ : ∃ z : Slice I64, IntsAre z.val (0 : Vec 5 ℤ) :=
    ⟨short (List.replicate 1280 0#i64) (by rw [List.length_replicate]; decide), by
      rw [short_val, IntsAre, ints, List.map_replicate]
      exact (List.ofFn_const (5 * 256) 0).symm⟩
  have mz : modq (0 : Vec 5 ℤ) = 0 := funext fun _ => Int.cast_zero
  let pk : PK := ⟨Rust.fixed 32 (arr 32#usize 0).val, A, high 0⟩
  let v : Vec 6 (ZMod 16) := fun i => useHint false (nearOf X.H pk (take 48 0) 0 i) + if i = 0 then 1 else 0
  obtain ⟨w1, h1⟩ := exists_words v
  have c0 : bytes (arr 48#usize 0).val = take 48 0 := by rw [bytes_arr]; decide +kernel
  have c1 : bytes (arr 48#usize 1).val ≠ take 48 0 := by rw [bytes_arr]; decide +kernel
  have l1 : (bytes (arr 48#usize 1).val).length = 48 := by rw [bytes_arr, List.length_ofFn]; rfl
  have cz (i) : -524288 < centred (0 : Vec 5 Fq) i ∧ centred (0 : Vec 5 Fq) i ≤ 524288 := by simp [centred]
  have hs : hintedSig X.H pk (take 48 0) 0 v = ⟨take 48 0, 0, fun i => decide (i = 0)⟩ := by
    rw [hintedSig]
    refine congrArg _ (funext fun i => decide_eq_decide.2 ?_)
    simp only [v, ne_eq, left_eq_add]
    split <;> simp [*]
    decide
  have one : #{i : Fin (6 * 256) | decide (i = 0) = true} = 1 := by simp [filter_eq']
  obtain ⟨r, er, hr⟩ := spec_imp_exists (signature_spec hk (arr 64#usize 0) (arr 48#usize 0) hz (fun _ => by simp) h1)
  obtain ⟨r', er', hr'⟩ := spec_imp_exists (signature_spec hk (arr 64#usize 0) (arr 48#usize 1) hz (fun _ => by simp) h1)
  dsimp only at hr hr'
  rw [c0, mz, hs, if_pos ⟨one.le.trans (by decide), (accepts_zero ..).2 rfl⟩] at hr
  rw [mz, if_neg fun a => c1 ((accepts_zero ..).1 a.2), Option.map_eq_none_iff] at hr'
  obtain ⟨sig, rfl, es⟩ := Option.map_eq_some_iff.1 hr
  have good : sigOf (bytes sig.val) = some ⟨take 48 0, 0, fun i => decide (i = 0)⟩ := by
    rw [es]
    exact sigOf_sigEncode (s := ⟨take 48 0, 0, _⟩) (take_length 48 (by decide) 0) cz (one.le.trans (by decide))
  let s : Sig := ⟨bytes (arr 48#usize 1).val, 0, fun _ => false⟩
  have back : sigOf (sigEncode s) = some s := sigOf_sigEncode l1 cz (by simp [s])
  obtain ⟨bad, eb⟩ : ∃ b : Slice U8, bytes b.val = sigEncode s :=
    ⟨short (unbytes (sigEncode s)) (by rw [unbytes_length, sigEncode_length l1]; decide), by rw [short_val, bytes_unbytes]⟩
  refine ⟨X, _, m, t, k, A, 0, _, _, _, z, w1, 0, v, sig, bad, hA, em, ek, hk, hz, fun _ => by simp, h1, er, ⟨_, good, one⟩,
    hr' ▸ er', by rw [eb, back]; rfl, fun M => ⟨?_, ?_⟩⟩
  · obtain ⟨b, e, hb⟩ := spec_imp_exists (verifies_spec hk M sig.deref)
    rw [e, hb.2 ⟨_, by rw [Code.deref_val]; exact good, (accepts_zero ..).2 rfl⟩]
  · obtain ⟨b, e, hb⟩ := spec_imp_exists (verifies_spec hk M bad)
    rw [e, Bool.eq_false_iff.2 (show b ≠ true from fun a => ?_)]
    obtain ⟨s', m', a'⟩ := hb.1 a
    rw [eb, back, Option.mem_def, Option.some.injEq] at m'
    exact c1 ((accepts_zero ..).1 (m' ▸ a' :))
theorem all_met : Met := ⟨formed_met, ⟨answers, expands_met⟩, draws_met, spans_met, opens_met, row_met, packing_met, gauss_met, ⟨picks_met, picked_met⟩, signs_met⟩
end Refine.MoulinCore
