import Refine.GraupelKeygen.Proof.Projection
import Refine.GraupelKeygen.Proof.Rows
import Refine.GraupelKeygen.Proof.Upload
import Refine.Graupel.Proof.Residues
import Refine.Graupel.Proof.Offsets
/-! # src/claims.rs: residues, sums and copies -/
noncomputable section
namespace Refine.GraupelKeygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust graupel_keygen Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open _root_.Graupel (ZQ RQ chainPrimes)
open _root_.Graupel.Keygen.Checks (prime primeQ digit)
open Refine.GraupelFhe (Limbs IsRing)
variable [X : graupel_keygen.Ext] {U : Outside}
namespace Weigh

omit X
/-- The words l are the first n values of f. -/
def WordsAre {ty : UScalarTy} (l : List (UScalar ty)) (n : ℕ) (f : ℕ → ℕ) : Prop := l.length = n ∧ ∀ i < n, l[i]!.val = f i
theorem wordsAre_iff {ty : UScalarTy} {l : List (UScalar ty)} {n f} : nats l = upTo n f ↔ WordsAre l n f := by
  constructor
  · intro h
    have hl : l.length = n := by simpa using congrArg List.length h
    refine ⟨hl, fun i hi => ?_⟩
    have := congrArg (·[i]?) h
    simp only [nats, upTo, List.getElem?_map, List.getElem?_range hi, List.getElem?_eq_getElem (hl ▸ hi)] at this
    rw [getElem!_pos l i (hl ▸ hi)]
    simpa using this
  · rintro ⟨hl, h⟩
    refine List.ext_getElem (by simp [hl]) fun i h1 h2 => ?_
    have hi : i < n := by simpa using h2
    rw [upTo_getElem, ← h i hi, getElem!_pos l i (hl ▸ hi)]
    simp [nats]
theorem WordsAre.get {ty : UScalarTy} {l : List (UScalar ty)} {n f} (h : WordsAre l n f) {i} (hi : i < l.length) : l[i].val = f i := by
  rw [← h.2 i (h.1 ▸ hi), getElem!_pos l i hi]
theorem WordsAre.push {ty : UScalarTy} {l : List (UScalar ty)} {n f} (h : WordsAre l n f) {x : UScalar ty} (hx : x.val = f n) :
    WordsAre (l ++ [x]) (n + 1) f := by
  rw [← wordsAre_iff] at *
  rw [nats_append, h, upTo_succ, ← hx]; rfl
theorem WordsAre.congr {ty : UScalarTy} {l : List (UScalar ty)} {n f g} (h : WordsAre l n f) (e : ∀ i < n, f i = g i) : WordsAre l n g :=
  ⟨h.1, fun i hi => (h.2 i hi).trans (e i hi)⟩
theorem WordsAre.set {ty : UScalarTy} {l : List (UScalar ty)} {n f} (h : WordsAre l n f) (k : ℕ) (x : UScalar ty) :
    WordsAre (l.set k x) n (Function.update f k x.val) := by
  refine ⟨by simp [h.1], fun i hi => ?_⟩
  by_cases c : i = k
  · subst c; rw [Refine.Graupel.get_set_eq _ _ _ (h.1 ▸ hi)]; simp
  · rw [Refine.Graupel.get_set_ne _ _ c, Function.update_of_ne c, h.2 i hi]
theorem below_words {ty : UScalarTy} {m n : ℕ} {l : List (UScalar ty)} {x : ℕ → ZMod m} :
    Below m l (fun i : Fin n => x i) ↔ WordsAre l n fun i => (x i).val := by
  rw [← wordsAre_iff, Below, upTo, List.ofFn_eq_map]
  have : (List.finRange n).map (fun i : Fin n => (x i).val) = (List.range n).map fun i => (x i).val := by
    rw [← List.map_coe_finRange_eq_range, List.map_map]; rfl
  rw [this]
theorem Below.words {ty : UScalarTy} {m n : ℕ} {l : List (UScalar ty)} {x : Fin n → ZMod m} (h : Below m l x) :
    WordsAre l n fun i => if h : i < n then (x ⟨i, h⟩).val else 0 :=
  ⟨Refine.Graupel.nats_length h, fun i hi => by simp only [dif_pos hi]; exact Refine.Graupel.nats_get h i hi⟩
theorem ints_get' {ty : IScalarTy} {l : List (IScalar ty)} {n} {f : ℕ → ℤ} (h : ints l = upTo n f) :
    l.length = n ∧ ∀ i (hi : i < l.length), l[i].val = f i := by
  have hl : l.length = n := by simpa using congrArg List.length h
  refine ⟨hl, fun i hi => ?_⟩
  have := congrArg (·[i]?) h
  simp only [ints, upTo, List.getElem?_map, List.getElem?_range (hl ▸ hi), List.getElem?_eq_getElem hi] at this
  simpa using this

@[step] theorem times_spec (a b p : U64) (hp : 0 < p.val) (h : a.val * b.val < 2 ^ 64) :
    claims.times a b p ⦃ r => r.val = a.val * b.val % p.val ⦄ := by
  unfold claims.times
  step as ⟨i, hi⟩
  step as ⟨r, hr⟩
  rw [hr, hi]
theorem mul_lt {a b p : ℕ} (ha : a < p) (hb : b < p) (hp : p < 2 ^ 30) : a * b < 2 ^ 60 :=
  calc a * b ≤ 2 ^ 30 * b := Nat.mul_le_mul_right _ (by omega)
    _ < 2 ^ 30 * 2 ^ 30 := Nat.mul_lt_mul_of_pos_left (by omega) (by norm_num)
theorem val_of_cast {p n : ℕ} [NeZero p] {x : ZMod p} (h : (n : ZMod p) = x) : n % p = x.val := by rw [← h, ZMod.val_natCast]
theorem dot_spec (a b : Slice U64) (p : U64) (m : ℕ) [NeZero m] (hm : p.val = m) (hp : m < 2 ^ 30) (n : ℕ) (x y : ℕ → ZMod m)
    (ha : WordsAre a.val n fun i => (x i).val) (hb : WordsAre b.val n fun i => (y i).val) :
    claims.dot a b p ⦃ r => r.val = (∑ i ∈ Finset.range n, x i * y i).val ⦄ := by
  have h0 := NeZero.pos m
  unfold claims.dot claims.dot_loop
  refine index_loop _ (fun k s => s.val = (∑ i ∈ Finset.range k, x i * y i).val) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' s hi e hs
    have hi : i.val < a.val.length := by simpa using hi
    have hb' : i.val < b.val.length := by rw [hb.1, ← ha.1]; exact hi
    unfold claims.dot_loop.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    have eu : u.val = (x i).val := by rw [hu, ha.get]
    have ev : v.val = (y i).val := by rw [hv, hb.get]
    have := mul_lt (ZMod.val_lt (x i)) (ZMod.val_lt (y i)) hp
    have := ZMod.val_lt (∑ i ∈ Finset.range i, x i * y i)
    have : u.val * v.val < 2 ^ 60 := by rwa [eu, ev]
    step as ⟨w, hw⟩
    step as ⟨z, hz⟩
    step as ⟨r, hr⟩
    refine ⟨_, rfl, ?_⟩
    rw [hr, hm, Finset.sum_range_succ]
    refine val_of_cast ?_
    rw [hz, hw, hs, eu, ev]; simp
  · rintro it it' s e hs
    unfold claims.dot_loop.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hs, ← ha.1]; simp⟩
theorem hcast_small' {ty : UScalarTy} (y : UScalar ty) (h : y.val < 2 ^ 63) : (UScalar.hcast .I64 y).val = y.val := by
  rw [UScalar.hcast_val_eq]; exact Int.bmod_eq_of_le (by simp [IScalarTy.numBits]) (by simp [IScalarTy.numBits]; omega)
theorem cast64' (x : I128) (h0 : -2 ^ 63 ≤ x.val) (h1 : x.val < 2 ^ 63) : (IScalar.cast .I64 x).val = x.val := by
  rw [IScalar.cast_val_eq]; exact Int.bmod_eq_of_le (by simp [IScalarTy.numBits]; omega) (by simp [IScalarTy.numBits]; omega)
theorem IScalar.tryMk_spec' (ty : IScalarTy) (x : ℤ) (h : IScalar.inBounds ty x) : IScalar.tryMk ty x ⦃ r => r.val = x ⦄ := by
  have := IScalar.tryMk_eq ty x
  cases e : IScalar.tryMk ty x <;> simp_all
theorem bool_val (b : Bool) : (UScalar.cast_fromBool .Usize b).val = if b then 1 else 0 := by
  cases b <;> simp
theorem rem_spec (x : I64) (p : U64) (m : ℕ) [NeZero m] (hm : p.val = m) (hp : m < 2 ^ 30) :
    core.num.I64.rem_euclid x (UScalar.hcast .I64 p) ⦃ r => (IScalar.hcast .U64 r).val = ((x.val : ZMod m)).val ⦄ := by
  have h0 := NeZero.pos m
  have e : (UScalar.hcast .I64 p).val = m := by rw [hcast_small' _ (by omega), hm]
  have h1 := Int.emod_nonneg x.val (show (m : ℤ) ≠ 0 by omega)
  have h2 := Int.emod_lt_of_pos x.val (show (0 : ℤ) < m by omega)
  unfold core.num.I64.rem_euclid
  rw [if_neg (by omega), e]
  refine spec_mono (IScalar.tryMk_spec' _ _ (by simp only [IScalar.inBounds, IScalarTy.numBits]; omega)) fun r hr => ?_
  have : ((IScalar.hcast .U64 r).val : ℤ) = x.val % m := by rw [← hr]; scalar_tac
  have h3 := ZMod.val_intCast (n := m) x.val
  omega
theorem reduced_spec (x : Slice I64) (p : U64) (m : ℕ) [NeZero m] (hm : p.val = m) (hp : m < 2 ^ 30) (n : ℕ) (f : ℕ → ℤ)
    (hx : ints x.val = upTo n f) : claims.reduced x p ⦃ v => WordsAre v.val n fun i => (f i : ZMod m).val ⦄ := by
  obtain ⟨hl, hg⟩ := ints_get' hx
  unfold claims.reduced claims.reduced_loop
  refine index_loop _ (fun k v => WordsAre v.val k fun i => (f i : ZMod m).val) _ _ _ _ (by simp) ⟨by simp, by simp⟩ ?_ ?_
  · rintro i it it' s hi e hs
    have hi : i.val < x.val.length := by simpa using hi
    unfold claims.reduced_loop.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair, Std.lift]
    step as ⟨u, hu⟩
    step with rem_spec u p m hm hp as ⟨r, hr⟩
    have := hs.1
    step as ⟨o, ho⟩
    exact ⟨_, rfl, ho ▸ hs.push (by rw [hr, hu, hg])⟩
  · rintro it it' s e hs
    unfold claims.reduced_loop.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [hl] using hs⟩
theorem reduced_wide_spec (x : Slice I128) (p : U64) (m : ℕ) [NeZero m] (hm : p.val = m) (hp : m < 2 ^ 30) (n : ℕ) (f : ℕ → ℤ)
    (hx : ints x.val = upTo n f) (small : ∀ i < n, |f i| < 2 ^ 50) :
    claims.reduced_wide x p ⦃ v => WordsAre v.val n fun i => (f i : ZMod m).val ⦄ := by
  obtain ⟨hl, hg⟩ := ints_get' hx
  unfold claims.reduced_wide claims.reduced_wide_loop
  refine index_loop _ (fun k v => WordsAre v.val k fun i => (f i : ZMod m).val) _ _ _ _ (by simp) ⟨by simp, by simp⟩ ?_ ?_
  · rintro i it it' s hi e hs
    have hi : i.val < x.val.length := by simpa using hi
    unfold claims.reduced_wide_loop.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair, Std.lift]
    step as ⟨u, hu⟩
    have eu : u.val = f i := by rw [hu, hg]
    have := abs_lt.1 (small i (hl ▸ hi))
    step with rem_spec (IScalar.cast .I64 u) p m hm hp as ⟨r, hr⟩
    have := hs.1
    step as ⟨o, ho⟩
    exact ⟨_, rfl, ho ▸ hs.push (by rw [hr, cast64' u (by omega) (by omega), eu])⟩
  · rintro it it' s e hs
    unfold claims.reduced_wide_loop.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [hl] using hs⟩
/-- The count of places below k at which g holds. -/
def below (g : ℕ → Bool) (k : ℕ) : ℕ := ((Finset.range k).filter (g · = true)).card
theorem below_succ (g : ℕ → Bool) (k : ℕ) : below g (k + 1) = below g k + if g k then 1 else 0 := by
  unfold below
  rw [Finset.range_add_one, Finset.filter_insert]
  split
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl
theorem below_le (g : ℕ → Bool) (k : ℕ) : below g k ≤ k := (Finset.card_filter_le _ _).trans (by simp)
theorem below_mono (g : ℕ → Bool) {k n : ℕ} (h : k < n) (hk : g k) : below g k < below g n := by
  have : below g (k + 1) ≤ below g n := Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_subset_range.2 h))
  rw [below_succ, if_pos hk] at this; omega
theorem count_spec (held : Slice Bool) (g : ℕ → Bool) (n : ℕ) (hn : n ≤ 64) (h : held.val = upTo n g) :
    claims.count held ⦃ c => c.val = below g n ⦄ := by
  have hl : held.val.length = n := by simp [h]
  unfold claims.count claims.count_loop
  refine index_loop _ (fun k c => c.val = below g k) _ _ _ _ (by simp) (by simp [below]) ?_ ?_
  · rintro i it it' s hi e hs
    have hi : i.val < held.val.length := by simpa using hi
    unfold claims.count_loop.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair, Std.lift]
    step as ⟨b, hb⟩
    have eb : b = g i := by simp [hb, h]
    have := below_le g i
    have hc : (UScalar.cast_fromBool .Usize b).val = if g i then 1 else 0 := by rw [eb, bool_val]
    have : (UScalar.cast_fromBool .Usize b).val ≤ 1 := by rw [hc]; split <;> omega
    step as ⟨c, hc'⟩
    exact ⟨_, rfl, by rw [hc', hs, hc, below_succ]⟩
  · rintro it it' s e hs
    unfold claims.count_loop.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [hl] using hs⟩
theorem spaced_spec (held : Slice Bool) (drawn : Slice U64) (g : ℕ → Bool) (n k : ℕ) (d : ℕ → ℕ) (hn : n ≤ 64) (h : held.val = upTo n g)
    (hd : WordsAre drawn.val k d) (hk : below g n ≤ k) :
    claims.spaced held drawn ⦃ v => WordsAre v.val n fun b => if g b then d (below g b) else 0 ⦄ := by
  have hl : held.val.length = n := by simp [h]
  unfold claims.spaced claims.spaced_loop
  refine index_loop _ (fun k (x : alloc.vec.Vec U64 × Usize) => (WordsAre x.1.val k fun b => if g b then d (below g b) else 0) ∧ x.2.val = below g k)
    _ _ _ _ (by simp) ⟨⟨by simp, by simp⟩, by simp [below]⟩ ?_ ?_
  · rintro i it it' ⟨s, nx⟩ hi e ⟨hs, hx⟩
    have hi : i.val < held.val.length := by simpa using hi
    dsimp only at hs hx
    unfold claims.spaced_loop.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair, Std.lift]
    step as ⟨b, hb⟩
    have eb : b = g i := by simp [hb, h]
    have := below_le g i
    have := hs.1
    split
    · rename_i c
      have c' : g i = true := eb ▸ c
      have := below_mono g (hl ▸ hi) c'
      have := hd.1
      step as ⟨u, hu⟩
      step as ⟨o, ho⟩
      step as ⟨b2, hb2⟩
      have hc : (UScalar.cast_fromBool .Usize b2).val = 1 := by rw [hb2, ← hb, c, bool_val]; rfl
      step as ⟨c2, hc2⟩
      exact ⟨_, rfl, ho ▸ hs.push (by rw [hu, hd.get, if_pos c', hx]), by rw [below_succ, if_pos c', hc2, hx, hc]⟩
    · rename_i c
      have c' : ¬ g i = true := eb ▸ c
      step as ⟨o, ho⟩
      step as ⟨b2, hb2⟩
      have hc : (UScalar.cast_fromBool .Usize b2).val = 0 := by
        rw [hb2, ← hb, Bool.eq_false_iff.2 c, bool_val]; rfl
      step as ⟨c2, hc2⟩
      exact ⟨_, rfl, ho ▸ hs.push (by rw [if_neg c']; rfl), by rw [below_succ, if_neg c', hc2, hx, hc]⟩
  · rintro it it' ⟨s, nx⟩ e ⟨hs, -⟩
    unfold claims.spaced_loop.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [hl] using hs⟩
/-- The places a to a + k, to be written. -/
theorem copy_spec (w : alloc.vec.Vec U64) (r : core.ops.range.Range Usize) (n a k : ℕ) (f : ℕ → ℕ)
    (hw : WordsAre w.val n f) (h1 : r.start.val = a) (h2 : r.end.val = a + k) (h3 : a + k ≤ n) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U64) w r ⦃ (s : Slice U64) (back : Slice U64 → alloc.vec.Vec U64) =>
      s.val.length = k ∧ ∀ (src : Slice U64) g, WordsAre src.val k g →
        WordsAre (back src).val n fun i => if a ≤ i ∧ i < a + k then g (i - a) else f i ⦄ := by
  have := hw.1
  step as ⟨s, back, e1, e2, e3⟩
  refine ⟨by scalar_tac, fun src g hs => ?_⟩
  have := hs.1
  have ev : (back src).val = w.val.setSlice! a src.val := by
    rw [e3, h1]; unfold alloc.vec.Vec.setSlice! Slice.setSlice!; rw [vec_mk_val, Slice.from_val]; rfl
  refine ⟨by rw [ev, List.length_setSlice!, hw.1], fun i hi => ?_⟩
  rw [ev]
  dsimp only
  split
  · rw [List.getElem!_setSlice!_middle _ _ _ _ (by omega), hs.2 _ (by omega)]
  · rw [List.getElem!_setSlice!_same _ _ _ _ (by omega), hw.2 _ hi]
theorem WordsAre.deref {v : alloc.vec.Vec U64} {n f} (h : WordsAre v.val n f) : WordsAre v.deref.val n f := by rwa [deref_val]
end Weigh
end Refine.GraupelKeygen
