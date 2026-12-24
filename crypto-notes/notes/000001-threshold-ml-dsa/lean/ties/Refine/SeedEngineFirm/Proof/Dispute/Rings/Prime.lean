import Refine.SeedEngineFirm.Proof.Dispute.Rings.Shared
import Refine.SeedEngine.Proof.Check.Pairs
/-! # Small values that are residues, and whole values as their coefficients -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
variable {R T : Type} [CommRing R] {C : Dead R T} {P : Plan} {b : field.Base} {p : ℕ} [Fact p.Prime] {ι : ZMod p →+* R}

/-- The word a is the residue x. -/
def IsRes (a : U32) (x : ZMod p) : Prop := a.val < p ∧ (a.val : ZMod p) = x
/-- Small values are residues modulo p. -/
structure Residues (C : Dead R T) (ι : ZMod p →+* R) : Prop where
  cls : C.cls = 1 ∨ C.cls = 2
  one : (1 : R) ≠ 0
  sizes : C.parts = 1 ∧ C.top = p ∧ 32 < p ∧ p < 2 ^ 24
  read : ∀ l, C.ofCoords l = (l[0]! : ℕ)
  point : ∀ j, C.point j = ι (j + 1 : ℕ)
  slot : ∀ t s, C.slot t s = -s

namespace Residues
variable (h : Residues C ι)
include h
theorem plain : ¬ C.Wide := by unfold Dead.Wide; have := h.cls; omega
theorem small (c : ℕ) : small C c = ι c := by rw [map_natCast]; exact h.read _
theorem inverse (x : ZMod p) : ι (Ring.inverse x) = Ring.inverse (ι x) := by
  have := nontrivial_of_ne _ _ h.one
  by_cases c : x = 0
  · simp [c]
  · have u : IsUnit x := IsUnit.mk0 x c
    rw [← one_mul (Ring.inverse (ι x)), ← map_one ι, ← Ring.inverse_mul_cancel x u, map_mul, mul_assoc, Ring.mul_inverse_cancel _ (u.map ι), mul_one]
theorem weight (U j s : ℕ) (t) : ι (SeedEngine.weight (fun j => (j + 1 : ℕ)) (-s) U j) = C.at' U j (C.slot t s) := by
  simp only [Dead.at', SeedEngine.weight, map_prod, map_mul, h.inverse, map_sub, h.point, h.slot, map_neg, map_natCast]
theorem cast_inj {a c : ℕ} (ha : a < p) (hc : c < p) (e : (a : R) = c) : a = c := by
  have := nontrivial_of_ne _ _ h.one
  rw [← map_natCast ι, ← map_natCast ι] at e
  have e := ι.injective e
  rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc] at e
theorem coords (l y) (hl : C.Coords l y) : C.coords y = l := by
  have k := epsilon_spec (p := (C.Coords · y)) ⟨l, hl⟩
  rw [← show C.coords y = _ from if_pos ⟨l, hl⟩] at k
  obtain ⟨c, e⟩ := List.length_eq_one_iff.1 (k.1.trans h.sizes.1)
  obtain ⟨c', rfl⟩ := List.length_eq_one_iff.1 (hl.1.trans h.sizes.1)
  rw [e] at k ⊢
  have := k.2.2.trans hl.2.2.symm
  rw [h.read, h.read] at this
  rw [h.cast_inj (a := c) (c := c') (h.sizes.2.1 ▸ k.2.1 c (by simp)) (h.sizes.2.1 ▸ hl.2.1 c' (by simp)) this]
theorem zero : C.Coords (List.replicate C.parts 0) 0 ∧ Dispute.small C 0 = 0 ∧ Dispute.small C 1 = 1 := by
  obtain ⟨e, t, _, _⟩ := h.sizes
  refine ⟨⟨by simp, fun c hc => ?_, by rw [h.read, e]; simp⟩, by simp [h.small], by simp [h.small]⟩
  rw [List.eq_of_mem_replicate hc]; omega
theorem units (hP : Valid P.terms) (j) (hj : j < P.terms.n.val) (l) (hl : l < P.terms.n.val) (ne : j ≠ l) : IsUnit (C.point j - C.point l) := by
  have := hP.2.2.1
  have := h.sizes.2.2.1
  rw [h.point, h.point, ← map_sub]
  refine (IsUnit.mk0 _ (sub_ne_zero.2 fun e => ne ?_)).map ι
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e
  omega
theorem congr (l l' : List ℕ) (e : ∀ i : ℕ, l[i]! = l'[i]!) : C.ofCoords l = C.ofCoords l' := by rw [h.read, h.read, e]

variable (S : Sizes C (deg P))
include S
theorem head {a y} (ha : Near C a y) {β : Type} {k : U32 → Result β} {post : β → Prop} (hk : ∀ u z, IsRes u z → ι z = y → k u ⦃ post ⦄) :
    (do let i ← Array.index_usize a 0#usize; let x ← lift (UScalar.cast .U32 i); k x) ⦃ post ⦄ := by
  obtain ⟨c, lt, e, v⟩ := (S.one h.plain).1 (ha.isPt h.plain)
  obtain ⟨-, t, -, s⟩ := h.sizes
  refine spec_bind (word_at a _ (by simp)) fun i ei => ?_
  have ei : (UScalar.cast .U32 i).val = c := by
    rw [UScalar.cast_val_eq, ei, e]; exact Nat.mod_eq_of_lt (by simp; omega)
  simp only [lift, bind_tc_ok]
  exact hk _ c ⟨by omega, by rw [ei]⟩ (by rw [← v, h.small])
theorem pt {u : U32} {z : ZMod p} (hu : IsRes u z) : field.pt u ⦃ r => C.IsPt r (ι z) ⦄ :=
  spec_mono (pt_nats u) fun _ e => (S.one h.plain).2 ⟨_, h.sizes.2.1 ▸ hu.1, e, by rw [h.small, hu.2]⟩
theorem holder (hP : Valid P.terms) (hb : IsBase C P b) (j : Usize) (hj : j.val < P.terms.n.val) :
    field.Base.holder b j ⦃ r => C.IsPt r (C.point j.val) ⦄ := by
  have := hP.2.2.1
  have := h.sizes.2.2.1
  unfold field.Base.holder
  simp only [class_eq, mt hb.wide.1 h.plain, decide_false, Bool.false_eq_true, if_false, bind_tc_ok, lift]
  have e : (UScalar.cast .U32 j).val = j.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
  step as ⟨i, ei⟩
  rw [h.point]
  exact h.pt S ⟨by omega, by rw [ei, e]⟩
theorem power (hb : IsBase C P b) (k : Usize) (hk : k.val < (if C.cls = 0 ∨ C.Wide then deg P else 1)) :
    field.Base.power b k ⦃ r => C.IsPt r (C.z ^ k.val) ⦄ := by
  have := h.cls
  have := h.sizes.2.2.1
  rw [if_neg (not_or.2 ⟨by omega, h.plain⟩)] at hk
  have k0 : k.val = 0 := by omega
  unfold field.Base.power
  simp only [class_eq, mt hb.wide.1 h.plain, decide_false, Bool.false_eq_true, if_false, bind_tc_ok]
  step as ⟨i, ei⟩
  have ei : i.val = 1 := by rw [ei, k0]; simp [U32.size, U32.numBits]
  rw [k0, pow_zero, ← map_one ι]
  exact h.pt S ⟨by omega, by simp [ei]⟩
theorem slot_at (A : Algebra C P) (hP : Valid P.terms) (hb : IsBase C P b)
    (sub : ∀ a a' x y, Near C a x → Near C a' y → field.Base.sub b a a' ⦃ r => C.IsPt r (x - y) ⦄) (s : Usize) (hs : s.val < P.terms.slots.val) :
    field.Base.slot b P.terms s ⦃ r => C.IsPt r (C.slot P.terms s.val) ⦄ := by
  obtain ⟨-, h1, h2, -, -, h3, -⟩ := hP
  have := h.sizes.2.2.1
  have e : (UScalar.cast .U32 s).val = s.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
  have k : (do let a ← field.pt (UScalar.cast .U32 s); field.Base.sub b (Array.repeat 8#usize 0#u64) a) ⦃ r => C.IsPt r (C.slot P.terms s.val) ⦄ :=
    spec_bind (h.pt S (z := s.val) ⟨by omega, by rw [e]⟩) fun a ha => spec_mono (sub _ _ _ _ (S.near (isPt_zero A zeros_nats)) (S.near ha))
      fun r hr => by rwa [zero_sub, map_natCast, ← h.slot P.terms] at hr
  unfold field.Base.slot
  have := h.cls
  rcases hb.cases A with ⟨_, c⟩ | ⟨_, c⟩ | ⟨_, c⟩ | ⟨_, c⟩
  · omega
  · simpa only [c, lift, bind_tc_ok] using k
  · simpa only [c, lift, bind_tc_ok] using k
  · omega
theorem lane (A : Algebra C P) (hb : IsBase C P b) (l : alloc.vec.Vec U32) (count i : Usize) (hi : i.val < l.val.length) (hl : ∀ x ∈ l.val, x.val < p) :
    field.Base.lane b (.Residues l) count i ⦃ r => C.IsPt r ((l.val.map fun x => ι x.val).getD i.val 0) ⦄ := by
  have c : b.«class» ≠ .Bits := by
    have := h.cls
    rcases hb.cases A with ⟨_, c⟩ | ⟨_, c⟩ | ⟨_, c⟩ | ⟨_, c⟩ <;> first | omega | simp [c]
  unfold field.Base.lane
  simp only [class_eq, mt hb.wide.1 h.plain, decide_false, Bool.false_eq_true, if_false, bind_tc_ok, c, Bool.not_false, if_true,
    ne_of_eq firm.pads.Class.Insts.CoreCmpPartialEqClass (class_eq b.«class» .Bits)]
  refine spec_bind (Batch.Proof.residues_spec _) fun s es => ?_
  have es : s.val = l.val := es
  refine spec_bind (Slice.index_usize_spec s i (show i.val < s.val.length from es ▸ hi)) fun x ex => ?_
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
  simp only [es] at ex
  subst ex
  exact h.pt S ⟨hl _ (List.getElem_mem hi), rfl⟩
end Residues

/-! ## Whole values as coefficients -/
/-- The element with these coefficients. -/
def coeffs (g : R) (l : List ℕ) : R := (l.mapIdx fun i (x : ℕ) => (x : R) * g ^ i).sum
theorem coeffs_eq (g : R) (l : List ℕ) : coeffs g l = ∑ i ∈ range l.length, ((l[i]! : ℕ) : R) * g ^ i := by
  rw [coeffs, List.mapIdx_eq_ofFn, List.sum_ofFn, sum_range]
  exact sum_congr rfl fun i _ => by simp
theorem coeffs_append (g : R) (l l' : List ℕ) : coeffs g (l ++ l') = coeffs g l + g ^ l.length * coeffs g l' := by
  rw [coeffs_eq, coeffs_eq, coeffs_eq, List.length_append, sum_range_add, mul_sum]
  congr 1 <;> refine sum_congr rfl fun i hi => ?_
  · simp [List.getElem?_append_left (mem_range.1 hi)]
  · simp [List.getElem?_append_right, pow_add]; ring
theorem coeffs_zeros (g : R) (n : ℕ) : coeffs g (List.replicate n 0) = 0 := by
  rw [coeffs_eq]
  exact sum_eq_zero fun i hi => by rw [getElem!_pos (List.replicate n 0) i (mem_range.1 hi)]; simp
/-- Some words among zeros. -/
theorem among_zeros (g : R) (h0 : 0 < p) {r l : List U32} {a c : ℕ} (e : r = List.replicate a 0#u32 ++ l ++ List.replicate c 0#u32)
    (hl : ∀ x ∈ l, x.val < p) : (∀ x ∈ r, x.val < p) ∧ coeffs g (nats r) = g ^ a * coeffs g (nats l) := by
  subst e
  refine ⟨fun x hx => ?_, ?_⟩
  · simp only [List.mem_append, List.mem_replicate] at hx
    rcases hx with (⟨-, rfl⟩ | hx) | ⟨-, rfl⟩
    exacts [h0, hl x hx, h0]
  · have z n : nats (List.replicate n 0#u32) = List.replicate n 0 := by simp [nats]
    rw [nats_append, nats_append, z, z, coeffs_append, coeffs_append, coeffs_zeros, coeffs_zeros]; simp
section
variable {N : Usize} {z : Array U32 N} (hz : z.val = List.replicate N.val 0#u32) (g : R) (h1 : 1 < p)
include hz h1
theorem power_at (i : Usize) (hi : i.val < N.val) : (do let a ← Array.update z i 1#u32; ok a) ⦃ r =>
    (∀ x ∈ r.val, x.val < p) ∧ coeffs g (nats r.val) = g ^ i.val ⦄ := by
  refine spec_bind (Polys.Ring.array_put z i _ hi) fun r e => (spec_ok _).2 ?_
  have := among_zeros (p := p) g (by omega) (r := r.val) (l := [1#u32]) (a := i.val) (c := N.val - (i.val + 1)) ?_ (by simpa using h1)
  · simpa [coeffs, nats] using this
  · rw [e, hz, List.set_eq_take_append_cons_drop, if_pos (by simpa using hi)]; simp [hi.le]
theorem along_at (x : Slice U32) (hx : x.val.length ≤ N.val) (lt : ∀ a ∈ x.val, a.val < p) : (do
    let (s, back) ← core.array.Array.index_mut (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeToUsizeSlice U32)) z { «end» := x.len }
    let s1 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s x
    ok (back s1)) ⦃ r => (∀ a ∈ r.val, a.val < p) ∧ coeffs g (nats r.val) = coeffs g (nats x.val) ⦄ := by
  refine spec_bind (Polys.Ring.array_to z x.len (by simpa using hx)) ?_
  rintro ⟨s, back⟩ ⟨es, eb⟩
  refine spec_bind (Polys.copy_spec _ s x (by rw [es, hz]; simp [hx])) fun t et => (spec_ok _).2 ?_
  have := among_zeros (p := p) g (by omega) (r := (back t).val) (l := x.val) (a := 0) (c := N.val - x.val.length) ?_ lt
  · simpa using this
  · rw [eb t (by simp [et]), et, hz]; simp
theorem group_at (W : Words64) (D : Usize) (hD : D.val = N.val) (l : alloc.vec.Vec U32) (a c : Usize) (lt : ∀ x ∈ l.val, x.val < p) (hl : l.val.length < cap)
    (ac : a.val < c.val) (hc : c.val ≤ l.val.length) (hg : c.val ≤ (a.val / N.val + 1) * N.val) : (do
    let k ← a % D
    let i1 ← k + c
    let i2 ← i1 - a
    let (s, back) ← core.array.Array.index_mut (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice U32)) z
      { start := k, «end» := i2 }
    let s1 ← store.Data.residues (.Residues l)
    let s2 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U32) s1 { start := a, «end» := c }
    let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s s2
    ok (back s3)) ⦃ r => (∀ x ∈ r.val, x.val < p) ∧
      coeffs g (nats r.val) = ∑ i ∈ Ico a.val c.val, g ^ (i % N.val) * (l.val.map fun x => (x.val : R)).getD i 0 ⦄ := by
  have N0 : 0 < N.val := Nat.pos_of_ne_zero fun e => by rw [e] at hg; omega
  have dm := Nat.div_add_mod' a.val N.val
  have lt' := Nat.mod_lt a.val N0
  have := umax W
  rw [Nat.succ_mul] at hg
  rw [cap] at hl
  refine spec_bind (Usize.rem_spec _ (by omega)) fun k ek => ?_
  rw [hD] at ek
  refine spec_bind (Usize.add_spec (by omega)) fun i1 e1 => spec_bind (Polys.Ring.sub_ok _ _ (by omega)) fun i2 e2 => ?_
  refine spec_bind (write_range z k i2 (by omega) (by omega)) ?_
  rintro ⟨s, back⟩ ⟨ls, eb⟩
  refine spec_bind (Batch.Proof.residues_spec _) fun s1 es => ?_
  have es : s1.val = l.val := es
  refine spec_bind (Polys.Ring.slice_part s1 a c ac.le (es ▸ hc)) fun s2 ⟨e3, l3⟩ => ?_
  refine spec_bind (Polys.copy_spec _ s s2 (by omega)) fun t et => (spec_ok _).2 ?_
  have e4 : s2.val = (l.val.drop a.val).take (c.val - a.val) := by rw [e3, es, List.slice]
  obtain ⟨g1, g2⟩ := among_zeros (p := p) g (by omega) (r := (back t).val) (l := s2.val) (a := k.val) (c := N.val - (k.val + (c.val - a.val))) (by
    rw [eb, et, hz, List.setSlice!, List.length_replicate, l3, min_eq_left (by omega), List.take_of_length_le (l := s2.val) l3.le]
    simp; omega) fun x hx => lt x (List.mem_of_mem_drop (List.mem_of_mem_take (e4 ▸ hx)))
  refine ⟨g1, ?_⟩
  rw [g2, coeffs_eq, nats_length, l3, mul_sum, sum_Ico_eq_sum_range]
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range.1 hi
  have : (a.val + i) % N.val = k.val + i := by
    rw [show a.val + i = (k.val + i) + a.val / N.val * N.val by omega, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  rw [this, pow_add, List.getD_eq_getElem _ _ (by simp; omega), getElem!_pos _ _ (by simp; omega)]
  simp only [nats, List.getElem_map, e4, List.getElem_take, List.getElem_drop]
  ring
end

end Refine.SeedEngineFirm.Dispute
