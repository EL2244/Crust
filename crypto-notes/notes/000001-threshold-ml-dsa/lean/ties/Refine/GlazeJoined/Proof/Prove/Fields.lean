import Refine.GlazeJoined.Proof.Prove.Loops
/-! # The loops of the witness on elements -/
noncomputable section
namespace Refine.GlazeJoined.Prover
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight rounded roundedUp)
open Glaze.Argument (After Fps used eval)
open glaze_proof.field (Fp)
open Rust.Scalar
attribute [local irreducible] Glaze.Runs

theorem places : relation.at.NU.val = 128 ∧ relation.at.PAD.val = 132 ∧ relation.at.RADIUS.val = 133 ∧ relation.at.PHI.val = 136 ∧
    relation.at.E.val = 264 ∧ relation.at.LAST.val = 268 ∧ relation.at.N1.val = 269 ∧ relation.at.TOP.val = 270 ∧ relation.at.MU.val = 529 ∧
    relation.at.Y.val = 533 ∧ relation.LEAF.val = 267 ∧ relation.LATER.val = 133 ∧ relation.BITS.val = 215 ∧ relation.SHELL.val = 1 := by
  simp [relation.at.NU, relation.at.PAD, relation.at.RADIUS, relation.at.PHI, relation.at.E, relation.at.LAST, relation.at.N1, relation.at.TOP,
    relation.at.MU, relation.at.Y, relation.LEAF, relation.LATER, relation.BITS, relation.SHELL]
theorem nats_get {ty} (l : List (UScalar ty)) (i : ℕ) (h : i < l.length) : (nats l)[i]! = l[i].val := by
  rw [getElem!_pos _ _ (by simpa [nats] using h)]; simp [nats]
theorem fourOf_get (a : Fours) (j : Fin 4) : fourOf a j = fp (a.val[j.val]'(by simp)) := by
  simp only [fourOf, Glaze.four]; rw [getElem!_pos _ _ (by simp), List.getElem_map]
/-- The lengths of the groups of bits, and their first bits. -/
def sizeOf (k : ℕ) : ℕ := [17, 63, 13, 13, 17, 17, 22, 20, 33][k]!
def firstOf (k : ℕ) : ℕ := [0, 17, 80, 93, 106, 123, 140, 162, 182, 215][k]!
theorem first_succ : ∀ k < 9, firstOf (k + 1) = firstOf k + sizeOf k ∧ sizeOf k ≤ 63 ∧ (k ≠ 1 → sizeOf k ≤ 33) ∧ firstOf (k + 1) ≤ 215 := by decide
theorem group_spec (k : Usize) (h : k.val < 9) : Array.index_usize relation.GROUPS k ⦃ r => r.val = sizeOf k.val ⦄ := by
  step as ⟨r, e⟩
  have : nats relation.GROUPS.val = [17, 63, 13, 13, 17, 17, 22, 20, 33] := by simp [relation.GROUPS, nats]
  rw [sizeOf, ← this, nats_get _ _ (by simp; omega), e]

theorem leaf_loop (w leaf : Fps) {g E} (hw : Has w.val 833 g) (hl : Holds leaf.val E ∧ leaf.val.length = 267) :
    relation.witness_loop0 ⟨0#usize, relation.LEAF⟩ ⟨w⟩ ⟨leaf⟩ ⦃ r =>
      Has r.val.val 833 ((leafPlaces.zip E).foldl (fun d y => Function.update d y.1 y.2) g) ⦄ := by
  have P := places
  have lz : (leafPlaces.zip E).length = 267 := by rw [List.length_zip, leaf_len, ← hl.1.length, hl.2]; rfl
  unfold relation.witness_loop0
  refine index_loop _ (fun k (r : zeroize.Zeroizing Fps) => Has r.val.val 833 (((leafPlaces.zip E).take k).foldl (fun d y => Function.update d y.1 y.2) g))
    _ _ _ _ (by simp) hw ?_ ?_
  · rintro i it it' ⟨r⟩ hi e h
    simp only [relation.witness_loop0.body, e, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
    have l1 := h.1
    step as ⟨x, ex⟩
    step with leaf_place_spec i (by omega) as ⟨p, ep, bp⟩
    step as ⟨_, bk, _, eb⟩
    refine ⟨_, rfl, ?_⟩
    rw [take_succ' _ _ (by omega), List.foldl_concat, List.getElem_zip, eb]
    have := h.set p.val (ex ▸ hl.1.canon (by omega)) (ex ▸ hl.1.get (by omega))
    rwa [ep, getElem!_pos _ _ (by rw [leaf_len]; omega), List.getD_eq_getElem _ _ (by rw [← hl.1.length]; omega), ← getElem!_pos leafPlaces,
      ← ep, ← alloc.vec.Vec.set_val_eq, ep, getElem!_pos leafPlaces] at this
  · rintro it it' r e h
    simp only [relation.witness_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by omega)] at h⟩

theorem phi_loop (w c f : Fps) (part : Fp) {g C Φ} (hw : Has w.val 833 g) (hc : Has c.val 256 C) (hf : Has f.val 256 Φ) (hp : Canon part) :
    relation.witness_loop4 ⟨0#usize, 128#usize⟩ ⟨w⟩ c ⟨f⟩ part ⦃ r => Has r.val.val 833 fun p => if 136 ≤ p ∧ p < 264 then
      (C (p - 136) * Φ (255 - (p - 136)) + C (255 - (p - 136)) * Φ (p - 136)) * fp part else g p ⦄ := by
  have P := places
  unfold relation.witness_loop4
  refine index_loop _ (fun k (r : zeroize.Zeroizing Fps) => Has r.val.val 833 fun p => if 136 ≤ p ∧ p < 136 + k then
    (C (p - 136) * Φ (255 - (p - 136)) + C (255 - (p - 136)) * Φ (p - 136)) * fp part else g p) _ _ _ _ (by simp)
    (hw.congr fun p _ => (if_neg (by simp)).symm) ?_ ?_
  · rintro i it it' ⟨r⟩ hi e h
    have hi : i.val < 128 := hi
    simp only [relation.witness_loop4.body, e, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
    have l1 := h.1; have l2 := hc.1; have l3 := hf.1
    step as ⟨x, ex⟩
    step as ⟨j, ej⟩
    step as ⟨y, ey⟩
    have c1 := ex ▸ hc.get (i := i.val) (by omega); have c2 := ey ▸ hf.get (i := j.val) (by omega)
    step with Glaze.mul_spec x y c1.1 c2.1 as ⟨u, u1, u2⟩
    step as ⟨k, ek⟩
    step as ⟨x', ex'⟩
    step as ⟨y', ey'⟩
    have c3 := ex' ▸ hc.get (i := k.val) (by omega); have c4 := ey' ▸ hf.get (i := i.val) (by omega)
    step with Glaze.mul_spec x' y' c3.1 c4.1 as ⟨v, v1, v2⟩
    step with Glaze.add_spec u v u1 v1 as ⟨s, s1, s2⟩
    step with Glaze.mul_spec s part s1 hp as ⟨t, t1, t2⟩
    step as ⟨p, ep⟩
    step as ⟨_, bk, _, eb⟩
    refine ⟨_, rfl, ?_⟩
    rw [eb]
    refine (Has.vset h p t1 t2).congr fun n _ => ?_
    by_cases c : n = p.val
    · rw [c, Function.update_self, if_pos (by omega), s2, u2, v2, c1.2, c2.2, c3.2, c4.2, ej, ek, show p.val - 136 = i.val by omega]
    · rw [Function.update_of_ne c]; exact if_congr (by omega) rfl rfl
  · rintro it it' r e h
    simp only [relation.witness_loop4.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

def Low32 (x y : I64) : Prop := (0 ≤ x.val ∧ x.val < 2 ^ 32) ∧ 0 ≤ y.val ∧ y.val < 2 ^ 32
theorem shell_spec {s L} (hs : InputOk s L) (x : relation.Pre) (w : Slice Fp) {g} (hw : Has w.val 833 g) :
    let first := ((leafOf x).j.1 + (input s).shifts.1) % 32
    let shell := if first = 31 then 31 + ((leafOf x).j.2 + (input s).shifts.2) % 32 else first
    relation.shell s x w ⦃ p r => p.1.val = low[shell]! ∧ p.2.val = high[shell]! ∧ Low32 p.1 p.2 ∧
      Has r.val 833 (Function.update (fun p => if L.bits + 17 ≤ p ∧ p < L.bits + 80 then if p - (L.bits + 17) = shell then 1 else 0 else g p) 270
        (if first = 31 then 1 else 0)) ⦄ := by
  intro first shell
  have P := places
  have t := test_facts hs.1
  unfold relation.shell
  simp only [lift, bind_tc_ok]
  have b8 (y : U8) : y.val < 2 ^ 8 := y.hBounds
  step as ⟨a, ea⟩
  step as ⟨b, eb⟩
  have := hcast8 a; have := hcast8 b; have := b8 a; have := b8 b
  step as ⟨c, ec⟩
  have v1 : (c &&& 31#i64).val = first := by
    rw [and_low' c _ (k := 5) (by simp) rfl, ec, hcast8, hcast8, ea, eb]; simp [first, leafOf, input]
  generalize c &&& 31#i64 = f1 at v1
  step as ⟨a', ea'⟩
  step as ⟨b', eb'⟩
  have := hcast8 a'; have := hcast8 b'; have := b8 a'; have := b8 b'
  step as ⟨c', ec'⟩
  have v2 : (c' &&& 31#i64).val = (((leafOf x).j.2 + (input s).shifts.2) % 32 : ℕ) := by
    rw [and_low' c' _ (k := 5) (by simp) rfl, ec', hcast8, hcast8, ea', eb']; simp [leafOf, input]
  generalize c' &&& 31#i64 = f2 at v2
  step with equal_spec f1 31#i64 as ⟨top, et⟩
  have vt : top.val = if first = 31 then 1 else 0 := by rw [et, v1]; exact if_congr (by show (first : ℤ) = 31 ↔ _; omega) rfl rfl
  have lt : first < 32 := Nat.mod_lt _ (by omega)
  have vn : (core.num.I64.wrapping_add f1 (core.num.I64.wrapping_mul top f2)).val = shell := by
    have m := mul64 top f2 (by rw [vt, v2, abs_lt]; split <;> omega)
    rw [add64 _ _ (by rw [m, vt, v2, abs_lt]; split <;> omega), m, vt, v1, v2]
    simp only [shell]; split <;> omega
  have ls : shell < 63 := by simp only [shell]; split <;> omega
  clear_value shell
  generalize core.num.I64.wrapping_add f1 _ = named at vn
  step with bits_at_spec hs.1 as ⟨k, ek⟩
  step with group_spec relation.SHELL (by omega) as ⟨n, en⟩
  have vn' : n.val = 63 := by rw [en, P.2.2.2.2.2.2.2.2.2.2.2.2.2]; rfl
  have loop : relation.shell_loop ⟨0#usize, n⟩ w named 0#i64 0#i64 k ⦃ r lo hi => lo.val = low[shell]! ∧ hi.val = high[shell]! ∧
      Low32 lo hi ∧
      Has r.val 833 fun p => if L.bits + 17 ≤ p ∧ p < L.bits + 80 then if p - (L.bits + 17) = shell then 1 else 0 else g p ⦄ := by
    unfold relation.shell_loop
    refine index_loop _ (fun j (r : Slice Fp × I64 × I64) => (r.2.1.val = if shell < j then (low[shell]! : ℤ) else 0) ∧
      (r.2.2.val = if shell < j then (high[shell]! : ℤ) else 0) ∧ Low32 r.2.1 r.2.2 ∧
      Has r.1.val 833 fun p => if L.bits + 17 ≤ p ∧ p < L.bits + 17 + j then if p - (L.bits + 17) = shell then 1 else 0 else g p) _ _ _ _ (by simp)
      ⟨by simp, by simp, by simp [Low32], hw.congr fun p _ => (if_neg (by simp)).symm⟩ ?_ ?_
    · rintro i it it' ⟨r, lo, hi⟩ hi' e ⟨h1, h2, h3, h4⟩
      dsimp only at h1 h2 h3 h4
      simp only [relation.shell_loop.body, e, lift, bind_tc_ok]
      step with equal_spec (UScalar.hcast .I64 i) named as ⟨u, eu⟩
      have vu : u.val = if i.val = shell then 1 else 0 := by rw [eu, hcastS _ (by omega), vn]; exact if_congr (by omega) rfl rfl
      step as ⟨y, y1, y2⟩
      step with first_bit_spec relation.SHELL (by omega) as ⟨q, eq⟩
      have vq : q.val = 17 := by rw [eq, P.2.2.2.2.2.2.2.2.2.2.2.2.2]; rfl
      have big := usize_big
      step as ⟨q1, e1⟩
      step as ⟨q2, e2⟩
      have l := h4.1
      step as ⟨r', er⟩
      have add (z : U32) (acc : I64) (A : ℤ) (hA : i.val = shell → A = z.val) (ha : acc.val = if shell < i.val then A else 0)
          (b : 0 ≤ acc.val ∧ acc.val < 2 ^ 32) : let v := core.num.I64.wrapping_add acc (core.num.I64.wrapping_mul u (UScalar.hcast .I64 z))
          (v.val = if shell < i.val + 1 then A else 0) ∧ 0 ≤ v.val ∧ v.val < 2 ^ 32 := by
        have : z.val < 2 ^ 32 := z.hBounds
        have m := mul64 u (UScalar.hcast .I64 z) (by rw [vu, hcast32, abs_lt]; split <;> omega)
        intro v
        have : v.val = acc.val + u.val * z.val := by rw [← hcast32, ← m]; exact add64 _ _ (by rw [m, vu, hcast32, abs_lt]; split <;> omega)
        rw [this, vu]
        by_cases c : i.val = shell
        · rw [if_pos c, if_pos (by omega), hA c]; rw [if_neg (by omega)] at ha; omega
        · rw [if_neg c, zero_mul, add_zero]; exact ⟨ha.trans (if_congr (by omega) rfl rfl), b⟩
      step as ⟨z, ez⟩
      step as ⟨z', ez'⟩
      have a1 := add z lo _ (fun c => by rw [← c, low, nats_get _ _ (by simp; omega), ez]) h1 h3.1
      have a2 := add z' hi _ (fun c => by rw [← c, high, nats_get _ _ (by simp; omega), ez']) h2 h3.2
      refine ⟨_, rfl, a1.1, a2.1, ⟨a1.2, a2.2⟩, ?_⟩
      rw [er, Slice.set_val_eq]
      refine (h4.set q2.val y1 y2).congr fun p _ => ?_
      by_cases c : p = q2.val
      · have := hcastU u (by rw [vu]; split <;> omega)
        rw [c, Function.update_self, if_pos (by omega), show q2.val - (L.bits + 17) = i.val by omega, ← Int.cast_natCast, this, vu]
        split <;> simp
      · rw [Function.update_of_ne c]; exact if_congr (by omega) rfl rfl
    · rintro it it' ⟨r, lo, hi⟩ e ⟨h1, h2, h3, h4⟩
      simp only [relation.shell_loop.body, e, bind_tc_ok]
      rw [vn'] at h1 h2 h4
      exact (spec_ok _).2 ⟨_, rfl, h1.trans (if_pos ls), h2.trans (if_pos ls), h3, h4⟩
  step with loop as ⟨r, lo, hi, h1, h2, h3, h4⟩
  step as ⟨y, y1, y2⟩
  have l := h4.1
  step as ⟨r', er⟩
  refine ⟨h1, h2, h3, ?_⟩
  rw [er, Slice.set_val_eq, ← P.2.2.2.2.2.2.2.1]
  refine h4.set _ y1 (y2.trans ?_)
  rw [← Int.cast_natCast, hcastU top (by rw [vt]; split <;> omega), vt]
  split <;> simp

end Refine.GlazeJoined.Prover
