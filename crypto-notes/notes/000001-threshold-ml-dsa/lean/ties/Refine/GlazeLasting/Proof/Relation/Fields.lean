import Refine.GlazeLasting.Proof.Relation.Masks
import Refine.GlazeJoined.Proof.Prove.Close
/-! # The loops of the witness -/
noncomputable section
namespace Refine.GlazeLasting.Prover
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight rounded roundedUp)
open Glaze.Argument (After Fps used eval many sample)
open glaze_proof.field (Fp)
open Rust.Scalar
open GlazeJoined hiding Sizes blockDigest testChallenge treeLeaf treeNode combinations points positions point wanted whole solved combined leafValues check Sealed sealing grown Held onCap reopen commit finish Input laws opening closing leafDigest testMatrix trials verify Block Leaf masks commitBlock salt less leaves witness prove input blockOf leafOf InputOk LeafOk failOf Verifies Proves Placed
open GlazeJoined.Prover Argue Merged GlazeLasting.Relation
attribute [local irreducible] Glaze.Runs

theorem group_spec (k : Usize) (h : k.val < 9) : Array.index_usize relation.GROUPS k ⦃ r => r.val = GlazeJoined.Prover.sizeOf k.val ⦄ := Rel.group_spec k h
theorem norm_eq : relation.witness_loop1 = glaze_joined.relation.witness_loop1 := rfl
theorem room_eq : relation.witness_loop2 = glaze_joined.relation.witness_loop3 := rfl
theorem linked_spec {s} (hs : InputOk s) (w : Slice Fp) {g} (hw : Has w.val 2096 g) : relation.linked s w ⦃ o => o.val = 0 ↔ ∀ j : Fin 4,
    g (264 + j) + (input s).lambda j * g 263 = (input s).link j ⦄ := by
  have P := places
  obtain ⟨-, c2, c3⟩ := Rel.words_of hs
  have l := hw.1
  unfold relation.linked relation.linked_loop
  refine index_loop _ (fun k (o : U64) => o.val = 0 ↔ ∀ j : Fin 4, j.val < k → g (264 + j) + (input s).lambda j * g 263 = (input s).link j) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · rintro j it it' o hj e h
    have hj : j.val < 4 := hj
    let J : Fin 4 := ⟨j.val, hj⟩
    simp only [relation.linked_loop.body, e, lift, bind_tc_ok]
    step as ⟨i, ei⟩
    step as ⟨x, ex⟩
    step as ⟨y, ey⟩
    step as ⟨z, ez⟩
    have hx := ex ▸ hw.get (i := i.val) (by omega)
    have hz := ez ▸ hw.get (i := relation.at.E.val) (by omega)
    step with Glaze.mul_spec y z (c2 y (by rw [ey]; simp)) hz.1 as ⟨u, u1, u2⟩
    step with Glaze.add_spec x u hx.1 u1 as ⟨v, v1, v2⟩
    step as ⟨t, et⟩
    step with Glaze.sub_spec v t v1 (c3 t (by rw [et]; simp)) as ⟨c, cc, vc⟩
    step with Glaze.to_u64_spec c cc as ⟨a, ea⟩
    refine ⟨_, rfl, ?_⟩
    have one : a.val = 0 ↔ g (264 + J) + (input s).lambda J * g 263 = (input s).link J := by
      rw [ea, ZMod.val_eq_zero, vc, v2, u2, hx.2, hz.2, sub_eq_zero, show i.val = 264 + J by simp only [J]; omega, P.2.2.2.2.1, ey, et]
      exact Eq.congr (congrArg _ (congrArg (· * _) (fourOf_get _ J).symm)) (fourOf_get _ J).symm
    rw [or_zero, h, one]
    refine ⟨fun ⟨p, q⟩ n hn => ?_, fun p => ⟨fun n hn => p n (by omega), p J (by simp [J])⟩⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hn with c | c
    · exact p n c
    · rwa [show n = J from Fin.ext c]
  · rintro it it' o e h
    simp only [relation.linked_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h.trans ⟨fun p j => p j j.2, fun p j _ => p j⟩⟩
theorem leaf_loop (w leaf : Fps) {g E} (hw : Has w.val 2096 g) (hl : Holds leaf.val E ∧ leaf.val.length = 264) :
    relation.witness_loop0 ⟨0#usize, relation.LEAF⟩ ⟨w⟩ ⟨leaf⟩ ⦃ r =>
      Has r.val.val 2096 ((leafEntries.zip E).foldl (fun d y => Function.update d y.1 y.2) g) ⦄ := by
  have P := places
  have lz : (leafEntries.zip E).length = 264 := by rw [List.length_zip, leaf_len, ← hl.1.length, hl.2]; rfl
  unfold relation.witness_loop0
  refine index_loop _ (fun k (r : zeroize.Zeroizing Fps) => Has r.val.val 2096 (((leafEntries.zip E).take k).foldl (fun d y => Function.update d y.1 y.2) g))
    _ _ _ _ (by simp) hw ?_ ?_
  · rintro i it it' ⟨r⟩ hi e h
    simp only [relation.witness_loop0.body, e, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
    have l1 := h.1
    step as ⟨x, ex⟩
    step with Rel.leaf_entry_spec i (by omega) as ⟨p, ep, bp⟩
    step as ⟨_, bk, _, eb⟩
    refine ⟨_, rfl, ?_⟩
    rw [take_succ' _ _ (by omega), List.foldl_concat, List.getElem_zip, eb]
    have := h.set p.val (ex ▸ hl.1.canon (by omega)) (ex ▸ hl.1.get (by omega))
    rwa [ep, getElem!_pos _ _ (by rw [leaf_len]; omega), List.getD_eq_getElem _ _ (by rw [← hl.1.length]; omega), ← getElem!_pos leafEntries,
      ← ep, ← alloc.vec.Vec.set_val_eq, ep, getElem!_pos leafEntries] at this
  · rintro it it' r e h
    simp only [relation.witness_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by omega)] at h⟩
theorem phi_loop (w c f : Fps) (part : Fp) {g C Φ} (hw : Has w.val 2096 g) (hc : Has c.val 256 C) (hf : Has f.val 256 Φ) (hp : Canon part) :
    relation.witness_loop3 ⟨0#usize, 128#usize⟩ ⟨w⟩ c ⟨f⟩ part ⦃ r => Has r.val.val 2096 fun p => if 131 ≤ p ∧ p < 259 then
      (C (p - 131) * Φ (255 - (p - 131)) + C (255 - (p - 131)) * Φ (p - 131)) * fp part else g p ⦄ := by
  have P := places
  unfold relation.witness_loop3
  refine index_loop _ (fun k (r : zeroize.Zeroizing Fps) => Has r.val.val 2096 fun p => if 131 ≤ p ∧ p < 131 + k then
    (C (p - 131) * Φ (255 - (p - 131)) + C (255 - (p - 131)) * Φ (p - 131)) * fp part else g p) _ _ _ _ (by simp)
    (hw.congr fun p _ => (if_neg (by simp)).symm) ?_ ?_
  · rintro i it it' ⟨r⟩ hi e h
    have hi : i.val < 128 := hi
    simp only [relation.witness_loop3.body, e, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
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
    · rw [c, Function.update_self, if_pos (by omega), s2, u2, v2, c1.2, c2.2, c3.2, c4.2, ej, ek, show p.val - 131 = i.val by omega]
    · rw [Function.update_of_ne c]; exact if_congr (by omega) rfl rfl
  · rintro it it' r e h
    simp only [relation.witness_loop3.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem shell_spec (s : relation.Statement) (x : relation.Pre) (w : Slice Fp) {g} (hw : Has w.val 2096 g) :
    let first := ((leafOf x).j.1 + (input s).shifts.1) % 32
    let shell := if first = 31 then 31 + ((leafOf x).j.2 + (input s).shifts.2) % 32 else first
    relation.shell s x w ⦃ p r => p.1.val = low[shell]! ∧ p.2.val = high[shell]! ∧ Low32 p.1 p.2 ∧
      Has r.val 2096 (Function.update (fun p => if 595 + 17 ≤ p ∧ p < 595 + 80 then if p - (595 + 17) = shell then 1 else 0 else g p) 261
        (if first = 31 then 1 else 0)) ⦄ := by
  intro first shell
  have P := places
  unfold relation.shell
  rw [Rel.equal_eq]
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
  step with group_spec relation.SHELL (by omega) as ⟨n, en⟩
  have vn' : n.val = 63 := by rw [en, P.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; rfl
  have loop : relation.shell_loop ⟨0#usize, n⟩ w named 0#i64 0#i64 ⦃ r lo hi => lo.val = low[shell]! ∧ hi.val = high[shell]! ∧
      Low32 lo hi ∧
      Has r.val 2096 fun p => if 595 + 17 ≤ p ∧ p < 595 + 80 then if p - (595 + 17) = shell then 1 else 0 else g p ⦄ := by
    unfold relation.shell_loop
    refine index_loop _ (fun j (r : Slice Fp × I64 × I64) => (r.2.1.val = if shell < j then (low[shell]! : ℤ) else 0) ∧
      (r.2.2.val = if shell < j then (high[shell]! : ℤ) else 0) ∧ Low32 r.2.1 r.2.2 ∧
      Has r.1.val 2096 fun p => if 595 + 17 ≤ p ∧ p < 595 + 17 + j then if p - (595 + 17) = shell then 1 else 0 else g p) _ _ _ _ (by simp)
      ⟨by simp, by simp, by simp [Low32], hw.congr fun p _ => (if_neg (by simp)).symm⟩ ?_ ?_
    · rintro i it it' ⟨r, lo, hi⟩ hi' e ⟨h1, h2, h3, h4⟩
      dsimp only at h1 h2 h3 h4
      simp only [relation.shell_loop.body, e, lift, bind_tc_ok, Rel.equal_eq]
      step with equal_spec (UScalar.hcast .I64 i) named as ⟨u, eu⟩
      have vu : u.val = if i.val = shell then 1 else 0 := by rw [eu, hcastS _ (by omega), vn]; exact if_congr (by omega) rfl rfl
      step as ⟨y, y1, y2⟩
      step with Rel.first_bit_spec' relation.SHELL (by omega) as ⟨q, eq⟩
      have vq : q.val = 17 := by rw [eq, P.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; rfl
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
        rw [c, Function.update_self, if_pos (by omega), show q2.val - (595 + 17) = i.val by omega, ← Int.cast_natCast, this, vu]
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
theorem reach_spec (n : relation.Numbers) (hn : 0 < n.n1.val ∧ n.n1.val < 2 ^ 32 ∧ 0 < n.slack.val ∧ n.slack.val < 2 ^ 32) (k : Usize)
    (hk : k.val < 9 ∧ k.val ≠ 1) : relation.reach n k ⦃ r => r.val = reachOf n.n1.val n.slack.val k.val ∧ r.val < 2 ^ 40 ⦄ := by
  unfold relation.reach reachOf
  simp only [lift, bind_tc_ok]
  split
  · have := hcastU n.n1 (by omega)
    generalize IScalar.hcast .U64 n.n1 = u at this
    step as ⟨y, hy⟩
    rw [if_pos (by assumption)]; omega
  · have := hcastU n.slack (by omega)
    generalize IScalar.hcast .U64 n.slack = u at this
    step as ⟨y, hy⟩
    rw [if_neg (by omega), if_pos (by assumption)]; omega
  · rw [if_neg (by assumption), if_neg (by assumption)]
    step with group_spec k hk.1 as ⟨c, hc⟩
    have b : c.val ≤ 33 := hc ▸ (first_succ _ hk.1).2.2.1 hk.2
    step as ⟨x, hx⟩
    have p : 2 ^ c.val ≤ 2 ^ 33 := Nat.pow_le_pow_right (by norm_num) b
    have : x.val = 2 ^ c.val := by rw [hx, Nat.shiftLeft_eq, one_mul, Nat.mod_eq_of_lt]; simp only [U64.size, U64.numBits, UScalarTy.numBits]; omega
    have := Nat.one_le_two_pow (n := c.val)
    step as ⟨y, hy⟩
    rw [← hc]; omega
theorem put_bits (w : Fps) {g} (hw : Has w.val 2096 g) (b : Std.Array U8 33#usize) (k n : Usize) (hk : k.val < 9 ∧ k.val ≠ 1)
    (hn : n.val = GlazeJoined.Prover.sizeOf k.val) : relation.witness_loop4_loop0 ⟨0#usize, n⟩ ⟨w⟩ ⟨b⟩ k ⦃ r => Has r.val.val 2096 fun p =>
      if 595 + firstOf k.val ≤ p ∧ p < 595 + firstOf k.val + n.val then ((nats b.val)[p - (595 + firstOf k.val)]! : F) else g p ⦄ := by
  have P := places
  have s := first_succ _ hk.1
  have big := usize_big
  unfold relation.witness_loop4_loop0
  refine index_loop _ (fun j (r : zeroize.Zeroizing Fps) => Has r.val.val 2096 fun p =>
    if 595 + firstOf k.val ≤ p ∧ p < 595 + firstOf k.val + j then ((nats b.val)[p - (595 + firstOf k.val)]! : F) else g p) _ _ _ _ (by simp)
    (hw.congr fun p _ => (if_neg (by simp)).symm) ?_ ?_
  · rintro i it it' ⟨r⟩ hi e a
    simp only [relation.witness_loop4_loop0.body, e, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
    have := s.2.2.1 hk.2
    step as ⟨x, ex⟩
    step as ⟨y, y1, y2⟩
    step with Rel.first_bit_spec' k (by omega) as ⟨v, ev⟩
    replace ev : v.val = firstOf k.val := ev
    step as ⟨q, eq⟩
    step as ⟨p, ep⟩
    have l1 := a.1
    step as ⟨_, bk, _, eb⟩
    refine ⟨_, rfl, ?_⟩
    rw [eb]
    refine (Has.vset a p y1 y2).congr fun m _ => ?_
    by_cases c : m = p.val
    · rw [c, Function.update_self, if_pos (by omega), show p.val - (595 + firstOf k.val) = i.val by omega, nats_get _ _ (by simp; omega), ← ex]; simp
    · rw [Function.update_of_ne c]; exact if_congr (by omega) rfl rfl
  · rintro it it' r e a
    simp only [relation.witness_loop4_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, a⟩
/-- After the groups below k: the other places keep their values, and each group whose value is small holds its bits. -/
def Wrote5 (N S : ℤ) (v : List ℤ) (g : ℕ → F) (k : ℕ) (w : List Fp) : Prop := ∃ g', Has w 2096 g' ∧
  (∀ p, p < 595 ∨ 595 + 17 ≤ p ∧ p < 595 + 80 → g' p = g p) ∧ ∀ m < k, m ≠ 1 → |v[m]!| < 2 ^ 62 → ∀ i < GlazeJoined.Prover.sizeOf m,
    g' (595 + firstOf m + i) = (split (reachOf N S m) (GlazeJoined.Prover.sizeOf m) v[m]!).1[i]!
theorem bits_loop (n : relation.Numbers) (hn : 0 < n.n1.val ∧ n.n1.val < 2 ^ 32 ∧ 0 < n.slack.val ∧ n.slack.val < 2 ^ 32)
    (w : Fps) {g} (hw : Has w.val 2096 g) (off : U64) (v : Std.Array I64 9#usize) (b : Std.Array U8 33#usize) (c : Usize) (hc : c.val = 9) :
    relation.witness_loop4 ⟨0#usize, c⟩ n.m0 n.m1 n.b n.constant n.slack n.n1 ⟨w⟩ off ⟨v⟩ ⟨b⟩ ⦃ r o =>
      Wrote5 n.n1.val n.slack.val (ints v.val) g 9 r.val.val ∧
      (o.val = 0 ↔ off.val = 0 ∧ ∀ m < 9, m ≠ 1 → (split (reachOf n.n1.val n.slack.val m) (GlazeJoined.Prover.sizeOf m) (ints v.val)[m]!).2 = 0) ⦄ := by
  have P := places
  unfold relation.witness_loop4
  refine index_loop _ (fun k (r : zeroize.Zeroizing Fps × U64 × zeroize.Zeroizing (Std.Array U8 33#usize)) =>
    Wrote5 n.n1.val n.slack.val (ints v.val) g k r.1.val.val ∧
    (r.2.1.val = 0 ↔ off.val = 0 ∧ ∀ m < k, m ≠ 1 → (split (reachOf n.n1.val n.slack.val m) (GlazeJoined.Prover.sizeOf m) (ints v.val)[m]!).2 = 0)) _ _ _ _ (by simp)
    ⟨⟨g, hw, fun _ _ => rfl, nofun⟩, by simp⟩ ?_ ?_
  · rintro k it it' ⟨⟨r⟩, o, ⟨a⟩⟩ hk e ⟨⟨g', g1, g2, g3⟩, h2⟩
    simp only [relation.witness_loop4.body, e, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
    dsimp only at g1 h2
    split
    · have k1 : k.val ≠ 1 := by scalar_tac
      have s := first_succ k.val (by omega)
      have := s.2.2.1 k1
      step as ⟨x, ex⟩
      have vx : (ints v.val)[k.val]! = x.val := by rw [ints_get _ _ (by simp; omega), ex]
      step with reach_spec n hn k ⟨by omega, k1⟩ as ⟨R, eR, bR⟩
      step with group_spec k (by omega) as ⟨m, em⟩
      step as ⟨u, bk, u1, u2, u3⟩
      step with split_spec x R u bR (by omega) as ⟨z, y, y1, _, y3, y4⟩
      step with group_spec k (by omega) as ⟨m', em'⟩
      step with put_bits r g1 (bk y) k m' ⟨by omega, k1⟩ em' as ⟨r', hr⟩
      have ly : y.val.length = m.val := y1.trans u2
      rw [u2, em, eR] at y3 y4
      refine ⟨_, rfl, ⟨_, hr, fun p hp => ?_, fun j hj j1 hv i hi => ?_⟩, ?_⟩
      · have : k.val = 0 ∨ firstOf 2 ≤ firstOf k.val := by
          rcases Nat.lt_or_ge 1 k.val with c | c
          · exact .inr (first_mono 1 (by omega) _ (by omega) c)
          · omega
        have f0 : firstOf 0 = 0 ∧ GlazeJoined.Prover.sizeOf 0 = 17 ∧ firstOf 2 = 80 := by decide
        rw [if_neg (by rcases this with c | c <;> [rw [em', c]; skip] <;> omega), g2 p hp]
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c | rfl
        · have := first_mono j (by omega) k.val (by omega) c; have := first_succ j (by omega)
          rw [if_neg (by omega)]; exact g3 j c j1 hv i hi
        · rw [if_pos (by omega), Nat.add_sub_cancel_left, vx, ← y4 (vx ▸ hv), u3, Glaze.Argument.setSlice_zero _ _ (by rw [a.property]; show _ ≤ 33; omega),
            nats_get _ _ (by rw [List.length_append]; omega), nats_get _ _ (by omega), List.getElem_append_left]
      · dsimp only
        rw [or_zero, h2, y3, ← vx, and_assoc]
        refine and_congr_right fun _ => ⟨fun ⟨p, q⟩ j hj j1 => ?_, fun p => ⟨fun j hj => p j (by omega), p _ (by omega) k1⟩⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c | rfl
        exacts [p j c j1, q]
    · have k1 : k.val = 1 := by scalar_tac
      refine (spec_ok _).2 ⟨_, rfl, ⟨g', g1, g2, fun j hj j1 => g3 j (by omega) j1⟩, h2.trans (and_congr_right fun _ => ?_)⟩
      exact ⟨fun p j hj j1 => p j (by omega) j1, fun p j hj => p j (by omega)⟩
  · rintro it it' ⟨r, o, a⟩ e h
    simp only [relation.witness_loop4.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hc] at h; exact h⟩

end Refine.GlazeLasting.Prover
