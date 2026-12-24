import Refine.GlazeLasting.Proof.Relation.Transcript
import Refine.GlazeJoined.Proof.Prove.Key
/-! # The values to which a block commits, and its leaves -/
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

theorem places : relation.at.HELD.val = 810 ∧ relation.at.PAD.val = 128 ∧ relation.at.RADIUS.val = 129 ∧ relation.at.PHI.val = 131 ∧
    relation.at.E.val = 263 ∧ relation.at.LAST.val = 259 ∧ relation.at.N1.val = 260 ∧ relation.at.TOP.val = 261 ∧ relation.at.MU.val = 264 ∧
    relation.at.Y.val = 268 ∧ relation.LEAF.val = 264 ∧ relation.LATER.val = 133 ∧ relation.at.BITS.val = 595 ∧ relation.SHELL.val = 1 ∧
    relation.at.END.val = 2096 := by
  obtain ⟨-, a, b, c, -, d, e, f, g, h, -, -, i, j, -, k, l, m, n, o, -⟩ := Rel.places_val
  exact ⟨a, b, c, d, e, f, g, h, i, j, l, m, k, n, o⟩
theorem bits_eq : relation.BITS = ok 215#usize := Rel.constants.2.2.2.2.2.2.2.1
theorem leaf_len : leafEntries.length = 264 := by simp [leafEntries]
theorem leaf_nodup : leafEntries.Nodup := by decide +kernel
theorem later_len : laterEntries.length = 133 := by simp [laterEntries]

/-- The values A from place a on, and g elsewhere. -/
def patch (A : List F) (a : ℕ) (g : ℕ → F) (p : ℕ) : F := if a ≤ p ∧ p < a + A.length then A.getD (p - a) 0 else g p
theorem patch_nil (a g) : patch [] a g = g := funext fun p => if_neg (by simp)
theorem getD_app (A B : List F) (p : ℕ) : (A ++ B).getD p 0 = if p < A.length then A.getD p 0 else B.getD (p - A.length) 0 := by
  split
  · exact List.getD_append _ _ _ _ ‹_›
  · exact List.getD_append_right _ _ _ _ (by omega)
theorem patch_push {v n A a g} (h : Has v n (patch A a g)) {i : ℕ} (hi : i = a + A.length) {x : Fp} {y : F} (c : Canon x) (e : fp x = y) :
    Has (v.set i x) n (patch (A ++ [y]) a g) := by
  refine (h.set i c e).congr fun p _ => ?_
  by_cases k : p = i
  · rw [k, Function.update_self, patch, if_pos (by simp; omega), getD_app, if_neg (by omega), show i - a - A.length = 0 by omega]; rfl
  · rw [Function.update_of_ne k, patch, patch, List.length_append, List.length_singleton, getD_app]
    split_ifs <;> first | rfl | omega
/-- The bits of the first k coefficients of kappa. -/
def held (κ : List ℤ) (k : ℕ) : List F := (((keyBits κ).take k).flatMap (·.1)).map Nat.cast
theorem held_len (κ : List ℤ) (k : ℕ) (hk : k ≤ 128) : (held κ k).length + 4 = (reach k).1 := by
  have := keyFront_len ⟨[], [], κ, 0⟩ k hk
  simp only [keyFront, List.length_append, List.length_ofFn] at this
  rw [← this, add_comm]; rfl
theorem held_all (κ : List ℤ) : held κ 128 = ((keyBits κ).flatMap (·.1)).map Nat.cast := by rw [held, List.take_of_length_le (by simp [keyBits])]

theorem hold_spec (κ : Std.Array I32 128#usize) (v : Slice Fp) {n g} (hv : Has v.val n g) (hn : 2096 ≤ n) : relation.hold κ v ⦃ o w =>
    (o.val = 0 ↔ InRange (ints κ.val)) ∧ Has w.val n (patch (held (ints κ.val) 128) 810 (patch (hat (ints κ.val)) 0 g)) ⦄ := by
  have big := usize_big
  have lv := hv.1
  have front : ∀ {β : Type} (k : zeroize.Zeroizing Fps → Result β) (post : β → Prop), (∀ z : zeroize.Zeroizing Fps, z.val.val.length = 256 → Words z.val.val →
      (z.val.val.take 128).map fp = hat (ints κ.val) → k z ⦃ post ⦄) → (glaze_joined.relation.kappa_hat κ >>= k) ⦃ post ⦄ :=
    fun k post h => spec_bind (kappa_hat_spec κ) fun z ⟨a, b, c⟩ => h z a b c
  unfold glaze_joined.relation.kappa_hat at front
  simp only [bind_assoc_eq] at front
  unfold relation.hold
  rw [Rel.whole_eq, Rel.residues_eq, Rel.at_roots_eq]
  refine front _ _ fun z z1 z2 z3 => ?_
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
  step as ⟨u, bk, u1, u2, u3⟩
  step as ⟨w, w1, w2⟩
  step as ⟨w', ew⟩
  have lz : (z.val.val.take 128).length = 128 := by rw [List.length_take, z1]; rfl
  have h0 : Has (bk w').val n (patch (hat (ints κ.val)) 0 g) := by
    rw [u3, ew, w1]
    have e : v.val.setSlice! 0 (z.val.val.take 128) = z.val.val.take 128 ++ v.val.drop (z.val.val.take 128).length :=
      Glaze.Argument.setSlice_zero _ _ (by omega)
    have k := Has.of (Holds.append ⟨fun w m => z2 w (List.mem_of_mem_take m), z3⟩ (hv.holds.drop (z.val.val.take 128).length))
    rw [← e, lz, List.length_append, hat_len, List.length_drop, List.length_map, List.length_range, show 128 + (n - 128) = n by omega] at k
    refine k.congr fun p hp => ?_
    rw [getD_app, patch, hat_len, Nat.sub_zero]
    split_ifs with a b c
    · rfl
    · omega
    · omega
    · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_drop, List.getElem_map, List.getElem_range]; exact congrArg g (by omega)
  generalize bk w' = v0 at h0
  generalize patch (hat _) 0 g = g0 at h0
  generalize Array.repeat 16#usize 0#u8 = a0
  unfold relation.hold_loop0
  refine index_loop _ (fun k (x : Slice Fp × zeroize.Zeroizing (Std.Array U8 16#usize) × U64) => Has x.1.val n (patch (held (ints κ.val) k) 810 g0) ∧
    (x.2.2.val = 0 ↔ ∀ p ∈ (keyBits (ints κ.val)).take k, p.2 = 0)) _ _ _ _ (by simp) ⟨by simpa [held, patch_nil] using h0, by simp⟩ ?_ ?_
  · rintro t it it' ⟨w, ⟨a⟩, o⟩ ht e ⟨hw, ho⟩
    have ht : t.val < 128 := ht
    dsimp only at hw ho
    simp only [relation.hold_loop0.body, e, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (Rel.digits_spec t ht) ?_
    rintro ⟨p, m, B⟩ ⟨ep, em, eB⟩
    dsimp only at ep em eB
    have rb : (reach t.val).1 + (reach t.val).2.1 ≤ 1290 ∧ (reach t.val).2.1 ≤ 16 ∧ (reach t.val).2.2 ≤ 29524 := by unfold reach; split <;> simp <;> omega
    have hl := held_len (ints κ.val) t.val ht.le
    simp only [uncurry_apply_pair]
    step as ⟨x, ex⟩
    have := bnd32 x; have c64 := cast64 x
    step as ⟨y, ey⟩
    have cB := hcastU B (by omega)
    generalize IScalar.hcast .U64 B = B' at cB
    step as ⟨R, eR⟩
    step as ⟨q, bk, q1, q2, q3⟩
    step with split_spec y R q (by omega) (by omega) as ⟨z, c, c1, _, c3, c4⟩
    have lc : c.val.length = m.val := c1.trans q2
    have vy : y.val = (ints κ.val)[t.val]! + (reach t.val).2.2 := by rw [ey, c64, eB, ex, ints_get]
    replace c4 := c4 (by rw [abs_lt]; omega)
    rw [q2, em, show R.val = 2 * (reach t.val).2.2 by omega, vy] at c3 c4
    have inner : relation.hold_loop0_loop0 ⟨0#usize, m⟩ w ⟨bk c⟩ p ⦃ w' => Has w'.val n (patch (held (ints κ.val) t.val ++ (nats c.val).map Nat.cast) 810 g0) ⦄ := by
      unfold relation.hold_loop0_loop0
      refine index_loop _ (fun i (w' : Slice Fp) => Has w'.val n (patch (held (ints κ.val) t.val ++ ((nats c.val).take i).map Nat.cast) 810 g0)) _ _ _ _
        (by simp) (by simpa using hw) ?_ ?_
      · rintro i it it' w' hi e a'
        have := a'.1
        simp only [relation.hold_loop0_loop0.body, e, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
        step as ⟨β, eβ⟩
        step as ⟨φ, φ1, φ2⟩
        step as ⟨j, ej⟩
        step as ⟨s, es⟩
        have vβ : β.val = (nats c.val)[i.val]'(by simp [nats]; omega) := by
          rw [eβ]; simp only [q3, Glaze.Argument.setSlice_zero a.val c.val (by rw [a.property]; show _ ≤ 16; omega), nats, List.getElem_map]
          rw [List.getElem_append_left]
        refine ⟨_, rfl, ?_⟩
        rw [take_succ' _ _ (by simp [nats]; omega), List.map_append, ← List.append_assoc, ← vβ, es, Slice.set_val_eq]
        exact patch_push a' (by simp [nats]; omega) φ1 (by simpa using φ2)
      · rintro it it' w' e a'
        simp only [relation.hold_loop0_loop0.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [nats, lc])] at a'⟩
    step with inner as ⟨w', a'⟩
    refine ⟨_, rfl, ?_, ?_⟩
    · rwa [held, keyBits_get _ _ ht, List.flatMap_append, List.flatMap_singleton, List.map_append, ← c4]
    · dsimp only
      rw [or_zero, ho, c3, keyBits_get _ _ ht]
      simp [or_imp, forall_and]
  · rintro it it' ⟨w, a, o⟩ e ⟨hw, ho⟩
    simp only [relation.hold_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [keyBits])] at ho, hw⟩
theorem zeros_has (n : Usize) : alloc.vec.from_elem Fp.Insts.CoreCloneClone Fp.ZERO n ⦃ v => Has v.val n.val 0 ⦄ :=
  spec_mono (alloc.vec.from_elem_spec _ _ n (clone_fp _)) fun v ⟨e, l⟩ => ⟨l, fun i hi => by
    rw [e, getElem!_pos _ _ (by simpa using hi), List.getElem_replicate]; exact ⟨Glaze.zero_canon, Glaze.zero_fp⟩⟩
theorem in_range_spec (κ : Std.Array I32 128#usize) : relation.in_range κ ⦃ r => r = true ↔ InRange (ints κ.val) ⦄ := by
  unfold relation.in_range
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.deref_mut, ct.open]
  step with zeros_has as ⟨v, hv⟩
  step with hold_spec κ v.slice hv places.2.2.2.2.2.2.2.2.2.2.2.2.2.2.ge as ⟨o, _, h, _⟩
  rw [← h]; scalar_tac

theorem foldlM_start {τ : Type} (h : τ → Option τ) (a b n : ℕ) (t : τ) :
    (List.range' a n).foldlM (fun t _ => h t) t = (List.range' b n).foldlM (fun t _ => h t) t := by
  induction n generalizing a b t with
  | zero => rfl
  | succ n ih => simp only [List.range'_succ, List.foldlM_cons]; exact bind_congr fun t => ih ..
/-- A loop that draws the values at the places from a to b. -/
theorem draw_loop {γ : Type} (out : mldsa.keccak.Stream × zeroize.Zeroizing Fps → γ) (body) (hb : ∀ it c v, body (it, c, v) = do
      let (o, it1) ← nextOf it
      match o with
      | none => ok (done (out (c, v)))
      | some i => do
        let (f, c1) ← glaze_proof.hash.sample_fp c
        let (_, bk) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Fp) v.val i
        ok (cont (it1, c1, (⟨bk f⟩ : zeroize.Zeroizing Fps))))
    (a b : Usize) {f j n g} (c) (hc : Gives c f j) (v : zeroize.Zeroizing Fps) (hv : Has v.val.val n g) (hab : a.val ≤ b.val ∧ b.val ≤ n) :
    Runs (loop body (⟨a, b⟩, c, v)) (many (b.val - a.val) (sample f) j) fun r y => ∃ s, r = out s ∧ y.1.length = b.val - a.val ∧
      Has s.2.val.val n (patch y.1 a.val g) ∧ Gives s.1 f y.2 := by
  rw [many, Glaze.draws_eq_foldlM, foldlM_start _ 0 a.val]
  refine Runs.index_loop body _ (fun k s p => a.val + p.1.length = k ∧ Has s.2.val.val n (patch p.1 a.val g) ∧ Gives s.1 f p.2) _ a b (c, v) ([], j) hab.1
    ⟨rfl, by rw [patch_nil]; exact hv, hc⟩ ?_ ?_
  · rintro i it it' ⟨c, ⟨v⟩⟩ ⟨V, j⟩ - hi e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    have := h2.1
    simp only [hb, e, bind_tc_ok, uncurry_apply_pair]
    refine Runs.map (Glaze.Argument.sample_fp_runs c h3) ?_
    rintro ⟨x, c1⟩ ⟨y, j1⟩ - ⟨p1, p2, p3⟩
    step as ⟨_, bk, _, eb⟩
    exact ⟨_, rfl, by simp; omega, by rw [eb, alloc.vec.Vec.set_val_eq]; exact patch_push h2 h1.symm p1 p2, p3⟩
  · rintro it it' ⟨c, v⟩ ⟨V, j⟩ e ⟨h1, h2, h3⟩
    simp only [hb, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, _, rfl, by dsimp only at h1 ⊢; omega, h2, h3⟩

variable {W L : ℕ}
theorem committed_runs {p} {S : Sizes W L} (h : Rel.Lay p S) (b : relation.Block) (s) (g : Gives s (coins cshake (blockOf b).context (blockOf b).seed) 0) :
    Runs (relation.committed p b s) (masks cshake S (blockOf b)) fun r y =>
      Holds r.1.val.val y.1 ∧ y.1.length = W * S.rows ∧ Gives r.2 (coins cshake (blockOf b).context (blockOf b).seed) y.2 := by
  have P := places
  have sz := h.known.size
  unfold relation.committed masks
  generalize coins cshake _ _ = f at g ⊢
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, bind_tc_ok, uncurry_apply_pair, core.array.Array.index_mut, core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexRangeFullSlice.index_mut, Array.to_slice_mut, alloc.vec.Vec.deref_mut, bits_eq]
  refine Runs.step ?_
  step with Rel.size_spec h as ⟨n, en⟩
  refine Runs.step ?_
  step with zeros_has n as ⟨v, hv⟩
  rw [en] at hv
  refine step₂ ?_
  step as ⟨s1, y, y1, y2, g1⟩
  refine step₂ ?_
  step with hold_spec b.kappa v.slice hv (by omega) as ⟨_, w, _, hw⟩
  have ly : y.val.length = 27 := by simpa using y1
  have yb : bytes ((Array.repeat 27#usize 0#u8).from_slice y).val = read f 0 27 := by rw [Glaze.back_val _ _ ly]; simpa using y2
  generalize (Array.repeat 27#usize 0#u8).from_slice y = A at yb
  generalize e0 : patch (held _ 128) 810 _ = g0 at hw
  let bit (i : ℕ) : F := ((number (read f 0 27)).testBit i).toNat.cast
  have bits : relation.committed_loop0 ⟨0#usize, 215#usize⟩ ⟨⟨w⟩⟩ ⟨A⟩ ⦃ r => Has r.val.val (W * S.rows) (patch ((List.range 215).map bit) 595 g0) ⦄ := by
    unfold relation.committed_loop0
    refine index_loop _ (fun k (r : zeroize.Zeroizing Fps) => Has r.val.val (W * S.rows) (patch ((List.range k).map bit) 595 g0)) _ _ _ _ (by simp)
      (by simpa [patch_nil] using hw) ?_ ?_
    · rintro i it it' ⟨r⟩ hi e a
      have hi : i.val < 215 := hi
      have := a.1
      simp only [relation.committed_loop0.body, e, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
      step as ⟨i2, e2⟩
      step as ⟨i3, e3⟩
      step as ⟨i4, e4⟩
      step as ⟨i5, e5⟩
      step as ⟨x, c1, c2⟩
      step as ⟨k, ek⟩
      step as ⟨_, bk, _, eb⟩
      refine ⟨_, rfl, ?_⟩
      rw [eb, alloc.vec.Vec.set_val_eq, List.range_succ, List.map_append]
      refine patch_push a (by simp; omega) c1 (c2.trans (congrArg _ ?_))
      rw [← yb, Glaze.Argument.number_bit, ← e2, ← e4, bytes_getD (by scalar_tac), ← e3, UScalar.cast_val_eq, and_low (k := 1) rfl, e5,
        Nat.shiftRight_eq_div_pow, pow_one, Glaze.Argument.bit_eq]
      cases i3.val.testBit i4.val <;> rfl
    · rintro it it' r e a
      simp only [relation.committed_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, a⟩
  refine Runs.step (spec_mono bits fun v5 h5 => ?_)
  have one := draw_loop id (fun x => relation.committed_loop1.body x.1 x.2.1 x.2.2) (fun _ _ _ => by
    simp only [relation.committed_loop1.body, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]; rfl) relation.at.PAD relation.at.BITS s1 g1 v5 h5 (by omega)
  rw [show relation.at.BITS.val - relation.at.PAD.val = 467 by omega, P.2.1] at one
  refine Runs.bind one ?_
  rintro _ ⟨X, j⟩ - ⟨⟨c2, v6⟩, rfl, lX, h6, g2⟩
  have l6 : v6.val.len.val = W * S.rows := (vec_len_val _).trans h6.1
  have two := draw_loop (fun x => (x.2, x.1)) (fun x => relation.committed_loop2.body x.1 x.2.1 x.2.2) (fun _ _ _ => by
    simp only [relation.committed_loop2.body, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]; rfl) relation.at.END v6.val.len c2 g2 v6 h6
    (by omega)
  rw [l6, P.2.2.2.2.2.2.2.2.2.2.2.2.2.2] at two
  show Runs (relation.committed_loop2 ⟨relation.at.END, v6.val.len⟩ c2 v6) _ _
  rw [← bind_pure (relation.committed_loop2 ..)]
  refine Runs.bind two ?_
  rintro _ ⟨Y, j'⟩ - ⟨⟨c3, v7⟩, rfl, lY, h7, g3⟩
  dsimp only at lX lY h7 g3
  have lh := held_len (ints b.kappa.val) 128 le_rfl
  replace lh : (held (ints b.kappa.val) 128).length = 1286 := by rw [show (reach 128).1 = 1290 from rfl] at lh; omega
  rw [← held_all]
  have len : (hat (blockOf b).kappa ++ X ++ (List.range 215).map bit ++ held (blockOf b).kappa 128 ++ Y).length = W * S.rows := by
    simp only [List.length_append, hat_len, lX, lY, List.length_map, List.length_range, blockOf, lh]; omega
  refine Runs.ok ⟨?_, len, g3⟩
  have := (h7.congr (g' := ((hat (blockOf b).kappa ++ X ++ (List.range 215).map bit ++ held (blockOf b).kappa 128 ++ Y).getD · 0)) fun p hp => by
    subst e0
    simp only [patch, getD_app, List.length_append, hat_len, lX, lY, List.length_map, List.length_range, blockOf, lh, Nat.sub_zero]
    split_ifs <;> first | omega | with_reducible rfl).holds
  rwa [← len, show ∀ l : List F, (List.range l.length).map (l.getD · 0) = l from fun l => by simpa using Glaze.Argument.map_range_getD l id] at this

theorem entries_spec (x : relation.Pre) (h : LeafOk x) : relation.entries x ⦃ r => Holds r.val.val (leafOf x).entries ∧ r.val.val.length = 264 ⦄ := by
  have D := dim_val
  have big := usize_big
  unfold relation.entries
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
  have loop (v : Fps) (hv : v.val = []) : relation.entries_loop ⟨0#usize, glaze_joined.short.DIM⟩ x ⟨v⟩ ⦃ p r => p = x ∧ Holds r.val.val (residues (ints x.a.val)) ⦄ := by
    unfold relation.entries_loop
    refine index_loop _ (fun k (r : zeroize.Zeroizing Fps) => Holds r.val.val (residues ((ints x.a.val).take k))) _ _ _ _ (by simp) (hv ▸ Holds.nil) ?_ ?_
    · rintro i it it' ⟨r⟩ hi e a
      have l : r.val.length ≤ 257 := by rw [a.length]; simp [residues]
      simp only [relation.entries_loop.body, e, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
      step as ⟨u, eu⟩
      have := bnd32 u
      step with Glaze.from_i64_spec _ (show |(IScalar.cast .I64 u).val| < _ by rw [cast64, abs_lt]; omega) as ⟨y, c1, c2⟩
      step as ⟨r', er⟩
      refine ⟨_, rfl, ?_⟩
      rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega), residues, List.map_append]
      exact er ▸ a.push c1 (by rw [c2, cast64, eu]; simp [ints])
    · rintro it it' r e a
      simp only [relation.entries_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, rfl, by rwa [List.take_of_length_le (by simp [D])] at a⟩
  step with loop _ (with_capacity_val _) as ⟨p, r, hp, a⟩
  subst hp
  have l : r.val.val.length = 257 := by rw [a.length]; simp [residues]
  step as ⟨j0, e0⟩
  step as ⟨f0, c0, v0⟩
  step as ⟨r1, er1⟩
  have l1 : r1.val.length = 258 := by simp [er1, l]
  step as ⟨j1, e1⟩
  step as ⟨f1, c1, v1⟩
  step as ⟨r2, er2⟩
  have l2 : r2.val.length = 259 := by simp [er2, l1]
  step as ⟨r3, er3⟩
  step with extend_spec' _ clone_fp r3 p.mu.to_slice (by simp [er3, er2, er1, l]; omega) as ⟨r4, er4⟩
  refine ⟨?_, by simp [er4, er3, er2, er1, l]⟩
  rw [er4, er3, er2, er1, List.append_assoc _ [f0], List.append_assoc _ _ [p.e], to_slice_val]
  refine (a.append (Holds.append (Holds.append (.single c0 ?_) (.single c1 ?_)) (.single (h _ (by simp)) rfl))).append (four_holds _ fun w m => h w (by simp [m]))
  · rw [v0, e0]; simp [leafOf]
  · rw [v1, e1]; simp [leafOf]
theorem salt_spec (b : relation.Block) (a : U64) : relation.salt b a ⦃ r => bytes r.val.val = salt cshake (blockOf b) a.val ⦄ := by
  unfold relation.salt
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
  step with Glaze.fed_labelled "glaze-lasting/leaf-salt" as ⟨x, h0⟩
  · decide
  · decide
  · decide
  step with Glaze.fed_string h0 b.context.to_slice (by simp) as ⟨x1, h1⟩
  step with Glaze.fed_string h1 b.seed.to_slice (by simp) as ⟨x2, h2⟩
  step with Glaze.fed_string h2 (core.num.U64.to_le_bytes a).to_slice (by simp) as ⟨x3, h3⟩
  step with Mldsa.digest32_spec x3 h3.1 as ⟨y, ey⟩
  rw [ey, Mldsa.labelled_eq _ _ h3.2]
  simp only [to_slice_val, u64_to_le]
  rfl

attribute [local irreducible] leafEntries masks in
theorem leaves_runs {p} {S : Sizes W L} (h : Rel.Lay p S) (b : relation.Block) (first : U64) (x : Slice relation.Pre) (hf : first.val + x.length < 2 ^ 64) (hx : ∀ y ∈ x.val, LeafOk y) :
    Runs (relation.leaves p b first x) (leaves cshake S (blockOf b) first.val (x.val.map leafOf)) fun r y =>
      List.Forall₂ Short r.val y ∧ y.length = x.length := by
  have sz := h.known.size
  have P := places
  unfold relation.leaves leaves
  simp only [lift, bind_tc_ok]
  refine Runs.step ?_
  step with coins_spec b.context.to_slice (by simp) b.seed as ⟨s, g⟩
  refine Runs.map (committed_runs h b s (by simpa [blockOf] using g)) ?_
  rintro ⟨⟨mask⟩, _⟩ ⟨V, j⟩ - ⟨m1, m2, -⟩
  have hm : Has mask.val (W * S.rows) (V.getD · 0) := m2 ▸ Has.of m1
  have l1 := hm.1
  simp only [uncurry_apply_pair]
  unfold relation.leaves_loop0
  let D (p : Leaf × ℕ) := leafDigest cshake (blockOf b).context (first.val + p.2) (salt cshake (blockOf b) (first.val + p.2))
    (less (placed (leafEntries.zip p.1.entries)) (V.getD · 0) leafEntries)
  refine index_loop _ (fun k (r : alloc.vec.Vec Digest) => List.Forall₂ Short r.val (((x.val.map leafOf).zipIdx.take k).map D)) _ _ _ _ (by simp)
    .nil ?_ ?_
  · intro k it it' r hk e a
    have hk : k.val < x.val.length := by simpa using hk
    have lr : r.val.length ≤ k.val := by rw [a.length_eq]; simp
    have := x.property
    simp only [relation.leaves_loop0.body, e, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
    step as ⟨u0, ep⟩
    step with entries_spec u0 (hx u0 (ep ▸ List.getElem_mem hk)) as ⟨z, z1, z2⟩
    have le : leafEntries.length = (leafOf u0).entries.length := by rw [leaf_len, ← z1.length, z2]
    have inner : relation.leaves_loop0_loop0 ⟨0#usize, relation.LEAF⟩ ⟨mask⟩ z ⦃ v =>
        Holds v.val.val (less (placed (leafEntries.zip (leafOf u0).entries)) (V.getD · 0) leafEntries) ⦄ := by
      unfold relation.leaves_loop0_loop0
      refine index_loop _ (fun n (v : zeroize.Zeroizing Fps) => Has v.val.val 264 fun i =>
        (leafOf u0).entries.getD i 0 - if i < n then V.getD leafEntries[i]! 0 else 0) _ _ _ _ (by simp)
        ((show Has _ 264 _ from z2 ▸ z1.length ▸ Has.of z1).congr fun _ _ => by simp) ?_ ?_
      · rintro i it it' ⟨v⟩ hi e a
        have := a.1
        simp only [relation.leaves_loop0_loop0.body, e, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
        step as ⟨u, bk, eu, eb⟩
        step with Rel.leaf_entry_spec i (by omega) as ⟨q, eq, bq⟩
        step as ⟨w, ew⟩
        have hu := eu ▸ a.get (i := i.val) (by omega); have hw := ew ▸ hm.get (i := q.val) (by omega)
        step with Glaze.sub_assign_spec u w hu.1 hw.1 as ⟨y, y1, y2⟩
        refine ⟨_, rfl, ?_⟩
        rw [eb]
        refine (Has.vset a i y1 y2).congr fun n _ => ?_
        by_cases c : n = i.val
        · rw [c, Function.update_self, hu.2, hw.2, if_neg (by omega), if_pos (by omega), sub_zero, eq]
        · rw [Function.update_of_ne c]; exact congrArg _ (if_congr (by omega) rfl rfl)
      · intro it it' v e a
        simp only [relation.leaves_loop0_loop0.body, e, bind_tc_ok]
        refine (spec_ok _).2 ⟨_, rfl, Holds.of_get (by simp [less, leaf_len, a.1]) fun i hi => ⟨(a.2 i (a.1 ▸ hi)).1, ?_⟩⟩
        rw [a.1] at hi
        rw [(a.2 i hi).2]
        dsimp only
        rw [if_pos (by omega), less, List.getD_eq_getElem (List.map _ _) _ (by simpa [leaf_len] using hi), List.getElem_map,
          ← getElem!_pos, placed, fold_zip _ _ _ leaf_nodup le i (by rwa [leaf_len])]
    step with inner as ⟨v, hv⟩
    have c := usize_cast_u64 k
    have en : (core.num.U64.wrapping_add first (UScalar.cast .U64 k)).val = first.val + (UScalar.cast .U64 k).val := by
      rw [core.num.U64.wrapping_add_val_eq, Nat.mod_eq_of_lt (by simp only [Slice.length] at hf; simp [UScalar.size, U64.size, U64.numBits]; omega)]
    generalize core.num.U64.wrapping_add first _ = n at en
    step with salt_spec b n as ⟨t, et⟩
    step with Rel.leaf_digest_spec h b.context.to_slice (by simp) n t.val _ _ (by rw [deref_val]; exact hv) as ⟨d, hd⟩
    step as ⟨r', er⟩
    refine ⟨_, rfl, ?_⟩
    rw [take_succ' _ _ (by simpa using hk), List.map_append, er]
    refine List.rel_append a (.cons ?_ .nil)
    simp only [D, List.getElem_zipIdx, List.getElem_map, zero_add, ← ep, ← c, ← en]
    rw [et] at hd
    simpa [blockOf, ep] using hd
  · intro it it' r e a
    simp only [relation.leaves_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at a, by simp⟩

end Refine.GlazeLasting.Prover
