import Refine.GlazeSamples.Proof.Setup.Keys.HoldSmall
import Refine.GlazeSamples.Proof.Setup.Keys.Small
/-! # The trees at a verifier -/
noncomputable section
namespace Refine.GlazeSamples.Keys.Own.Holding
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting_samples Classical Finset
open Common (Bytes)
open GlazeLasting.Trees (sec_deref sec_mut sec_new sl_at sl_up vec_at vec_mut get_set)
open MoulinUnaided.Ring (big wrap_eq big_add mul_i64_spec less_spec Mask)
open moulin_mpc.ring.int192 (I192)
open _root_.Refine.GlazeSamples.Leaves.Own (add32 sub32 mul32)
open _root_.Refine.GlazeSamples.Tie.Weighing (q2_lt lanes4)
open GlazeLasting.Setup.Turns (zd zm zn filled slice_range)
open GlazeLasting.Trees (Grown title)
open GlazeJoined (cut)
open Glaze (Runs strs)
open _root_.Refine.GlazeSamples.Tags (Holds)

instance : Inhabited setup.leaves.Sums := ⟨⟨alloc.vec.Vec.new _, alloc.vec.Vec.new _⟩⟩
instance : Inhabited glaze_lasting.trees.Punctured := ⟨⟨alloc.vec.Vec.new _, alloc.vec.Vec.new _⟩⟩
theorem c20 : params.COLUMNS.val = 20 := by simp [params.COLUMNS]
/-- Twenty punctured trees of depth b. -/
def Punct (p : glaze_lasting.trees.Punctured) (b : ℕ) (D : List ℕ) (P : Bytes) : Prop := nats p.digits.val = D ∧ p.digits.val.length = 20 ∧
  (∀ x ∈ p.digits.val, x.val < 2 ^ b) ∧ bytes p.paths.val = P ∧ p.paths.val.length = 32 * b * 20
theorem Punct.at {p b D P} (h : Punct p b D P) {c} (hc : c < 20) : p.digits.val[c]!.val = D[c]! ∧ D[c]! < 2 ^ b := by
  obtain ⟨rfl, l, f, -⟩ := h
  have e : p.digits.val[c]!.val = (nats p.digits.val)[c]! := by rw [getElem!_pos _ c (by omega), getElem!_pos _ c (by simp; omega)]; simp [nats]
  exact ⟨e, e ▸ f _ (by rw [getElem!_pos _ c (by omega)]; exact List.getElem_mem _)⟩
theorem lists_spec (t c n : Usize) (depths : Std.Array Usize 2#usize) (δ : U64) {b} (hd : Array.index_usize depths t ⦃ x => x.val = b ⦄) (hb : b ≤ 6) (hc : c.val < 20)
    (hn : n.val = 2 ^ b) (hδ : δ.val < 2 ^ b) (v : alloc.vec.Vec U64) (w : alloc.vec.Vec (Std.Array I32 1#usize)) (lv : v.val.length = n.val) (lw : w.val.length = n.val)
    (w0 : ∀ y < n.val, |w.val[y]!.val[0]!.val| ≤ 64) :
    setup.keys.known_loop ⟨0#usize, n⟩ t c depths δ ⟨v⟩ ⟨w⟩ ⦃ r => nats r.1.val.val = listOf (2 ^ b) (fun y => title c.val b (y ^^^ δ.val)) ∧
      r.2.val.val.length = 2 ^ b ∧ ∀ y < 2 ^ b, r.2.val.val[y]!.val[0]!.val = (δ.val : ℤ) - (y ^^^ δ.val : ℕ) ⦄ := by
  have top : 2 ^ b ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) hb
  unfold setup.keys.known_loop
  refine index_loop _ (fun k (r : zeroize.Zeroizing (alloc.vec.Vec U64) × zeroize.Zeroizing (alloc.vec.Vec (Std.Array I32 1#usize))) =>
    r.1.val.val.length = n.val ∧ r.2.val.val.length = n.val ∧ ∀ y < k, r.1.val.val[y]!.val = title c.val b (y ^^^ δ.val) ∧
      r.2.val.val[y]!.val[0]!.val = (δ.val : ℤ) - (y ^^^ δ.val : ℕ)) _ _ _ _ (by simp) ⟨lv, lw, by simp⟩ ?_ ?_
  · rintro y it it' ⟨⟨v⟩, ⟨w⟩⟩ hy nx ⟨lv, lw, h⟩
    dsimp only at lv lw h
    simp only [setup.keys.known_loop.body, nx, bind_tc_ok, lift, zm, uncurry_apply_pair, vec_mut v y (by omega), vec_mut w y (by omega)]
    have e : (UScalar.cast .U64 y ^^^ δ).val = y.val ^^^ δ.val := by rw [UScalar.val_xor, show (UScalar.cast .U64 y).val = y.val by scalar_tac]
    have lt : y.val ^^^ δ.val < 2 ^ b := Nat.xor_lt_two_pow (by omega) hδ
    have cast (z : U64) (hz : z.val < 64) : (UScalar.hcast .I32 z).val = z.val := by
      rw [UScalar.hcast_val_eq]; exact Int.bmod_eq_of_le (by simp) (by simp; omega)
    refine spec_bind hd fun i hi => spec_bind (name_spec c i _ (by omega) (by omega) (by omega)) fun z hz => (spec_ok _).2 ⟨_, rfl, by simpa using lv, by simpa using lw, fun j hj => ?_⟩
    dsimp only
    rw [alloc.vec.Vec.set_val_eq, alloc.vec.Vec.set_val_eq, get_set _ _ _ _ (by omega), get_set _ _ _ _ (by omega)]
    split
    · next q =>
      have a := cast δ (by omega); have a' := cast _ (show (UScalar.cast .U64 y ^^^ δ).val < 64 by omega)
      refine ⟨by rw [hz, hi, e, q], ?_⟩
      rw [show ∀ z : I32, (Array.make 1#usize [z]).val[0]! = z from fun _ => rfl, sub32 _ _ (by rw [a, a', abs_lt]; omega), a, a', e, q]
    · exact h j (by omega)
  · rintro it it' ⟨⟨v⟩, ⟨w⟩⟩ nx ⟨lv, lw, h⟩
    dsimp only at lv lw h
    simp only [setup.keys.known_loop.body, nx, bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, List.ext_getElem (by simp [listOf, lv, hn]) fun i h1 h2 => ?_, lw.trans hn, fun y hy => (h y (by omega)).2⟩
    have hi : i < v.val.length := by simpa using h1
    have := (h i (by omega)).1
    rw [getElem!_pos _ i hi] at this
    simpa [nats, listOf] using this

variable [X : Ext] [T : GlazeLasting.Trees.Laws] {G : Grown} [O : GlazeLasting.Trees.Grows G] [L : Leaves.Laws] {s : setup.shape.Shape}
theorem names_spec (sid : Std.Array U8 64#usize) (j h t : Usize) (ht : t.val < 2) {β} {f : _ → Result β} {Q}
    (k : ∀ n, GlazeLasting.Trees.IsNames n (names (bytes sid.val) j.val h.val t.val) → f n ⦃ Q ⦄) :
    (do let u ← Array.index_usize setup.keys.USES t; let n ← glaze_lasting.trees.Names.new sid j h u; f n) ⦃ Q ⦄ :=
  spec_bind (uses_spec t ht) fun u hu => spec_bind (T.names sid j h u) fun n hn => k n (by rw [names, ← hu]; exact hn)
theorem known_spec (hs : s.form = params.Form.SAMPLES) (sid : Std.Array U8 64#usize) (j h x : Usize) (hx : x.val < 40) {p D P} (hp : Punct p (depth (x.val / 20)) D P) :
    let δ := D[x.val % 20]!; let w y : ℤ := δ - (y ^^^ δ : ℕ)
    let f := leaf (bytes sid.val) j.val h.val x.val (G.turned (names (bytes sid.val) j.val h.val (x.val / 20)) (depth (x.val / 20)) (x.val % 20) D P) δ
    setup.keys.known s sid (Array.make 2#usize [j, h]) x p ⦃ r => Summed r.val[0]! (vector x.val f w) (residue x.val f w) ⦄ := by
  intro δ w f
  have := c20; have := Tags.room; have db := depth_le (x.val / 20)
  unfold setup.keys.known
  step as ⟨j', ej⟩; step as ⟨h', eh⟩
  obtain rfl : j' = j := by simpa using ej
  obtain rfl : h' = h := by simpa using eh
  step as ⟨t, ht⟩; step as ⟨c, hc⟩
  rw [c20] at ht hc
  rw [hs]
  refine spec_bind depths_spec fun ds hd => names_spec sid _ _ t (by omega) fun n hn => ?_
  replace hd := hd t (by omega)
  rw [ht] at hd hn
  obtain ⟨d1, d2⟩ := hp.at (show c.val < 20 by omega)
  have ⟨p1, p2, p3, p4, p5⟩ := hp
  refine spec_bind hd fun b hb => spec_bind (O.turned n _ b c p hn (by omega) (by omega) (by omega) (by omega) (hb ▸ p3) (by rw [hb, p5, p2])) fun nodes ⟨n1, n2⟩ => ?_
  rw [hb, hc, p1, p4] at n1; rw [hb] at n2
  simp only [sec_deref, bind_tc_ok, lift, zn, zd]
  rw [GlazeLasting.Trees.vec_atu _ c (by omega), bind_tc_ok]
  have eδ : (UScalar.cast .U64 p.digits.val[c.val]!).val = δ := by rw [show ∀ z : U16, (UScalar.cast .U64 z).val = z.val from fun z => by scalar_tac, d1, hc]
  rw [hc] at d2
  have top : 2 ^ depth (x.val / 20) ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) db.2
  refine spec_bind hd fun b' hb' => ?_
  have sh : (1#usize <<< b') ⦃ r => r.val = 2 ^ depth (x.val / 20) ⦄ := by
    have : b'.val < System.Platform.numBits := by rcases System.Platform.numBits_eq with e | e <;> omega
    step as ⟨r, hr⟩
    rw [hr, hb', Nat.one_shiftLeft]; exact Nat.mod_eq_of_lt (by have := Usize.max_def; have := Usize.size_def; scalar_tac)
  refine spec_bind sh fun m hm => spec_bind L.empty fun e _ => spec_bind (filled _ _ rfl m) fun v1 h1 => spec_bind (filled _ _ (by
    obtain ⟨a, e, q⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneI32 (Array.make 1#usize [0#i32]) fun _ _ => rfl); exact e.trans (congrArg ok q.symm)) m) fun v2 h2 => ?_
  refine spec_bind (lists_spec t c m ds _ hd db.2 (by omega) hm (eδ ▸ d2) v1 v2 (by simp [h1]) (by simp [h2]) fun y hy => by
    rw [h2, getElem!_pos _ y (by simpa using hy)]; simp) ?_
  rintro ⟨⟨nm⟩, ⟨wt⟩⟩ ⟨q1, q2, q3⟩
  dsimp only at q1 q2 q3
  rw [eδ, hc] at q1; rw [eδ] at q3
  have ln : nm.val.length = 2 ^ depth (x.val / 20) := by simpa [listOf] using congrArg List.length q1
  simp only [uncurry_apply_pair]
  refine spec_bind (uses_spec t (by omega)) fun u hu => spec_bind (L.label sid _ _ u) fun lb hl => spec_bind Shape.Own.long_spec fun cnt hcnt => ?_
  refine spec_mono (L.sums (K := 1#usize) _ _ _ cnt _ hl (by simp) (by omega) (by simp [ln]; omega) (by simp [ln, n2]) (by simp [ln, q2]) fun a ha z hz => ?_) fun r hr => ?_
  · obtain ⟨y, hy, rfl⟩ := List.getElem_of_mem ha
    rw [deref_val] at hy
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
    obtain rfl : i = 0 := by simpa using hi
    have lt : y ^^^ δ < 2 ^ depth (x.val / 20) := Nat.xor_lt_two_pow (by omega) d2
    have := q3 y (by omega)
    rw [getElem!_pos _ y hy, getElem!_pos _ 0 (by simp)] at this
    simp only [deref_val]; rw [this, abs_le]; omega
  · have := hr 0 r.val[0]! (by rw [getElem!_pos _ 0 (by simp)]; exact List.getElem?_eq_getElem _)
    simp only [deref_val, Slice.length, ln, hcnt, n1, q1, hu, ht] at this
    refine summed_of ?_
    convert this using 3 <;> [unfold vector; unfold residue] <;> [skip; congr 1] <;> exact sum_congr rfl fun y hy => by rw [q3 y (mem_range.1 hy)]; rfl
/-- The parts of the message, the choices and the strings for the trees of kind t. -/
def M (m : Bytes) (t : ℕ) : Bytes := (m.drop (10240 * t)).take (20 * (64 * depth t + 128))
def C (c : Bytes) (t : ℕ) : Bytes := (c.drop (120 * t)).take (20 * depth t)
def S (z : Bytes) (t : ℕ) : List Bytes := cut 32 (20 * depth t) (z.drop (32 * 120 * t))
theorem punctures_spec (sid : Std.Array U8 64#usize) (c z m : Slice U8) (j h : Usize) (ds sizes : Std.Array Usize 2#usize) (v : alloc.vec.Vec _) (hv : v.val = [])
    (hd : ∀ t : Usize, t.val < 2 → Array.index_usize ds t ⦃ b => b.val = depth t.val ⦄) (hz : nats sizes.val = [10240, 8960])
    (lc : c.length = 220) (lz : z.length = 32 * 220) (lm : 19200 ≤ m.length) :
    let N := names (bytes sid.val) j.val h.val
    setup.keys.hold_loop1 ⟨0#usize, 2#usize⟩ sid c z m j h ds sizes 0#u64 v 0#usize ⦃ r => r.2.val.length = 2 ∧
      (∀ t < 2, Punct r.2.val[t]! (depth t) (G.digits (depth t) (C (bytes c.val) t)) (G.paths (N t) (depth t) (M (bytes m.val) t) (C (bytes c.val) t) (S (bytes z.val) t))) ∧
      (r.1 = 0#u64 ↔ ∀ t < 2, G.Passes (N t) (depth t) (M (bytes m.val) t) (C (bytes c.val) t) (S (bytes z.val) t)) ⦄ := by
  intro N
  have := c20; have := Tags.room
  simp only [Slice.length] at lc lz lm
  have sz (t : Usize) (ht : t.val < 2) : Array.index_usize sizes t ⦃ b => b.val = 20 * (64 * depth t.val + 128) ⦄ := by
    step as ⟨b, hb⟩
    have := List.getElem_of_eq hz (i := t.val) (by simp; omega)
    obtain e | e : t.val = 0 ∨ t.val = 1 := by omega
    all_goals simp [nats, e, depth] at this hb ⊢; rw [hb, this]
  unfold setup.keys.hold_loop1
  refine index_loop _ (fun k (r : U64 × alloc.vec.Vec glaze_lasting.trees.Punctured × Usize) => r.2.1.val.length = k ∧ (k < 2 → r.2.2.val = 120 * k) ∧
    (∀ t < k, Punct r.2.1.val[t]! (depth t) (G.digits (depth t) (C (bytes c.val) t)) (G.paths (N t) (depth t) (M (bytes m.val) t) (C (bytes c.val) t) (S (bytes z.val) t))) ∧
      (r.1.val = 0 ↔ ∀ t < k, G.Passes (N t) (depth t) (M (bytes m.val) t) (C (bytes c.val) t) (S (bytes z.val) t))) _ _ _ _ (by simp) (by simp [hv]) ?_ ?_
  · rintro t it it' ⟨off, held, first⟩ ht nx ⟨lh, hf, hp, ho⟩
    have ht : t.val < 2 := ht
    dsimp only at lh hf hp ho
    replace hf := hf ht
    have db : 120 * t.val + 20 * depth t.val ≤ 220 ∧ 10240 * t.val + 20 * (64 * depth t.val + 128) ≤ 19200 ∧ (t.val = 0 → depth t.val = 6) := by
      unfold depth; split <;> omega
    have dl := depth_le t.val
    simp only [setup.keys.hold_loop1.body, nx, bind_tc_ok, lift, zd, uncurry_apply_pair]
    refine spec_bind (hd t ht) fun b hb => ?_
    step as ⟨n, hn⟩
    rw [c20, hb] at hn
    refine spec_bind (sz 0#usize (by simp)) fun s0 h0 => ?_
    replace h0 : s0.val = 10240 := h0
    have : t.val * s0.val ≤ 10240 := by rw [h0]; omega
    step as ⟨a, ha⟩; step as ⟨i2, e2⟩; step as ⟨u, eu, lu⟩
    rw [h0] at ha
    refine spec_bind (nodes_spec u n (by simp [eu]; omega)) fun nd hnd => names_spec sid _ _ t ht fun nm hnm => ?_
    step as ⟨i4, e4⟩; step as ⟨pk, ep, lp⟩
    refine spec_bind (hd t ht) fun b' hb' => spec_bind (sz t ht) fun s1 h1 => ?_
    step as ⟨i7, e7⟩; step as ⟨w, ew, lw⟩
    have ln : nd.val.val.length = n.val := by simpa [strs, cut] using congrArg List.length hnd
    refine spec_bind (O.puncture nm _ b' w pk _ 20 hnm (by omega) (by omega) (by omega) (by simp at lp ⊢; omega) (by simp at lw ⊢; omega) (by simp [ln]; omega)) ?_
    rintro ⟨p, fl⟩ ⟨r1, r2, r3, r4, r5, r6⟩
    have a1 : bytes w.val = M (bytes m.val) t.val := by rw [ew, List.slice, bytes_take, bytes_drop, M, show i7.val - a.val = 20 * (64 * depth t.val + 128) by omega, show a.val = 10240 * t.val by omega]
    have a2 : bytes pk.val = C (bytes c.val) t.val := by rw [ep, List.slice, bytes_take, bytes_drop, C, show i4.val - first.val = 20 * depth t.val by omega, hf]
    have a3 : strs nd.val.deref.val = S (bytes z.val) t.val := by rw [deref_val, hnd, eu, bytes_drop, S, hn, show i2.val = 32 * 120 * t.val by omega]
    dsimp only at r1 r2 r3 r4 r5 r6
    rw [a1, a2, a3, hb'] at r4 r6; rw [a2, hb'] at r1; rw [hb'] at r3 r5
    simp only [uncurry_apply_pair]
    step as ⟨f1, ef⟩; step as ⟨h1, eh⟩
    refine ⟨_, rfl, by simp [eh, lh], fun q => by dsimp only; omega, fun y hy => ?_, ?_⟩
    · dsimp only
      by_cases q : y = t.val
      · rw [eh, q, getElem!_pos _ _ (by simp; omega), List.getElem_append_right (by omega)]; simpa [lh] using ⟨r1, r2, r3, r4, r5⟩
      · rw [eh, getElem!_pos _ _ (by simp; omega), List.getElem_append_left (by omega), ← getElem!_pos held.val y (by omega)]; exact hp y (by omega)
    · dsimp only
      rw [UScalar.val_or, Nat.or_eq_zero_iff, ho, r6]
      exact ⟨fun q y hy => if e : y = t.val then e ▸ q.2 else q.1 y (by omega), fun q => ⟨fun y hy => q y (by omega), q _ (by omega)⟩⟩
  · rintro it it' ⟨off, held, first⟩ nx ⟨lh, -, hp, ho⟩
    simp only [setup.keys.hold_loop1.body, nx, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, lh, hp, (UScalar.eq_equiv _ _).trans ho⟩

end Refine.GlazeSamples.Keys.Own.Holding
