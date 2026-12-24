import Refine.PingoHelped.Proof.Ahead.Block
import Refine.PingoHelped.Proof.Steps.Answer.Respond
/-! # Helpers ahead: the parts and the response of Answer -/
noncomputable section
namespace Refine.PingoHelped.Ahead
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open List (range finRange ofFn)
open glaze_helped (ahead.binary.Big ahead.Sizes)
open Glaze (Runs)
open Refine.Pingo.Signer (sizes)
open glaze_helped.ahead
open Mldsa (AllRed Red Poly rq)
open Refine.Pingo.An
variable {Γ : Family}

theorem plain_response_spec (ct : Std.Array U8 48#usize) (share nonce : Slice Poly) {u y} (ht : Five share.val u) (hp : Five nonce.val y) :
    blocks.plain_response ct share nonce ⦃ z =>
      Five z.val.val (y + Common.scale (Common.sampleInBall fun i => Fips204.real.H (bytes ct.val) i.val) u) ⦄ := by
  have big := @usize_big
  obtain ⟨t1, t2, t3⟩ := ht
  unfold blocks.plain_response blocks.plain_response_loop
  simp only [lift, bind_tc_ok]
  step with challenge_spec ct.to_slice (by simp) as ⟨ch, _, c1, c2, _⟩
  rw [to_slice_val, List.take_of_length_le (by simp)] at c2
  generalize (Common.sampleInBall fun i => Fips204.real.H (bytes ct.val) i.val) = cy at c2 ⊢
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  refine index_loop _ (fun n (z : zeroize.Zeroizing (alloc.vec.Vec Poly)) => z.val.val.length = n ∧ ∀ m : Fin 5, m.val < n → Red z.val.val[m.val]! ∧
    ∀ k : Fin 256, (((z.val.val[m.val]!).val[k.val]!).val : Fq) = (y + Common.scale cy u : Common.Vec 5 Fq) (finProdFinEquiv (m, k)))
    _ _ _ _ (by simp) ⟨rfl, fun m hm => absurd hm (Nat.not_lt_zero _)⟩ ?_ ?_
  · rintro i it it' ⟨z⟩ hi e ⟨h1, h2⟩
    have hi : i.val < 5 := hi
    have := hp.1
    dsimp only at h1 h2
    simp only [blocks.plain_response_loop.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    step as ⟨a, ha⟩
    rw [Nm.bang_eq] at ha
    step with Mldsa.multiply_spec ch a c1 (ha ▸ t2.2 _ hi) as ⟨a1, r1, e1⟩
    step as ⟨v1, hv1⟩
    step as ⟨a2, back, ha2, hb⟩
    have ea : a2 = a1 := by rw [ha2]; simp [hv1, ← h1]
    step as ⟨a3, ha3⟩
    rw [Nm.bang_eq] at ha3
    step with Mldsa.add_assign_spec a2 a3 (ea ▸ r1) (ha3 ▸ hp.2.1.2 _ hi) as ⟨a4, r4, e4⟩
    have ez : (back a4).val = z.val ++ [a4] := by rw [hb]; simp [hv1, ← h1]
    refine ⟨_, rfl, by simp [ez, h1], fun m hm => ?_⟩
    rw [ez]
    rcases Nat.lt_or_ge m.val i.val with lt | ge
    · rw [getElem!_pos _ _ (by simp; omega), List.getElem_append_left (by omega), Nm.bang_eq]; exact h2 m lt
    · obtain rfl : m = ⟨i.val, hi⟩ := Fin.ext (by dsimp only; omega)
      rw [getElem!_pos _ _ (by simp; omega), List.getElem_append_right (by omega)]
      simp only [h1, Nat.sub_self, List.getElem_cons_zero]
      refine ⟨r4, fun k => ?_⟩
      have := congrArg (·.get k) e4
      simp only [Mldsa.rq_get] at this
      rw [Pi.add_apply, ← hp.2.2, flat_at, ← t3, ← product_at ch a cy c2 _ ⟨i.val, hi⟩ ha k, ← e1, ← ea, ← ha3, add_comm]
      refine this.trans ?_
      show (Vector.zipWith _ _ _)[k.val] = _
      rw [Vector.getElem_zipWith, Mldsa.rq_get, rq, rq, Vector.getElem_ofFn, Vector.getElem_ofFn]; rfl
  · rintro it it' z e ⟨h1, h2⟩
    simp only [blocks.plain_response_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, five_of h1 fun m => h2 m m.2⟩
theorem add_response_spec (hw : Words64) (z : Slice Poly) {T} (hz : Five z.val T) (out : alloc.vec.Vec U8) (ho : out.length < 2 ^ 40) :
    blocks.add_response z out ⦃ w => bytes w.val = bytes out.val ++ putBits (.replicate 1280 23) (List.ofFn fun i : Fin (5 * 256) => (T i).val) ⦄ := by
  have big := @usize_big
  let g (i : ℕ) : ℕ := ((z.val[i / 256]!).val[i % 256]!).val
  have gq (i) (hi : i < 1280) : g i < Fips204.q := hz.2.1.2 _ (by omega) _ (Nat.mod_lt _ (by norm_num))
  have g23 (i) (hi : i < 1280) : g i < 2 ^ 23 := (gq i hi).trans (by decide)
  unfold blocks.add_response blocks.add_response_loop
  refine index_loop _ (fun n (w : alloc.vec.Vec U8) => bytes w.val = bytes out.val ++ le (736 * n) (packed g (256 * n))) _ _ _ _ (by simp)
    (by simp [le]) ?_ ?_
  · intro i it it' w hi e h
    have hi : i.val < 5 := hi
    have := hz.1
    have wl : w.val.length = out.val.length + 736 * i.val := by simpa using congrArg List.length h
    simp only [blocks.add_response_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    step as ⟨a, ha⟩
    rw [Nm.bang_eq] at ha
    have ga (k) (hk : k < 256) : (a.val[k]!).val = g (256 * i.val + k) := by
      simp only [g]; rw [show (256 * i.val + k) / 256 = i.val by omega, show (256 * i.val + k) % 256 = k by omega, ha]
    step with pack_spec hw 23#u32 (by simp) a.to_slice w (fun x hx => by
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
      have hk' : k < 256 := by simpa using hk
      have := g23 (256 * i.val + k) (by omega)
      rw [← ga k hk'] at this
      simpa [Nm.bang_eq] using this) (by simp; scalar_tac) as ⟨w1, h1⟩
    refine ⟨_, rfl, ?_⟩
    rw [h1, h, packed_step g _ fun j hj => g23 j (by omega), List.append_assoc, show a.to_slice.length = 256 by simp,
      putBits_packed (fun k => g (256 * i.val + k)) 256 _ fun k hk => by
        rw [← ga k hk, to_slice_val, getElem!_pos (nats a.val) k (by simpa using hk), getElem!_pos a.val k (by simpa using hk)]; simp [nats]]
  · intro it it' w e h
    simp only [blocks.add_response_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, ?_⟩
    rw [h, putBits_packed g 1280 _ fun i hi => by
      rw [ofFn_bang _ (⟨i, hi⟩ : Fin (5 * 256)), ← hz.2.2]; exact ZMod.val_cast_of_lt (gq i hi)]
    rfl
theorem shift_five (z : Slice Poly) {T} (hz : Five z.val T) {s f} (hs : Gives s f 0) (up : Bool) :
    names.shift s up z ⦃ _ w => Five w.val (if up then T + vector f 0 else T - vector f 0) ⦄ := by
  refine spec_mono (Refine.Pingo.shift_spec s up _ hs hz.1 hz.2.1) ?_
  rintro ⟨_, s4⟩ ⟨-, g1, g2, g3⟩
  exact ⟨g1, g2, by rw [← hz.2.2]; exact g3⟩
theorem named_mask : Named (Rust.toStr "pingo/mask") "pingo/mask" := ⟨(toStr_bytes _ (by decide)).trans (by decide), by decide, by decide⟩
theorem add_masks_spec {R : Rig Γ} {p Z z} (c : Rigged R p Z z) (pl : p.place.val = R.K.j) (hn : Γ.row.active ≤ Γ.row.T) (vw : Digest) (w : Slice Poly) {T}
    (hw : Five w.val T) : blocks.add_masks p z.signers vw w ⦃ r => Five r.val (T + ∑ q : Place Γ with q.val < Γ.row.active ∧ q ≠ R.K.j,
      (if R.K.j < q then 1 else -1) * vector (R.K.ofPair "pingo/mask" (bytes vw.val) q) 0) ⦄ := by
  have n := c.sizes.2.2.2.2.2.1
  unfold blocks.add_masks blocks.add_masks_loop
  refine index_loop _ (fun k (r : Slice Poly) => Five r.val (T + ∑ q : Place Γ with q.val < k ∧ q ≠ R.K.j,
    (if R.K.j < q then 1 else -1) * vector (R.K.ofPair "pingo/mask" (bytes vw.val) q) 0)) _ _ _ _ (by simp) (by simpa using hw) ?_ ?_
  · intro i it it' r hi e h
    have hi : i.val < Γ.row.T := by omega
    simp only [blocks.add_masks_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    split
    · rename_i ne
      have ne : (⟨i.val, hi⟩ : Place Γ) ≠ R.K.j := fun q => by simp [UScalar.eq_of_val_eq ((congrArg Fin.val q).trans pl.symm)] at ne
      step with with_spec c named_mask ⟨i.val, hi⟩ i rfl vw.to_slice as ⟨s, hs⟩
      step with shift_five r h hs (decide (i > p.place)) as ⟨_, s4, h4⟩
      refine ⟨_, rfl, ?_⟩
      rw [show Finset.univ.filter (fun q : Place Γ => q.val < i.val + 1 ∧ q ≠ R.K.j) =
          insert ⟨i.val, hi⟩ (Finset.univ.filter fun q : Place Γ => q.val < i.val ∧ q ≠ R.K.j) from Finset.ext fun q => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          exact ⟨fun a => (Nat.lt_succ_iff_lt_or_eq.1 a.1).elim (fun b => .inr ⟨b, a.2⟩) fun b => .inl (Fin.ext b),
            fun a => a.elim (fun b => b ▸ ⟨Nat.lt_succ_self _, ne⟩) fun b => ⟨by omega, b.2⟩⟩,
        Finset.sum_insert (by simp), add_comm _ (∑ q ∈ _, _), ← add_assoc]
      rw [to_slice_val] at h4
      by_cases up : i > p.place
      · rw [if_pos (show R.K.j < ⟨i.val, hi⟩ from by rw [Fin.lt_def, ← pl]; exact up), one_mul]
        simpa only [up, decide_true, if_true] using h4
      · rw [if_neg (show ¬ R.K.j < ⟨i.val, hi⟩ from by rw [Fin.lt_def, ← pl]; exact up), neg_one_mul, ← sub_eq_add_neg]
        simpa only [up, decide_false, Bool.false_eq_true, if_false] using h4
    · rename_i eq
      have eq : i.val = R.K.j.val := by rw [← pl]; simpa using eq
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rwa [show Finset.univ.filter (fun q : Place Γ => q.val < i.val + 1 ∧ q ≠ R.K.j) = Finset.univ.filter fun q : Place Γ => q.val < i.val ∧ q ≠ R.K.j from
        Finset.filter_congr fun q _ => and_congr_left fun a => by have : q.val ≠ R.K.j.val := fun b => a (Fin.ext b); omega]
  · intro it it' r e h
    simp only [blocks.add_masks_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, n ▸ h⟩

theorem holds_bang {l v} (h : Holds l v) {i : ℕ} (hi : i < l.length) {x} (e : x = l[i]) : Is x v[i]! := e ▸ h.get i hi
theorem holdsL_at {τ : Tower} {l v} (h : HoldsL τ l v) {i : ℕ} (hi : i < l.length) {x} (e : x = l[i]) : bigVal τ x = v.getD i 0 := by
  rw [← h, e]; simp [hi]
variable [glaze_helped.Ext] {key : glaze_helped.key.Key} {H : Holder Γ} {O : Outside} {live} (c : Ctx key H O live) {z} (hz : IsSizes z Γ H.Z)
include c hz
theorem toward_spec (hs : Signs H.rig) {pid μ n} (o) (ho : OwnIs H pid μ n o) {x e} (he : Is x e) (y) : let u := ofSeries H.rig H.Z pid μ n; let a := screens H.rig pid n
    blocks.toward z key.place o x y ⦃ p t => Holds p.val.val ((range Γ.row.active).map fun i => e * H.among * a.1[1 + i]! + u.1[Γ.row.active * H.Z.places + i]!) ∧
      HoldsL H.τ t.val.val ((range Γ.row.active).map fun i => H.amongL * (bigVal H.τ y * a.2.getD (1 + i) 0) + u.2.getD (1 + i) 0) ⦄ := by
  intro u a
  have f := c.c.facts; have mx := c.c.words.max; have ns := hz.2.2.2.2.2.1
  obtain ⟨-, -, l1, l2, l3, l4, -⟩ := lengths_of H.rig f.2.1 H.Z pid μ n 0 0
  obtain ⟨⟨o1, o2⟩, o3, o4⟩ := ho
  dsimp only at o1 o2 o3 o4
  have m1 : o.screens.prime.val.val.length = 1 + Γ.row.active := o3.length.trans l1
  have m2 : o.screens.binary.val.val.length = 1 + Γ.row.active := by rw [← l2, ← o4]; simp
  have m3 : o.prime.val.val.length = Γ.row.active * H.Z.places + Γ.row.active := o1.length.trans l3
  have m4 : o.binary.val.val.length = 1 + Γ.row.active := by rw [← l4, ← o2]; simp
  have pl : H.Z.places ≤ 343 := by unfold Form.places; split <;> omega
  have : Γ.row.active * H.Z.places ≤ 17 * 343 := Nat.mul_le_mul (by omega) pl
  unfold blocks.toward blocks.toward_loop
  refine spec_bind (among_spec c hz hs) ?_
  rintro ⟨w, sm⟩ ⟨hw, hsm⟩
  step with (sizes_spec c.c.words c.row hz).2.2.1 as ⟨i, hi⟩
  step with Usize.mul_spec (x := z.signers) (y := i) (by rw [ns, hi]; omega) as ⟨tail, ht⟩
  rw [ns, hi] at ht
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  refine index_loop _ (fun k (s : zeroize.Zeroizing (alloc.vec.Vec field.Fe) × zeroize.Zeroizing (alloc.vec.Vec binary.Big)) =>
    Holds s.1.val.val ((range k).map fun i => e * H.among * a.1[1 + i]! + u.1[Γ.row.active * H.Z.places + i]!) ∧
    HoldsL H.τ s.2.val.val ((range k).map fun i => H.amongL * (bigVal H.τ y * a.2.getD (1 + i) 0) + u.2.getD (1 + i) 0)) _ _ _ _ (by simp)
    ⟨⟨by simp [alloc.vec.Vec.with_capacity], rfl⟩, rfl⟩ ?_ ?_
  · rintro k it it' ⟨p, t⟩ hk e' ⟨h1, h2⟩
    have lp : p.val.val.length = k.val := by simpa using h1.length
    have lt : t.val.val.length = k.val := by simpa using congrArg List.length h2
    simp only [blocks.toward_loop.body, e', bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    step with mul_is he hw as ⟨f0, g0⟩
    step as ⟨j, ej⟩
    step as ⟨f1, g1⟩
    step with mul_is g0 (holds_bang o3 (by omega) g1) as ⟨f2, g2⟩
    step as ⟨j1, ej1⟩
    step as ⟨f3, g3⟩
    step with add_is g2 (holds_bang o1 (by omega) g3) as ⟨f4, g4⟩
    step as ⟨v3, hv3⟩
    step as ⟨j2, ej2⟩
    step as ⟨b, hb⟩
    step with times_spec H.τ as ⟨b1, hb1⟩
    step with scale_spec H.τ as ⟨b2, hb2⟩
    step as ⟨j3, ej3⟩
    step as ⟨b3, hb3⟩
    step with plus_spec H.τ as ⟨b4, hb4⟩
    step as ⟨v7, hv7⟩
    refine ⟨_, rfl, ?_, ?_⟩
    · rw [hv3, List.range_succ, List.map_append]
      exact ⟨fun x hx => (List.mem_append.1 hx).elim (h1.1 x) fun a => List.mem_singleton.1 a ▸ g4.1,
        by rw [List.map_append, h1.2, List.map_singleton, List.map_singleton, g4.2, ej, ej1, ht]⟩
    · rw [HoldsL, hv7, List.range_succ, List.map_append, List.map_append, h2, List.map_singleton, List.map_singleton, hb4, hb2, hb1, hsm,
        holdsL_at o4 (by omega) hb, holdsL_at o2 (by omega) hb3, ej2, ej3]
  · rintro it it' ⟨p, t⟩ e' h
    simp only [blocks.toward_loop.body, e', bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, ns ▸ h⟩

end Refine.PingoHelped.Ahead
