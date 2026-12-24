import Refine.PingoHelped.Proof.Ahead.Pads
import Refine.Pingo.Proof.Fold.Base
/-! # Helpers ahead: the messages of the engine for the powers -/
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
variable {Γ : Family}

abbrev Zv := zeroize.Zeroizing (alloc.vec.Vec field.Fe)
theorem holds_set {l v} (h : Holds l v) (i : ℕ) {y w} (hy : Is y w) : Holds (l.set i y) (v.set i w) :=
  ⟨fun x hx => (List.mem_or_eq_of_mem_set hx).elim (h.1 x) (· ▸ hy.1), by rw [List.map_set, h.2, hy.2]⟩
theorem holds_of {l l' v v'} (e : l' = l) (h : Holds l v) (e' : v = v') : Holds l' v' := e ▸ e' ▸ h
theorem holds_at {l v} (h : Holds l v) {i : ℕ} (hi : i < l.length) {x} (e : x = l[i]) : Is x v[i]! := e ▸ h.get i hi
theorem holds_zeros (n : ℕ) : Holds (.replicate n field.Fe.ZERO) (.replicate n 0) :=
  ⟨fun _ h => List.eq_of_mem_replicate h ▸ zero_is.1, by rw [List.map_replicate, zero_is.2]⟩
theorem top30 : powers.TOP.val = 30 := by simp [powers.TOP]
theorem top31 : powers.TOP + 1#usize ⦃ i => i = 31#usize ⦄ := by
  have := top30; step as ⟨n, hn⟩; scalar_tac
theorem one_vec {d w} (h : Is d w) : Holds (alloc.slice.Slice.into_vec (Array.make 1#usize [d]).to_slice).val [w] :=
  holds_of (l := [d]) rfl ⟨by simpa using h.1, by simpa using h.2⟩ rfl
theorem rounds32 : powers.ROUNDS ⦃ n => n.val = 32 ⦄ := by
  have := top30; unfold powers.ROUNDS; step as ⟨n, hn⟩; omega
theorem got_spec (hw : Words64) (n r : Usize) (hn : n.val < 2 ^ 16) : powers.got n r ⦃ x => x.val = got n.val r.val ⦄ := by
  have := top30; have := hw.max
  unfold powers.got got
  split
  · rw [if_pos (by scalar_tac)]; step as ⟨x, hx⟩; exact hx
  · rw [if_neg (by scalar_tac)]; exact (spec_ok _).2 rfl
theorem namedW (l : String) (h : l ∈ ["pingo/helped-power-mask", "pingo/helped-power-pad", "pingo/helped-power-blind", "pingo/helped-power-verdict",
    "pingo/helped-power-chain"]) : Named (Rust.toStr l) l := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> exact ⟨(toStr_bytes _ (by decide)).trans (by decide), by decide, by decide⟩
theorem padded_length (R : Rig Γ) (n l x v) : (padded R n l x v).length = v.length := by simp [padded]
theorem putF_all_length (v : List F) : (v.flatMap putF).length = 32 * v.length := by
  induction v with
  | nil => rfl
  | cons a v ih => simp only [List.flatMap_cons, List.length_append, ih, putF, le_length, List.length_cons]; omega
theorem chain_spec (hw : Words64) (r : Usize) (g : Digest) (x : Slice U8) (hx : x.length < 2 ^ 61) : powers.chain r g x ⦃ y s =>
    bytes y.val = read (powerChain r.val (bytes g.val) (bytes x.val)) 0 64 ∧ Gives s (powerChain r.val (bytes g.val) (bytes x.val)) 64 ⦄ := by
  unfold powers.chain
  step as ⟨a, ha⟩
  simp only [lift, bind_tc_ok]
  refine spec_bind ((laws hw).xof _ _ (namedW "pingo/helped-power-chain" (by simp)) _ (by simp; omega)) fun t ht => ?_
  simp only [Array.to_slice_mut, uncurry_apply_pair]
  step with Mldsa.squeeze_spec t _ ht as ⟨t', w, h1, h2, h3⟩
  rw [Glaze.back_val _ _ (by simpa using h1), h2]
  simp only [parts, powerChain] at h3 ⊢
  simpa [ha] using h3

variable {R : Rig Γ} {p : engine.Parts} {Z : Form} {z : Sizes} (c : Rigged R p Z z)
include c
theorem Rigged.basics : p.set.length = Γ.row.T ∧ p.place.val = R.K.j ∧ Γ.row.T ≤ 17 := by
  obtain ⟨_, h⟩ := c.parts
  exact ⟨by simpa using congrArg List.length h.set, h.place, h.seeds.2.2.2.2.1⟩
theorem weight_at (n : Usize) (hn : n.val = Γ.row.T) : (seeds.lagrange n >>= fun v => v.index_usize p.place) ⦃ w => Is w (Γ.places.weight R.K.j) ⦄ := by
  have := R.K.j.isLt; have f := c.basics
  step with weights_spec c n hn.le (by omega) as ⟨v, h1, h2⟩
  have h1' : v.val.length = n.val := h1
  step as ⟨w, hw⟩
  rw [weight_eq, hw]
  rw [getElem!_pos _ _ (by omega), hn] at h2
  simpa only [f.2.1] using h2
/-- send leaves all but the kept masks. -/
theorem send_spec (e : powers.Powers) (y : Powers) (h1 : bytes e.pid.val = y.pid) (h2 : bytes e.g.val = y.g) (h3 : e.round.val = y.round) (forms : Zv) {v}
    (hv : Holds forms.val.val v) (hl : v.length < 2 ^ 16) : powers.Powers.send e p forms ⦃ out e' => bytes out.val = (sendForms R y v).2 ∧
      out.length = 32 * v.length ∧ ∃ k, e' = { e with kept := k } ∧ Holds k.val.val (sendForms R y v).1.kept ⦄ := by
  have hw := c.words; have := hw.max; have f := c.basics
  have lv := hv.length
  unfold powers.Powers.send powers.Powers.send_loop
  simp only [alloc.vec.Vec.index_slice_index]
  rw [← bind_assoc]
  refine spec_bind (weight_at c _ (by simp [f.1])) fun w iw => ?_
  simp only [lift, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, uncurry_apply_pair]
  step with input_spec hw e.pid as ⟨nm, hn⟩
  have ln : nm.val.length = 66 := by have := congrArg List.length hn; simpa [input_length] using this
  refine spec_bind (common_spec c (namedW "pingo/helped-power-mask" (by simp)) _ (by simp [ln]) _ (by simp; omega)) fun k hk => ?_
  simp only [deref_val, hn, h1, alloc.vec.Vec.len_val] at hk
  have ek : common R "pingo/helped-power-mask" (input y.pid [y.round]) v.length = (sendForms R y v).1.kept := rfl
  rw [show nats _ = [y.round] by simp [nats, h3], show forms.val.length = v.length from lv, ek] at hk
  set K := (sendForms R y v).1.kept
  have lk : k.val.val.length = v.length := by rw [hk.length, ← ek]; simp [common]
  refine spec_bind (index_loop _ (fun i (u : Zv) => Holds u.val.val (v.mapIdx fun x a => if x < i then Γ.places.weight R.K.j * (a - K[x]!) else a))
    (fun u : Zv => Holds u.val.val (v.mapIdx fun x a => Γ.places.weight R.K.j * (a - K[x]!))) _ _ _ (by simp) ?_ ?_ ?_) fun u hu => ?_
  · rwa [show (v.mapIdx fun x a => if x < (0#usize).val then _ else a) = v from List.ext_getElem (by simp) fun _ _ _ => by simp]
  · intro i it it' u hi e hu
    have hi : i.val < v.length := by simpa [lv] using hi
    have lu : u.val.val.length = v.length := by simpa using hu.length
    simp only [powers.Powers.send_loop.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step with sub_is (holds_at hu (by omega) ha) (holds_at hk (by omega) hb) as ⟨s, hs⟩
    step with mul_is iw hs as ⟨m, hm⟩
    step as ⟨_, back, _, hback⟩
    refine ⟨_, rfl, ?_⟩
    rw [hback]
    refine holds_of (by simp) (holds_set hu i.val hm) ?_
    refine List.ext_getElem (by simp) fun j j1 j2 => ?_
    rw [List.getElem_set]
    split
    · subst j; simp [getElem!_pos, hi, K]
    · simp only [List.getElem_mapIdx]; congr 1; simp; omega
  · intro it it' u e hu
    simp only [powers.Powers.send_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, (congrArg _ ?_).mp hu⟩
    exact List.ext_getElem (by simp) fun j j1 j2 => by simp only [List.getElem_mapIdx]; rw [if_pos (by simpa [lv] using j1)]
  step as ⟨a, ha⟩
  step as ⟨n1, hn1⟩
  have l1 : n1.val.length = 2 := by simp [hn1]
  step as ⟨n2, hn2⟩
  simp only [alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  refine spec_bind (pad_spec c (namedW "pingo/helped-power-pad" (by simp)) _ (by simp [f.1]) _ _ (holds_of rfl hu rfl)) fun s hs => ?_
  refine spec_bind (write_spec hw _ (holds_of (by simp) hs rfl) (by simp [padded_length]; omega)) fun o ho => (spec_ok _).2 ⟨?_, ?_, k, rfl, hk⟩
  · rw [ho]; simp [sendForms, hn2, hn1, ha, h2, h3, f.1]; rfl
  · have := congrArg List.length ho
    rw [putF_all_length, padded_length] at this; simpa using this
theorem power_spec (e : powers.Powers) (y : Powers) (h1 : bytes e.pid.val = y.pid) (h2 : bytes e.g.val = y.g) (h3 : e.round.val = y.round)
    (hr : 1 ≤ y.round ∧ y.round ≤ 30) (hs : e.series.val = y.z.length) (hn : y.z.length < 2 ^ 16) (hz : Holds e.z.val.val y.z) (hm : Holds e.mu.val.val y.μ)
    (lm : y.μ.length = 31 * y.z.length) : powers.Powers.power e p ⦃ out e' => bytes out.val = (sendPower R y).2 ∧
      out.length = 32 * y.z.length ∧ ∃ k, e' = { e with kept := k } ∧ Holds k.val.val (sendPower R y).1.kept ⦄ := by
  have := c.words.max; have := top30; have := hz.length; have := hm.length
  unfold powers.Powers.power powers.Powers.power_loop
  step as ⟨u, hu⟩
  set v := y.z.mapIdx fun s z => y.μ[31 * s + y.round - 1]! * z with ev
  have lv : v.length = y.z.length := by simp [ev]
  refine spec_bind (index_loop _ (fun i (u : Zv) => Holds u.val.val (v.take i)) (fun u : Zv => Holds u.val.val v) _ _ _ (by simp)
    (by rw [hu]; exact ⟨by simp, rfl⟩) ?_ ?_) fun u hu => lv ▸ send_spec c e y h1 h2 h3 u hu (lv ▸ hn)
  · intro i it it' u hi e hu
    have lu : u.val.val.length = i.val := by rw [hu.length, List.length_take]; omega
    simp only [powers.Powers.power_loop.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    step with top31 as ⟨i1, e1⟩
    subst e1
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    have e4 : i4.val = 31 * i.val + y.round - 1 := by scalar_tac
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step with mul_is (holds_at hm (by omega) ha) (holds_at hz (by omega) hb) as ⟨m, hm'⟩
    step as ⟨w, hw⟩
    refine ⟨_, rfl, holds_of hw (hu.snoc hm') ?_⟩
    rw [List.take_succ_eq_append_getElem (by omega), e4]
    simp [ev, getElem!_pos y.z i.val (by omega)]
  · intro it it' u e hu
    simp only [powers.Powers.power_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by omega)] at hu⟩
omit c in
theorem power_sum (hw : Words64) (mu : Zv) {μ} (hm : Holds mu.val.val μ) (n : Usize) (lm : μ.length = 31 * n.val) (hn : n.val < 2 ^ 16) {s f} (hs : Gives s f 64)
    (u : Zv) (hu : Holds u.val.val [0]) : powers.Powers.sum_loop0 ⟨0#usize, n⟩ mu s u ⦃ _ r => Holds r.val.val [∑ s ∈ Finset.range n.val, ∑ u ∈ Finset.Icc 2 30,
      drawF f (64 + 32 * (29 * s + u - 2)) * (μ[31 * s + 1]! * μ[31 * s + u - 1]! - μ[31 * s]! * μ[31 * s + u]!)] ⦄ := by
  have := hw.max; have := top30; have := hm.length
  set g := fun s u => drawF f (64 + 32 * (29 * s + u - 2)) * (μ[31 * s + 1]! * μ[31 * s + u - 1]! - μ[31 * s]! * μ[31 * s + u]!) with eg
  unfold powers.Powers.sum_loop0
  refine index_loop _ (fun i (x : mldsa.keccak.Stream × Zv) => Gives x.1 f (64 + 32 * (29 * i)) ∧
    Holds x.2.val.val [∑ s ∈ Finset.range i, ∑ u ∈ Finset.Icc 2 30, g s u]) _ _ _ _ (by simp) ⟨hs, by simpa using hu⟩ ?_ ?_
  · rintro i it it' ⟨s, u⟩ hi e ⟨hs, hu⟩
    simp only [powers.Powers.sum_loop0.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    step with top31 as ⟨i0, e0⟩
    subst e0
    step as ⟨i1, e1⟩
    step with top31 as ⟨i2, e2⟩
    subst e2
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    have e1 : i1.val = 31 * i.val := by scalar_tac
    have e4 : i4.val = 31 * i.val + 31 := by scalar_tac
    step as ⟨m, em, lm'⟩
    step with top31 as ⟨i5, e5⟩
    subst e5
    have get (k : ℕ) (hk : k < 31) {x} (h : k < m.val.length) (e : x = m.val[k]) : Is x μ[31 * i.val + k]! :=
      holds_at hm (by omega) (by rw [e]; simp only [em, List.slice, List.getElem_take, List.getElem_drop]; congr 1; omega)
    have l31 : m.val.length = 31 := by have : m.length = _ := lm'; scalar_tac
    unfold powers.Powers.sum_loop0_loop0
    refine spec_bind (index_loop _ (fun k (x : mldsa.keccak.Stream × Zv) => 2 ≤ k ∧ Gives x.1 f (64 + 32 * (29 * i.val + k - 2)) ∧
      Holds x.2.val.val [∑ s ∈ Finset.range i.val, ∑ u ∈ Finset.Icc 2 30, g s u + ∑ u ∈ Finset.Ico 2 k, g i.val u])
      (fun x : mldsa.keccak.Stream × Zv => Gives x.1 f (64 + 32 * (29 * (i.val + 1))) ∧
        Holds x.2.val.val [∑ s ∈ Finset.range (i.val + 1), ∑ u ∈ Finset.Icc 2 30, g s u]) _ _ _ (by simp) ⟨le_rfl, hs, by simpa using hu⟩ ?_ ?_) ?_
    · rintro k it it' ⟨s, u⟩ hk e ⟨k2, hs, hu⟩
      have hk : k.val < 31 := hk
      have lu : u.val.val.length = 1 := hu.length
      simp only [powers.Powers.sum_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
      step as ⟨a, ha⟩
      step with field_spec s hs as ⟨w, s', iw, hs'⟩
      step as ⟨b, hb⟩
      step as ⟨j, hj⟩
      step as ⟨d, hd⟩
      step with mul_is (get 1 (by omega) _ hb) (get j.val (by omega) _ hd) as ⟨x1, h1⟩
      step as ⟨b0, hb0⟩
      step as ⟨d0, hd0⟩
      step with mul_is (get 0 (by omega) _ hb0) (get k.val (by omega) _ hd0) as ⟨x2, h2⟩
      step with sub_is h1 h2 as ⟨x3, h3⟩
      step with mul_is iw h3 as ⟨x4, h4⟩
      step with add_is (holds_at hu (lu ▸ Nat.one_pos) ha) h4 as ⟨x5, h5⟩
      step as ⟨_, back, _, hback⟩
      refine ⟨_, rfl, by omega, by rw [show 64 + 32 * (29 * i.val + (k.val + 1) - 2) = 64 + 32 * (29 * i.val + k.val - 2) + 32 by omega]; exact hs', ?_⟩
      rw [hback]
      refine holds_of (by simp) (holds_set hu 0 h5) ?_
      rw [Finset.sum_Ico_succ_top k2, ← add_assoc, show 31 * i.val + j.val = 31 * i.val + k.val - 1 from by rw [hj]; exact (Nat.add_sub_assoc (by omega) _).symm]
      simp [eg]
    · rintro it it' ⟨s, u⟩ e ⟨-, hs, hu⟩
      simp only [powers.Powers.sum_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
      rw [show (31#usize).val = 31 from rfl] at hs hu
      exact ⟨_, rfl, by convert hs using 1; omega, by rw [Finset.sum_range_succ]; exact hu⟩
    · rintro ⟨s, u⟩ h
      exact (spec_ok _).2 ⟨_, rfl, h⟩
  · rintro it it' ⟨s, u⟩ e ⟨-, hu⟩
    simp only [powers.Powers.sum_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, hu⟩
def verdictOf (R : Rig Γ) (g : Bytes) (w : F) (v : Place Γ) : List F := padded R Γ.row.T "pingo/helped-power-verdict" (input g [v])
  [Γ.places.weight R.K.j * (common R "pingo/helped-power-blind" g Γ.row.T)[v.val]! * w]
theorem verdict_spec (e : powers.Powers) {x w} (hx : Is x w) : powers.Powers.verdict e p x ⦃ out e' =>
    bytes out.val = ((finRange _).filter (· ≠ R.K.j)).flatMap (fun v => (verdictOf R (bytes e.g.val) w v).flatMap putF) ∧ out.length ≤ 32 * 17 ∧
    ∃ k, e' = { e with kept := k } ∧ Holds k.val.val (verdictOf R (bytes e.g.val) w R.K.j) ⦄ := by
  have hw := c.words; have := hw.max; have f := c.basics; have := R.K.j.isLt
  unfold powers.Powers.verdict powers.Powers.verdict_loop
  simp only [lift, bind_tc_ok, alloc.vec.Vec.index_slice_index]
  refine spec_bind (common_spec c (namedW "pingo/helped-power-blind" (by simp)) _ (by simp) _ (by simp [f.1]; omega)) fun bl hb => ?_
  rw [← bind_assoc]
  refine spec_bind (weight_at c _ (by simp [f.1])) fun wt iw => ?_
  step as ⟨i, hi⟩
  rw [show p.set.len.val = Γ.row.T by simp [f.1], Array.val_to_slice] at hb
  have lb : bl.val.val.length = Γ.row.T := by rw [hb.length]; simp [common]
  set G := fun v => (verdictOf R (bytes e.g.val) w v).flatMap putF
  refine spec_bind (index_loop _ (fun i (u : Zv × alloc.vec.Vec U8) => (R.K.j.val < i → Holds u.1.val.val (verdictOf R (bytes e.g.val) w R.K.j)) ∧
      bytes u.2.val = (((finRange _).take i).filter (· ≠ R.K.j)).flatMap G ∧ u.2.val.length ≤ 32 * i)
    (fun u : Zv × alloc.vec.Vec U8 => Holds u.1.val.val (verdictOf R (bytes e.g.val) w R.K.j) ∧ bytes u.2.val = ((finRange _).filter (· ≠ R.K.j)).flatMap G ∧
      u.2.val.length ≤ 32 * 17) _ _ _ (by simp) ⟨by simp, rfl, by simp⟩ ?_ ?_) ?_
  · rintro v it it' ⟨k, o⟩ hv e' ⟨h1, h2, h3⟩
    have hv : v.val < Γ.row.T := by simpa [f.1] using hv
    dsimp only at h1 h2 h3
    simp only [powers.Powers.verdict_loop.body, e', bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, alloc.vec.Vec.deref_mut]
    step as ⟨a, ha⟩
    step with mul_is iw (holds_at hb (by omega) ha) as ⟨b, hb'⟩
    step with mul_is hb' hx as ⟨d, hd⟩
    step as ⟨y, hy⟩
    step with input_spec hw e.g as ⟨nm, hn⟩
    refine spec_bind (pad_spec c (namedW "pingo/helped-power-verdict" (by simp)) _ (by simp [f.1]) _ _
      (holds_of (by rw [hy]; rfl) (one_vec hd) rfl)) fun s hs => ?_
    have hs : Holds s.val (verdictOf R (bytes e.g.val) w ⟨v.val, hv⟩) := by simpa [verdictOf, hn, f.1, nats] using hs
    have tk : (finRange Γ.row.T).take (v.val + 1) = (finRange Γ.row.T).take v.val ++ [⟨v.val, hv⟩] := by
      rw [List.take_succ_eq_append_getElem (by simpa using hv)]; simp
    split
    · have ev : (⟨v.val, hv⟩ : Place Γ) = R.K.j := Fin.ext (by rename_i h; rw [← f.2.1, ← h])
      exact (spec_ok _).2 ⟨_, rfl, fun _ => ev ▸ hs, by rw [tk, ev, h2]; simp, by dsimp only; omega⟩
    · have nv : (⟨v.val, hv⟩ : Place Γ) ≠ R.K.j := fun h => by rename_i n; exact n (by have := congrArg Fin.val h; scalar_tac)
      refine spec_bind (write_spec hw _ (holds_of (by simp) hs rfl) (by simp [verdictOf, padded_length])) fun q hq => ?_
      have lq : q.val.length = 32 := by have := congrArg List.length hq; rw [putF_all_length] at this; simpa [verdictOf, padded_length] using this
      have lq' : q.deref.val.length = 32 := by simpa using lq
      step as ⟨o', ho⟩
      refine ⟨_, rfl, fun h => h1 (by have := Fin.val_ne_of_ne nv; simp at this; omega), ?_, by simp [ho, lq]; omega⟩
      rw [tk, ho]; simp [List.filter_append, nv, h2, hq, G]
  · rintro it it' ⟨k, o⟩ e' ⟨h1, h2, h3⟩
    simp only [powers.Powers.verdict_loop.body, e', bind_tc_ok, uncurry_apply_pair, spec_ok]
    have n : p.set.len.val = Γ.row.T := by simp [f.1]
    rw [n] at h1 h2 h3
    exact ⟨_, rfl, h1 (by omega), by rwa [List.take_of_length_le (by simp)] at h2, by dsimp only at *; omega⟩
  · rintro ⟨k, o⟩ ⟨h1, h2, h3⟩
    exact (spec_ok _).2 ⟨h2, h3, k, rfl, h1⟩

end Refine.PingoHelped.Ahead
