import Refine.RimeEarned.Proof.Bits
import Refine.RimeEarned.Proof.Params
import Refine.RimeEarned.Proof.Pack.Take
import Refine.RimeEarned.Proof.Pack.Coarse
/-! # Lengths, and the calls on EncA -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
open Packing

theorem IsRow.fitL (h : IsRow x ρ) : Packing.Fit x.l.val := h.l ▸ (rows_fit ρ h.1).1
theorem IsRow.fitZero (h : IsRow x ρ) : Packing.Fit x.l0.val := h.l0 ▸ rows_zero ρ h.1
theorem IsRow.fitFine (h : IsRow x ρ) : Packing.Fit x.fine.val := h.fine ▸ (rows_fit ρ h.1).2
theorem coarse_len_spec (h : IsRow x ρ) : pack.coarse_len x ⦃ r => r.val = ρ.lenA ⦄ := by
  unfold pack.coarse_len
  have := h.sizes.len.1
  have := h.sizes.nP
  refine spec_bind (row_places_spec h) fun i hi => ?_
  step as ⟨i1, h1⟩
  step with grouped_len_spec x.l0 256#usize h.fitZero (by simp) as ⟨i2, h2⟩
  rw [h.l0] at h2
  have h2 : i2.val = encLen ρ.L0 256 := h2
  unfold Row.lenA at *
  step as ⟨i3, h3⟩
  refine spec_bind (row_places_spec h) fun i4 h4 => ?_
  step as ⟨i5, h5⟩
  step with grouped_len_spec x.l i5 h.fitL (by omega) as ⟨i6, h6⟩
  rw [h.l, h5, h4] at h6
  step as ⟨r, hr⟩
  omega
theorem fine_len_spec (h : IsRow x ρ) : pack.fine_len x ⦃ r => r.val = ρ.lenB ⦄ := by
  unfold pack.fine_len
  have := h.sizes.nR
  refine spec_bind (row_refined_spec h) fun i hi => ?_
  exact spec_mono (grouped_len_spec x.fine i h.fitFine (by omega)) fun r hr => by rw [hr, h.fine, hi]; rfl
theorem encA_length (h : ρ ∈ rows) {v : List ℕ} (hv : v.length = ρ.nP) : (ρ.encA v).length = ρ.lenA := by
  have (w : List ℕ) : (w.flatMap (integerToBits · 4)).length = 4 * w.length := by
    induction w with
    | nil => rfl
    | cons a v ih => rw [List.flatMap_cons, List.length_append, ih, itb_length, List.length_cons]; ring
  rw [encA_nib hv, List.length_append, List.length_append, zero_length h, enc_length (rows_fit ρ h).1.2.2.1, nib, btb_eq, le_length, this,
    List.length_drop, los_length, his, List.length_map, List.length_range, Row.lenA]
  have := nP_even ρ; omega
theorem encB_length (h : ρ ∈ rows) {v : List ℕ} (hv : v.length = ρ.nR) : (ρ.encB v).length = ρ.lenB := by
  rw [RimeCapped.Row.encB, enc_length (rows_fit ρ h).2.2.2.1, hv]; rfl
theorem Packing.nats_get {l : List U16} {p : ℕ} (hp : p < l.length) : (nats l)[p]! = l[p].val := by
  rw [getElem!_pos _ _ (by simpa)]; simp [nats]
theorem Packing.steps_word (h : IsRow x ρ) {p : ℕ} {s : U32} (hs : s.val = ρ.steps p) :
    (UScalar.cast .U16 s).val = ρ.steps p ∧ 16 ≤ ρ.steps p ∧ ρ.steps p ≤ 32 := by
  have := h.sizes.grid p
  refine ⟨?_, this.1, this.2.1⟩
  rw [UScalar.cast_val_eq, hs]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 16; omega)
theorem put_coarse_spec (h : IsRow x ρ) (out : alloc.vec.Vec U8) (v : Slice U16) (hv : Coarse ρ ρ.nP (nats v.val)) (ho : out.length ≤ 2 ^ 31) :
    pack.put_coarse out x v ⦃ r => bytes r.val = bytes out.val ++ ρ.encA (nats v.val) ⦄ := by
  unfold pack.put_coarse
  have big := @usize_big
  have hv1 : v.val.length = ρ.nP := by simpa using hv.1
  have hP := h.sizes.nP
  have ho' : out.val.length ≤ 2 ^ 31 := ho
  have hA := h.sizes.len.1
  unfold Row.lenA at hA
  refine spec_bind (row_places_spec h) fun i3 h3 => ?_
  step as ⟨i2, h2⟩
  have e2 : i2.val = ρ.nP / 2 := by omega
  have dl := his_lt h.1 hv
  refine spec_bind (Pₘ := fun o => bytes o.val = bytes out.val ++ pairs (his ρ (nats v.val)) (ρ.nP / 2)) ?_ fun o eo => ?_
  · unfold pack.put_coarse_loop0
    refine index_loop _ (fun k (o : alloc.vec.Vec U8) => bytes o.val = bytes out.val ++ pairs (his ρ (nats v.val)) k)
      _ _ _ _ (by simp) (by simp [pairs]) ?_ ?_
    · intro p it it' o hp e ho
      have hp : p.val < ρ.nP / 2 := by omega
      have lo : o.val.length = out.val.length + p.val := by simpa [pairs] using congrArg List.length ho
      simp only [pack.put_coarse_loop0.body, e, bind_tc_ok]
      step as ⟨j0, hj0⟩
      refine spec_bind (steps_spec h j0) fun s hs => ?_
      obtain ⟨hl', l8, -⟩ := steps_word h hs
      step as ⟨l, hl⟩
      rw [← hl, hj0] at hl'
      rw [hj0] at l8
      step as ⟨j, hj⟩
      step as ⟨a, ha⟩
      step as ⟨a1, ha1⟩
      step as ⟨j3, hj3⟩
      step as ⟨j4, hj4⟩
      step as ⟨b, hb⟩
      step as ⟨b1, hb1⟩
      have ea : a1.val = (his ρ (nats v.val))[2 * p.val]! := by
        rw [his, range_get _ (by omega), nats_get (by omega), ha1, ha, hl']; simp only [hj]
      have eb : b1.val = (his ρ (nats v.val))[2 * p.val + 1]! := by
        have : ρ.steps (2 * p.val + 1) = ρ.steps (2 * p.val) := by
          rw [Row.steps_eq, Row.steps_eq]; exact if_congr (by omega) rfl rfl
        rw [his, range_get _ (by omega), nats_get (by omega), hb1, hb, hl', this]; simp only [hj4, hj3]
      have := ea ▸ dl (2 * p.val)
      have := eb ▸ dl (2 * p.val + 1)
      step as ⟨i7, h7⟩
      step as ⟨i8, h8⟩
      step as ⟨i9, h9⟩
      step as ⟨o1, e1⟩
      refine ⟨_, rfl, ?_⟩
      have e9 : byte i9 = Fin.ofNat 256 (a1.val + 16 * b1.val) := Fin.ext (by rw [byte_val, h9, UScalar.cast_val_eq, h8, h7]; rfl)
      rw [e1, bytes_append, ho, pairs, pairs, List.range_succ, List.map_append, List.append_assoc, List.map_singleton, ← ea, ← eb, ← e9]
      rfl
    · intro it it' o e ho
      simp only [pack.put_coarse_loop0.body, e, bind_tc_ok]
      exact ⟨_, rfl, e2 ▸ ho⟩
  refine spec_bind (Pₘ := fun w => nats w.val = los ρ (nats v.val)) ?_ fun w ew => ?_
  · unfold pack.put_coarse_loop1
    refine index_loop _ (fun k (w : alloc.vec.Vec U16) => nats w.val = (List.range k).map fun p => (nats v.val)[p]! % ρ.steps p)
      _ _ _ _ (by simp) (by simp [nats]) ?_ ?_
    · intro p it it' w hp e hw
      have hp : p.val < ρ.nP := by omega
      have lw : w.val.length = p.val := by simpa using congrArg List.length hw
      simp only [pack.put_coarse_loop1.body, e, bind_tc_ok]
      step as ⟨a, ha⟩
      refine spec_bind (steps_spec h p) fun s hs => ?_
      obtain ⟨hl', l8, -⟩ := steps_word h hs
      step as ⟨l, hl⟩
      rw [← hl] at hl'
      step as ⟨a1, ha1⟩
      step as ⟨w1, e1⟩
      refine ⟨_, rfl, ?_⟩
      rw [e1, nats_append, hw, List.range_succ, List.map_append, List.map_singleton, nats_get (by omega), ← ha, ← hl', ← ha1]; rfl
    · intro it it' w e hw
      simp only [pack.put_coarse_loop1.body, e, bind_tc_ok]
      exact ⟨_, rfl, by rw [hw, h3]; rfl⟩
  have lo : o.val.length = out.val.length + ρ.nP / 2 := by simpa [pairs] using congrArg List.length eo
  have lw : w.val.length = ρ.nP := by rw [← nats_length, ew, los_length]
  step as ⟨s, es, ls⟩
  have es' : nats s.val = (los ρ (nats v.val)).take 256 := by rw [es, ← ew, nats, nats, ← List.map_take, List.slice, List.drop_zero]
  refine spec_bind (put_groups_spec o s x.l0 h.fitZero (by rw [es', h.l0]; exact zero_lt h.1 hv.1) (by scalar_tac)
    (by simp only [alloc.vec.Vec.length]; omega)) fun o2 e2 => ?_
  rw [es', h.l0] at e2
  have l2 : o2.val.length = o.val.length + encLen ρ.L0 256 := by
    have := congrArg List.length e2
    rwa [List.length_append, zero_length h.1, bytes_length, bytes_length] at this
  step as ⟨s1, es1, ls1⟩
  have es1' : nats s1.val = (los ρ (nats v.val)).drop 256 := by rw [es1, ← ew, nats, nats, List.map_drop]
  refine spec_mono (put_groups_spec o2 s1 x.l h.fitL (by rw [es1', h.l]; exact rest_lt h.1 hv.1) (by scalar_tac)
    (by simp only [alloc.vec.Vec.length]; omega)) fun r hr => ?_
  rw [hr, e2, eo, es1', h.l, encA_eq h.1 hv]
  simp only [List.append_assoc]
theorem Packing.vec_mut {T : Type} (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    v.index_mut_usize i ⦃ x back => x = v.val[i.val] ∧ ∀ y, (back y).val = v.val.set i.val y ⦄ := by
  step as ⟨x, back, hx, hb⟩
  exact ⟨hx, fun y => by rw [hb]; simp⟩
theorem take_coarse_spec (h : IsRow x ρ) (b : Slice U8) (hb : b.length = ρ.lenA) :
    pack.take_coarse x b ⦃ r => Gives (nats ·.val = ·) r (must .malformed (ρ.decA (bytes b.val))) ⦄ := by
  unfold pack.take_coarse
  have big := @usize_big
  have hA := h.sizes.len.1
  have hb' : b.val.length = ρ.nP / 2 + encLen ρ.L0 256 + encLen ρ.L (ρ.nP - 256) := hb
  have hP := h.sizes.nP
  unfold Row.lenA at hA
  rw [decA_eq h.1 (by simp; omega)]
  refine spec_bind (row_places_spec h) fun i hi => ?_
  step as ⟨i1, h1⟩
  step with grouped_len_spec x.l0 256#usize h.fitZero (by simp) as ⟨i2, h2⟩
  rw [h.l0] at h2
  have h2 : i2.val = encLen ρ.L0 256 := h2
  step as ⟨a, ha⟩
  have ea : a.val = ρ.nP / 2 + encLen ρ.L0 256 := by omega
  step as ⟨i4, h4⟩
  have e4 : i4.val = ρ.nP / 2 := by omega
  step as ⟨s, es, ls⟩
  have es' : bytes s.val = part (bytes b.val) (ρ.nP / 2) (encLen ρ.L0 256) := by
    rw [es, List.slice, bytes_take, bytes_drop, ea, e4, Nat.add_sub_cancel_left]; rfl
  refine spec_bind (take_groups_spec s x.l0 256#usize h.fitZero (by simp)
    (by rw [h.l0]; show s.length = encLen ρ.L0 256; omega)) fun r hr => ?_
  rw [h.l0, es'] at hr
  have hr : Gives (nats ·.val = ·) r (must .malformed (decode (fun v => v.length = 256 ∧ ∀ x ∈ v, x < ρ.L0) (enc ρ.L0)
    (part (bytes b.val) (ρ.nP / 2) (encLen ρ.L0 256)))) := hr
  cases hz : decode (fun v => v.length = 256 ∧ ∀ x ∈ v, x < ρ.L0) (enc ρ.L0) (part (bytes b.val) (ρ.nP / 2) (encLen ρ.L0 256)) with
  | none =>
    rw [hz] at hr
    match r, hr with
    | .Err e, hr =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, core.convert.FromSame.from,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
      exact (spec_ok _).2 hr
  | some z =>
  rw [hz] at hr
  obtain ⟨z1, -⟩ := of_decode hz
  match r, hr with
  | .Ok v, hr =>
  have hv : nats v.val = z := hr
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Option.bind_some]
  step as ⟨s1, es1, ls1⟩
  step as ⟨i6, h6⟩
  have e6 : i6.val = ρ.nP - 256 := by rw [h6, hi]
  refine spec_bind (take_groups_spec s1 x.l i6 h.fitL (by omega) (by rw [es1, List.length_drop, h.l, e6]; omega)) fun r hr => ?_
  rw [h.l, e6, es1, ea, bytes_drop] at hr
  cases hd : decode (fun v => v.length = ρ.nP - 256 ∧ ∀ x ∈ v, x < ρ.L) (enc ρ.L) ((bytes b.val).drop (ρ.nP / 2 + encLen ρ.L0 256)) with
  | none =>
    rw [hd] at hr
    match r, hr with
    | .Err e, hr =>
      simp only [bind_tc_ok, core.convert.FromSame.from,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
      exact (spec_ok _).2 hr
  | some y =>
  rw [hd] at hr
  obtain ⟨y1, -⟩ := of_decode hd
  match r, hr with
  | .Ok u, hr =>
  have hu : nats u.val = y := hr
  have lv : v.val.length = 256 := by rw [← z1.1, ← hv, nats_length]
  have lu : u.val.length = ρ.nP - 256 := by rw [← y1.1, ← hu, nats_length]
  simp only [bind_tc_ok]
  refine spec_bind (extend_spec' core.clone.CloneU16 (fun _ => rfl) v u.deref (by rw [deref_val]; omega)) fun o eo => ?_
  rw [deref_val] at eo
  have eo' : nats o.val = z ++ y := by rw [eo, nats_append, hv, hu]
  refine spec_bind (Pₘ := fun w => nats w.val = (List.range ρ.nP).map fun p => (z ++ y)[p]! + ρ.steps p * top (bytes b.val) p) ?_
    fun w hw => (spec_ok _).2 hw
  unfold pack.take_coarse_loop
  refine index_loop _ (fun k (w : alloc.vec.Vec U16) => w.val.length = ρ.nP ∧ ∀ p < ρ.nP,
    (nats w.val)[p]! = (z ++ y)[p]! + if p < k then ρ.steps p * top (bytes b.val) p else 0) _ _ _ _ (by simp)
    ⟨by rw [eo, List.length_append, lv, lu]; omega, fun p _ => by simp [eo']⟩ ?_ ?_
  · rintro p it it' w hp e ⟨lw, hw⟩
    have hp : p.val < ρ.nP := by omega
    simp only [pack.take_coarse_loop.body, e, bind_tc_ok]
    refine spec_bind (steps_spec h p) fun s hs => ?_
    obtain ⟨hl', -, l31⟩ := steps_word h hs
    step as ⟨l, hl⟩
    rw [← hl] at hl'
    step as ⟨j2, hj2⟩
    step as ⟨j3, hj3⟩
    step as ⟨j4, hj4⟩
    step as ⟨j5, hj5⟩
    step as ⟨j6, hj6⟩
    step as ⟨j7, hj7⟩
    step as ⟨j8, hj8⟩
    have t : j8.val = top (bytes b.val) p.val := by
      rw [hj8, hj7]
      refine (Scalar.and_low (k := 4) rfl).trans ?_
      rw [hj6, Nat.shiftRight_eq_div_pow, hj5, hj4, hj3, top, getElem!_pos (bytes b.val) _ (by simp; omega)]
      simp [bytes, hj2]
    have t16 : j8.val < 16 := t ▸ Nat.mod_lt _ (by norm_num)
    have : l.val * j8.val ≤ 44 * 16 := Nat.mul_le_mul (by omega) (by omega)
    step as ⟨j9, hj9⟩
    step with vec_mut w p (by omega) as ⟨c, back, hc, hback⟩
    have ec : c.val = (z ++ y)[p.val]! := by
      have := hw _ hp; rw [nats_get (by omega), if_neg (lt_irrefl _)] at this; rw [hc, this, add_zero]
    have := joined_lt z1 y1 hp
    step as ⟨d, hd⟩
    refine ⟨_, rfl, by rw [hback, List.length_set, lw], fun q hq => ?_⟩
    have := hw q hq
    rw [nats_get (by omega)] at this
    rw [nats_get (by rw [hback, List.length_set]; omega)]
    simp only [hback, List.getElem_set]
    by_cases c : p.val = q
    · subst c; rw [if_pos rfl, if_pos (by omega), hd, ec, hj9, hl', t]
    · rw [if_neg c, this]; congr 1; exact if_congr (by omega) rfl rfl
  · rintro it it' w e ⟨lw, hw⟩
    simp only [pack.take_coarse_loop.body, e, bind_tc_ok]
    refine ⟨_, rfl, List.ext_getElem (by simp [lw]) fun p h1 h2 => ?_⟩
    have hp : p < ρ.nP := by simpa using h2
    have := hw p hp
    rw [getElem!_pos (nats w.val) p h1, if_pos (by omega)] at this
    rw [this, List.getElem_map, List.getElem_range]
end Refine.RimeEarned
