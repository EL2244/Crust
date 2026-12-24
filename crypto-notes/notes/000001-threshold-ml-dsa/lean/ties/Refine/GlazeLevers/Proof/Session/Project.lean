import Refine.GlazeLevers.Proof.Session.Gate
/-! # Project -/
noncomputable section
namespace Refine.GlazeLevers.Session
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_levers Classical
open glaze_lasting (error.Abort zq.Zq)
open Glaze (Runs Words64 text)
open GlazeLasting hiding Sess Plan Loaded Step Move Early SessionIs Goes Sends EarlyIs planOf moveOf IsLoaded IsWrite IsVectors Store IsStore
open GlazeLasting.Session hiding Fns Laws Base Claim Small text deref_val
open GlazeLevers.Sums
open GlazeSamples (Loaded Macs IsLoaded IsWrite)
open Refine.MoulinUnaided (secret_new secret_deref secret_push secret_extend Word)
open Refine.MoulinUnaided.Engine (push_loop set_loop push_val)
open MoulinUnaided.Ring (big wrap wrap_eq)
open MoulinUnaided.Wire (formOf)

theorem half_size {b : ℕ} {H : ℤ} (hb : 74 ≤ b ∧ b ≤ 77) (hH : H = 2 ^ (b - 1)) : 2 ^ 73 ≤ H ∧ H ≤ 2 ^ 76 ∧ (2 : ℤ) ^ b = 2 * H := by
  obtain ⟨h1, h2⟩ := hb; subst hH; interval_cases b <;> norm_num
variable [X : glaze_lasting_levers.Ext] (w : Words64) {s : session.Session} {σ : Sess}
theorem moved_loop (y : alloc.vec.Vec _) (m : alloc.vec.Vec I128) {Y M : List ℤ} (hy : y.val.map big = Y) (hm : m.val.map (·.val) = M)
    {n : Usize} (ly : Y.length = n.val) (lm : M.length = n.val) (sy : ∀ x ∈ Y, |x| < 2 ^ 80) (sm : ∀ x ∈ M, |x| < 2 ^ 86) (bits : U32) {H : ℤ}
    (hb : 74 ≤ bits.val ∧ bits.val ≤ 77) (hH : H = 2 ^ (bits.val - 1)) :
    session.Session.project_on_loop0 ⟨0#usize, n⟩ y m 0#u64 bits ⦃ r => r.1.val.length = n.val ∧ (∀ i < n.val, r.1.val[i]!.val = Y[i]! + M[i]! + H) ∧
      (r.2.val = 0 ↔ ∀ i < n.val, -H ≤ Y[i]! + M[i]! ∧ Y[i]! + M[i]! < H) ⦄ := by
  have sH := half_size hb hH
  have l1 : y.val.length = n.val := by simpa [← hy] using ly
  have l2 : m.val.length = n.val := by simpa [← hm] using lm
  unfold session.Session.project_on_loop0
  refine index_loop _ (fun k (r : alloc.vec.Vec I128 × U64) => r.1.val.length = n.val ∧ (∀ i < n.val, r.1.val[i]!.val = if i < k then Y[i]! + M[i]! + H else M[i]!) ∧
      (r.2.val = 0 ↔ ∀ i < k, -H ≤ Y[i]! + M[i]! ∧ Y[i]! + M[i]! < H)) _ _ _ _ (by simp) ⟨l2, fun i hi => ?_, by simp⟩ ?_ ?_
  · rw [getElem!_pos m.val i (by omega), if_neg (by simp)]; exact get_of_map (f := fun x : I128 => x.val) hm _
  · rintro i it it' ⟨v, ov⟩ hi e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    simp only [session.Session.project_on_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, secret_deref, secret_mut, lift]
    step as ⟨a, ha⟩; step as ⟨b, hb⟩
    have ea : a.val = M[i.val]! := by have := h2 _ hi; rwa [if_neg (lt_irrefl _), getElem!_pos v.val i.val (by omega), ← ha] at this
    have eb : big b = Y[i.val]! := by rw [hb]; exact get_of_map hy _
    have s1 := abs_lt.1 (sy Y[i.val]! (by rw [getElem!_pos Y _ (by omega)]; exact List.getElem_mem _))
    have s2 := abs_lt.1 (sm M[i.val]! (by rw [getElem!_pos M _ (by omega)]; exact List.getElem_mem _))
    refine spec_bind (MoulinUnaided.Ring.low_i128_spec b) fun c hc => ?_
    rw [eb, bmod_small (by rw [abs_lt]; omega)] at hc
    step as ⟨k, hk⟩
    refine spec_bind (shl_of 1#i128 1 rfl (by omega) k (by omega)) fun d hd => ?_
    rw [hk, Nat.cast_one, one_mul, ← hH] at hd
    have e1 := wrap_add a c (by rw [abs_lt]; omega)
    have e2 := wrap_add (core.num.I128.wrapping_add a c) d (by rw [abs_lt]; omega)
    generalize core.num.I128.wrapping_add (core.num.I128.wrapping_add a c) d = t at e2 ⊢
    step as ⟨u, back, hu, hback⟩
    step as ⟨t', ht'⟩
    · simp [hback]; omega
    obtain rfl : t' = t := by simp [ht', hback]
    have c128 := hcast128 t'
    step as ⟨p, hp⟩; step as ⟨k, hk⟩; step as ⟨q, hq⟩
    have eq : q.val = (IScalar.hcast .U128 t').val / 2 ^ bits.val := by
      rw [hq, hp, hk, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add, show 64 + (bits.val - 64) = bits.val by omega]
    have lt : (IScalar.hcast .U128 t').val < 2 ^ 128 := by scalar_tac
    have ec : (UScalar.cast .U64 q).val = q.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by
      rw [eq]; exact Nat.div_lt_of_lt_mul (lt.trans_le (by rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by simp; omega))))
    refine ⟨_, rfl, by simp [hback, h1], fun j hj => ?_, ?_⟩
    · by_cases c : j = i.val
      · subst c; rw [if_pos (by omega), ← ea, ← hc]; simp [hback, h1, hi]; omega
      · have := h2 j hj
        simp only [hback, alloc.vec.Vec.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)] at this ⊢
        rw [this]; simp [show j < i.val + 1 ↔ j < i.val by omega]
    · rw [UScalar.val_or, Nat.or_eq_zero_iff, h3, ec, eq, Nat.forall_lt_succ_right]
      refine and_congr_right fun _ => ?_
      rw [Nat.div_eq_zero_iff_lt (by positivity), ← Int.ofNat_lt, Nat.cast_pow, Nat.cast_ofNat, sH.2.2]; omega
  · rintro it it' ⟨v, ov⟩ e ⟨h1, h2, h3⟩
    simp only [session.Session.project_on_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h1, fun i hi => by simpa [hi] using h2 i hi, h3⟩
omit X in
theorem sent_loop (m : alloc.vec.Vec I128) (z : alloc.vec.Vec I128) (hz : z.val = []) {n : Usize} (lm : m.val.length = n.val) (few : n.val ≤ 99) (bits : U32) {H : ℤ}
    (hb : 74 ≤ bits.val ∧ bits.val ≤ 77) (hH : H = 2 ^ (bits.val - 1)) (hm : ∀ i < n.val, 0 ≤ m.val[i]!.val ∧ m.val[i]!.val < 2 ^ 77) :
    session.Session.project_on_loop1 ⟨0#usize, n⟩ z m bits (alloc.vec.Vec.with_capacity U128 n) ⦃ r =>
      r.1.val.map (·.val) = (List.range n.val).map (fun i => m.val[i]!.val - H) ∧ nats r.2.val = (List.range n.val).map fun i => m.val[i]!.val.toNat ⦄ := by
  have sH := half_size hb hH
  unfold session.Session.project_on_loop1
  refine index_loop _ (fun k (r : alloc.vec.Vec I128 × alloc.vec.Vec U128) => r.1.val.map (·.val) = (List.range k).map (fun i => m.val[i]!.val - H) ∧
    nats r.2.val = (List.range k).map fun i => m.val[i]!.val.toNat) _ _ _ _ (by simp) (by simp [hz, nats, alloc.vec.Vec.with_capacity]) ?_ ?_
  · rintro i it it' ⟨v, u⟩ hi e ⟨h1, h2⟩
    have l1 : v.val.length = i.val := by simpa using congrArg List.length h1
    have l2 : u.val.length = i.val := by simpa [nats] using congrArg List.length h2
    simp only [session.Session.project_on_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, secret_deref, lift]
    step as ⟨a, ha⟩
    have ea : m.val[i.val]! = a := by rw [ha, getElem!_pos m.val i.val (by omega)]
    have r := hm _ hi; rw [ea] at r
    refine spec_bind (push_val _ _ (by omega)) fun u' hu => ?_
    step as ⟨b, hb⟩
    obtain rfl : b = a := by rw [ha, hb]
    step as ⟨k, hk⟩
    refine spec_bind (shl_of 1#i128 1 rfl (by omega) k (by omega)) fun d hd => ?_
    rw [hk, Nat.cast_one, one_mul, ← hH] at hd
    step as ⟨x, hx⟩
    refine spec_bind (push_val _ _ (by omega)) fun v' hv => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · simp only [hv, List.map_append, h1, List.range_succ, List.map_singleton, ea, hx, hd]
    · have := hcast128 b
      simp only [hu, List.range_succ, List.map_append, ← h2, List.map_singleton, ea, nats]
      congr 2; omega
  · rintro it it' ⟨v, u⟩ e q
    simp only [session.Session.project_on_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, q⟩

include w
theorem project_law [Class.Laws] [M : Matrix.Laws] (t) (h : SessionIs s σ) :
    Runs (s.project t) (project σ (bytes t.val)).run fun r => Goes σ 3 (Sends σ .project) r.1 r.2 := by
  have f := h.fine; have fs := fits_small f.plan; have sm := sess_small σ; have := big_size; have := Sums.degree_val
  have ec : s.plan.class = σ.plan.cls := congrArg Plan.cls h.plan
  have es : s.plan.samples.val = σ.plan.samples := congrArg Plan.samples h.plan
  have W := wide_of w; unfold MoulinUnaided.Wire.Wide at W
  unfold session.Session.project project
  refine Runs.step ?_; step as ⟨n, en⟩
  have en : n.val = σ.plan.n := by rw [en, fs.2.2.2.2.1, es, Sums.degree_val]
  rw [go_opt, ← en, ← ec]
  refine Runs.bind (M.read _ t _ (by omega)) fun m G _ hm => ?_
  rw [en, ec] at hm; rw [ec]
  unfold session.Session.project_on
  refine turn_gate h.numbers.2.1 2#u8 (fun e => by simp [residual_err, stopped h.plan, ended]) fun st => ?_
  have st : σ.stage = 2 := st
  simp only [ended]
  refine Runs.step (spec_mono (M.short hm) fun b hb => gate (check_alike _ _ hb) (fun e _ => by simp [residual_err, stopped h.plan]) fun _ _ _ _ => ?_)
  have ph := f.phase (by omega); have hz := f.z; rw [if_pos (by omega)] at hz; rw [if_neg (by omega)] at ph
  simp only [secret_deref, bind_tc_ok]
  refine Runs.step (spec_mono (M.times _ hm (by rw [← ph.1, ← h.integers.1]; simp) fun a ha => ph.2.1 _ (by
    rw [← h.integers.1]; exact List.mem_map_of_mem (f := fun x : I64 => x.val) (by rwa [deref_val] at ha))) fun v ⟨hv, sv⟩ => ?_)
  rw [deref_val, h.integers.1] at hv
  have lM : (GlazeLasting.Matrix.times G σ.phase).length = σ.plan.rows := by simp [GlazeLasting.Matrix.times, hm.rows.1]; rfl
  have lv : v.len.val = σ.plan.rows := by rw [← lM, ← hv]; simp
  refine Runs.step (spec_mono (constants_spec (s := ended s) h.plan) fun c ⟨_, _, zb, _⟩ => ?_)
  generalize hH : (2 : ℤ) ^ (σ.kind.zBits - 1) = H
  have sH := half_size ⟨sm.2.2.2.2.1, sm.2.2.2.2.2.1⟩ hH.symm
  refine Runs.step (spec_mono (moved_loop _ _ h.integers.2.1 hv (hz.2.1.trans lv.symm) (lM.trans lv.symm) hz.2.2 (fun x hx => ?_) c.z_bits (by omega) (zb ▸ hH.symm))
    fun ⟨mv, ov⟩ ⟨l1, g1, g2⟩ => ?_)
  · rw [← hv] at hx; obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx; exact sv a ha
  rw [lv] at l1 g1 g2
  generalize GlazeLasting.Matrix.times G σ.phase = M at *
  have eZ : List.zipWith (· + ·) σ.y M = (List.range σ.plan.rows).map fun i => σ.y[i]! + M[i]! :=
    List.ext_getElem (by simp [hz.2.1, lM]) fun i p q => by
      have : i < σ.plan.rows := by simpa using q
      simp [hz.2.1, lM, this]
  rw [eZ]
  dsimp only at l1 g1 g2
  simp only [Std.uncurry_apply_pair]
  refine gate (check_alike _ _ (by simp only [decide_eq_true_eq, List.forall_mem_map, List.mem_range, ← g2]; scalar_tac))
    (fun e _ => by simp [residual_err, stopped h.plan]) fun _ _ ok _ => Runs.some ?_
  have ok := need_ok ok
  simp only [List.forall_mem_map, List.mem_range] at ok
  simp only [ct.open_slice, bind_tc_ok]
  have l2 : (alloc.vec.Vec.len mv).val = σ.plan.rows := by simpa using l1
  refine spec_bind (sent_loop mv _ (by simpa [hz.1] using h.integers.2.2) (by simp) (by omega) c.z_bits (by omega) (zb ▸ hH.symm)
    fun i hi => by have := ok i (l2 ▸ hi); rw [g1 i (l2 ▸ hi)]; omega) fun ⟨z, sent⟩ ⟨q1, q2⟩ => ?_
  rw [l2] at q1 q2
  have e1 : z.val.map (·.val) = (List.range σ.plan.rows).map fun i => σ.y[i]! + M[i]! :=
    q1.trans (List.map_congr_left fun i hi => by rw [g1 i (List.mem_range.1 hi)]; ring)
  have e2 : nats sent.val = ((List.range σ.plan.rows).map fun i => σ.y[i]! + M[i]!).map fun x => (x + H).toNat := by
    rw [List.map_map]; exact q2.trans (List.map_congr_left fun i hi => by rw [g1 i (List.mem_range.1 hi)]; rfl)
  have l3 : sent.val.length = σ.plan.rows := by simpa using nats_len e2
  have most : σ.plan.rows * σ.kind.zBits ≤ 99 * 77 := Nat.mul_le_mul (by omega) (by omega)
  unfold moulin_core.pack.Vector.integers
  simp only [Std.uncurry_apply_pair, bind_tc_ok]
  refine spec_bind (MoulinUnaided.Wire.write_wide (by simp [MoulinUnaided.Wire.Form.Fine, formOf, W, l3, zb]; omega) (by dsimp only; omega) _ (by simp) ?_
    (by simp [formOf, MoulinUnaided.Wire.Form.len, W, l3, zb]; omega)) fun out ho => ?_
  · intro a ha
    rw [deref_val, e2, List.map_map] at ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
    have := ok i (List.mem_range.1 hi)
    show (σ.y[i]! + M[i]! + H).toNat < 2 ^ c.z_bits.val
    rw [zb, Int.toNat_lt (by omega), Nat.cast_pow, Nat.cast_ofNat, sH.2.2]; omega
  simp only [secret_new, lift, bind_tc_ok, spec_ok]
  refine went ⟨by rw [one_vec, ho, ← e2, zb]; simp [bytes], fun ps hp => ?_⟩
    { h with numbers := ⟨h.numbers.1, rfl, h.numbers.2.2⟩, integers := ⟨h.integers.1, rfl, e1⟩, matrix := .some hm, fine :=
      { f with tags := by simpa [st, Sess.size] using f.tags, keys := by simpa [st, Sess.size] using f.keys, phase := fun _ => ⟨ph.1, ph.2.1, fun _ => ph.2.2 (by omega)⟩
               z := by
                 rw [if_neg (by simp)]
                 refine ⟨by simp, fun _ => List.forall_mem_map.2 fun i hi => ?_⟩
                 have := ok i (List.mem_range.1 hi); rw [abs_le]; omega
               verdict := fun _ => f.verdict (by omega), products := nofun, cleared := nofun } } ⟨rfl, rfl, rfl, rfl, fun _ => rfl, rfl⟩
  simp [Plan.fields, sent_plain (hp.symm ▸ show _ < σ.size from h.pairs.2.2.2.2.1) (.inl rfl), MoulinUnaided.Wire.Form.len, Sess.kind]

end Refine.GlazeLevers.Session
