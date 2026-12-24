import Refine.PingoHelped.Proof.Ahead.PowersRelay
/-! # Helpers ahead: the engine for the powers -/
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

theorem rigged_of {R : Rig Γ} {p : engine.Parts} (hw : Words64) {turns} (hp : IsParts p R.K turns) (hc : Counts Γ.places) : ∃ Z z, Rigged R p Z z := by
  obtain ⟨d, hd, -⟩ := hp.row
  exact ⟨⟨false, 1, 1, 1⟩, ⟨false, 1#usize, 1#usize, 1#usize, d.row.t, d.row.active⟩, hw, ⟨_, hp⟩, hc,
    rfl, rfl, rfl, rfl, hd.1.T, hd.1.active, by simp [Form.Fine]⟩
theorem kept_length (R : Rig Γ) (y : Powers) (v) : (sendForms R y v).1.kept.length = v.length := by simp [sendForms, common]
theorem step_loop_spec (hw : Words64) (n r : Usize) (hn : n.val < 2 ^ 16) (hr : r.val ≤ 30) (mu kept : Zv) (x : alloc.vec.Vec field.Fe) {μ K X} (hm : Holds mu.val.val μ)
    (hk : Holds kept.val.val K) (hx : Holds x.val X) (l1 : μ.length = 31 * n.val) (l2 : K.length = n.val) (l3 : X.length = n.val) :
    powers.Powers.step_loop ⟨0#usize, n⟩ mu kept r x ⦃ u => Holds u.val.val (μ.mapIdx fun i y => if i % 31 = r.val then X[i / 31]! + K[i / 31]! else y) ⦄ := by
  have := hw.max; have := hk.length; have := hx.length
  unfold powers.Powers.step_loop
  refine index_loop _ (fun s (u : Zv) => Holds u.val.val (μ.mapIdx fun i y => if i % 31 = r.val ∧ i / 31 < s then X[i / 31]! + K[i / 31]! else y)) _ _ _ _ (by simp)
    (holds_of rfl hm (List.ext_getElem (by simp) fun _ _ _ => by simp)) ?_ ?_
  · intro s it it' u hs e hu
    have lu : u.val.val.length = 31 * n.val := by rw [hu.length]; simpa using l1
    simp only [powers.Powers.step_loop.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step with add_is (holds_at hx (by omega) ha) (holds_at hk (by omega) hb) as ⟨d, hd⟩
    step with top31 as ⟨i, e0⟩
    subst e0
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    have e2 : i2.val = 31 * s.val + r.val := by scalar_tac
    step as ⟨_, back, _, hback⟩
    refine ⟨_, rfl, ?_⟩
    rw [hback]
    refine holds_of (by simp) (holds_set hu i2.val hd) (List.ext_getElem (by simp) fun j j1 j2 => ?_)
    rw [List.getElem_set, List.getElem_mapIdx, List.getElem_mapIdx]
    split
    · rw [if_pos (by omega), show j / 31 = s.val by omega]
    · congr 1; apply propext; omega
  · intro it it' u e hu
    simp only [powers.Powers.step_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, holds_of rfl hu (List.ext_getElem (by simp) fun j j1 j2 => ?_)⟩
    have : j < 31 * n.val := by simpa [l1] using j1
    simp only [List.getElem_mapIdx]; congr 1; apply propext; omega
theorem zero_iff {x v} (h : Is x v) (a b d e : U64) (ex : x.val = [a, b, d, e]) : (a ||| b ||| d ||| e).val = 0 ↔ v = 0 := by
  have : v = 0 ↔ whole x = 0 := by
    rw [← h.2, fe, ZMod.natCast_eq_zero_iff]
    exact ⟨fun k => Nat.eq_zero_of_dvd_of_lt k h.1, fun k => k ▸ dvd_zero _⟩
  rw [this, whole, ex]
  simp [nats, Nat.ofDigits, UScalar.val_or, and_assoc]

variable {R : Rig Γ} {p : engine.Parts} (hw : Words64) {turns} (hp : IsParts p R.K turns) (hc : Counts Γ.places)
include hw hp hc
theorem power_start (pid : Digest) {lam v} (hl : Is lam v) (x) {ζ} (hx : Holds x.val.val ζ) (hn : ζ.length < 2 ^ 16) : powers.Powers.start p pid lam x ⦃ e out =>
    At e (startPowers R (bytes pid.val) v ζ).1 ∧ bytes out.val = (startPowers R (bytes pid.val) v ζ).2 ∧ out.length < 2 ^ 32 ⦄ := by
  obtain ⟨Z, z, c⟩ := rigged_of hw hp hc
  have := hw.max; have lx := hx.length
  unfold powers.Powers.start powers.Powers.start_loop
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step with top31 as ⟨i, e0⟩
  subst e0
  step as ⟨i1, e1⟩
  have e1 : i1.val = 31 * ζ.length := by scalar_tac
  step with alloc.vec.from_elem_spec field.Fe.Insts.CoreCloneClone field.Fe.ZERO i1 rfl as ⟨v1, h1, _⟩
  step as ⟨mu, hmu⟩
  have key (n : ℕ) : (ζ.flatMap fun _ => v :: List.replicate 30 0) = (range (31 * ζ.length)).map fun i => if i % 31 = 0 then v else 0 := by
    clear hx hn lx e1
    induction ζ using List.reverseRecOn with
    | nil => rfl
    | append_singleton l a ih =>
      rw [List.flatMap_append, ih, List.length_append, List.length_singleton, Nat.mul_succ, List.range_add, List.map_append, List.map_map]
      congr 1
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      refine List.ext_getElem (by simp) fun j j1 j2 => ?_
      have : j < 31 := by simpa using j1
      rcases j with _ | j
      · simp
      · simp only [List.getElem_cons_succ, List.getElem_replicate, List.getElem_map, List.getElem_range, Function.comp]
        rw [if_neg (by omega)]
  refine spec_bind (index_loop _ (fun s (u : Zv) => Holds u.val.val ((range (31 * ζ.length)).map fun i => if i % 31 = 0 ∧ i / 31 < s then v else 0))
    (fun u : Zv => Holds u.val.val (ζ.flatMap fun _ => v :: List.replicate 30 0)) _ _ _ (by simp)
    (holds_of (by rw [hmu, h1, e1]) (holds_zeros _) (List.ext_getElem (by simp) fun _ _ _ => by simp)) ?_ ?_) fun u hu => ?_
  · intro s it it' u hs e hu
    have hs : s.val < ζ.length := by simpa [lx] using hs
    have lu : u.val.val.length = 31 * ζ.length := by rw [hu.length]; simp
    simp only [powers.Powers.start_loop.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    step with top31 as ⟨i, e0⟩
    subst e0
    step as ⟨i2, e2⟩
    have e2 : i2.val = 31 * s.val := by scalar_tac
    step as ⟨_, back, _, hback⟩
    refine ⟨_, rfl, ?_⟩
    rw [hback]
    refine holds_of (by simp) (holds_set hu i2.val hl) (List.ext_getElem (by simp) fun j j1 j2 => ?_)
    rw [List.getElem_set]
    simp only [List.getElem_map, List.getElem_range]
    split
    · rw [if_pos (by omega)]
    · congr 1; apply propext; omega
  · intro it it' u e hu
    simp only [powers.Powers.start_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, holds_of rfl hu ?_⟩
    rw [key 0]
    refine List.map_congr_left fun j hj => ?_
    have : j < 31 * ζ.length := List.mem_range.1 hj
    have : x.val.len.val = ζ.length := by simp [lx]
    congr 1; apply propext; omega
  step as ⟨k, hk⟩
  have lu : (ζ.flatMap fun _ => v :: List.replicate 30 (0 : F)).length = 31 * ζ.length := by rw [key 0]; simp
  refine spec_bind (power_spec c _ ⟨bytes pid.val, 1, bytes pid.val, ζ, _, []⟩ rfl rfl rfl (by simp) (by simp [lx]) hn hx hu lu) ?_
  rintro ⟨out, _⟩ ⟨g1, g2, k', rfl, g3⟩
  refine (spec_ok _).2 ⟨⟨⟨rfl, rfl⟩, ⟨by simp [lx]; rfl, hn, rfl, le_rfl, (by decide : 1 ≤ 32)⟩, ⟨hx, hu, g3⟩, lu, ?_⟩, g1, by dsimp only at g2 ⊢; omega⟩
  rw [startPowers, sendPower, kept_length]; simp [sendForms]
theorem power_step {e y} (h : At e y) (x : Slice U8) : powers.Powers.step e p x ⦃ r => Res (fun
    | .Send e' out, .inl w => At e' w.1 ∧ bytes out.val = w.2 ∧ w.1.z = y.z ∧ out.length < 2 ^ 32
    | .Pass m, .inr w => Holds m.val.val w ∧ w.length = 31 * y.z.length
    | _, _ => False) r (stepPowers R y (bytes x.val)) ⦄ := by
  obtain ⟨Z, z, c⟩ := rigged_of hw hp hc
  obtain ⟨⟨n1, n2⟩, ⟨c1, c2, c3, c4, c5⟩, ⟨v1, v2, v3⟩, l1, l2⟩ := h
  have := hw.max; have := top30
  unfold powers.Powers.step stepPowers
  step with got_spec hw e.series e.round (by omega) as ⟨i, hi⟩
  step as ⟨i1, h1⟩
  rw [hi, c1, c3] at h1
  have g16 : got y.z.length y.round / 32 = if y.round ≤ 30 then y.z.length else 1 := by unfold got; split <;> omega
  refine spec_bind (read_spec hw x i1 (by rw [h1, g16]; split <;> omega)) fun r hr => ?_
  rw [h1] at hr
  have lx : ∀ v, getAll (got y.z.length y.round / 32) (bytes x.val) = .ok v → x.length = 32 * (got y.z.length y.round / 32) := fun v h => by
    unfold getAll at h; split at h
    · rename_i q; simpa using q
    · cases h
  rcases r with X | er <;> rcases ey : getAll (got y.z.length y.round / 32) (bytes x.val) with ez | v <;> rw [ey] at hr <;> try exact hr.elim
  swap
  · simp only [branch_err, bind_tc_ok, residual_err, spec_ok]; exact hr
  obtain ⟨hX, lv⟩ := hr
  have lx := lx v ey
  have lX := hX.length; have lk := v3.length
  rw [g16] at lv lx
  simp only [branch_ok, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
  step with rounds32 as ⟨i2, h2⟩
  show _ ⦃ r => Res _ r (if y.round = 32 then _ else _) ⦄
  split
  · have r32 : y.round = 32 := by scalar_tac
    rw [if_neg (by omega)] at lv l2
    rw [if_pos r32]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step with add_is (holds_at hX (by omega) ha) (holds_at v3 (by omega) hb) as ⟨d, hd⟩
    step as ⟨w, ew⟩
    subst ew
    obtain ⟨w0, w1, w2, w3, ed⟩ : ∃ a b d e, w.val = [a, b, d, e] := by
      have : w.val.length = 4 := w.property
      match w.val, this with | [a, b, d, e], _ => exact ⟨a, b, d, e, rfl⟩
    step as ⟨j0, q0⟩
    step as ⟨j1, q1⟩
    simp only [lift, bind_tc_ok]
    step as ⟨j2, q2⟩
    step as ⟨j3, q3⟩
    step as ⟨j4, q4⟩
    simp only [ed, List.getElem_cons_zero, List.getElem_cons_succ] at q0 q1 q2 q3
    subst q0 q1 q2 q3 q4
    have zi := zero_iff hd _ _ _ _ ed
    simp only [_root_.ct.open, bind_tc_ok]
    split
    · rw [if_neg fun k => by have := zi.2 k; scalar_tac]; exact (spec_ok _).2 rfl
    · rw [if_pos (zi.1 (by rename_i q; simp only [bne_iff_ne, not_not] at q; rw [q]; rfl))]
      simp only [core.mem.take, zeroize.Zeroizing.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨v2, l1⟩
  have r32 : y.round ≠ 32 := by scalar_tac
  rw [if_neg r32]
  step with chain_spec hw e.round e.g x (by split at lx <;> omega) as ⟨g, s, hg, hs⟩
  rw [c3, n2] at hg hs
  step as ⟨i3, h3⟩
  split
  · have r31 : y.round = 31 := by scalar_tac
    rw [if_neg (by omega)] at lv l2
    rw [if_pos r31]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step with add_is (holds_at hX (by omega) ha) (holds_at v3 (by omega) hb) as ⟨d, hd⟩
    refine spec_bind (verdict_spec c _ hd) ?_
    rintro ⟨out, _⟩ ⟨g1, g2, k, rfl, g3⟩
    dsimp only at g1 g2 g3
    rw [hg] at g1 g3
    exact (spec_ok _).2 ⟨⟨⟨n1, hg⟩, ⟨c1, c2, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩, ⟨v1, v2, g3⟩, l1,
      by dsimp only; rw [if_neg (by omega), padded_length]; rfl⟩, g1, rfl, by omega⟩
  have r30 : y.round ≤ 30 := by scalar_tac
  rw [if_pos r30] at lv l2
  rw [if_neg (by omega)]
  step with step_loop_spec hw e.series e.round (by omega) (by omega) e.mu e.kept X v2 v3 hX (by omega) (by omega) (by omega) as ⟨u, hu⟩
  rw [c3] at hu
  set y' : Powers := ⟨y.pid, y.round + 1, read (powerChain y.round y.g (bytes x.val)) 0 64, y.z,
    y.μ.mapIdx fun i a => if i % 31 = y.round then v[i / 31]! + y.kept[i / 31]! else a, y.kept⟩ with ey'
  have e3 : i3.val = y.round + 1 := by omega
  have lm : y'.μ.length = 31 * y.z.length := by simpa [ey'] using l1
  split
  · have r29 : y.round < 30 := by scalar_tac
    refine spec_bind (power_spec c { e with round := i3, g := g, mu := u } y' n1 hg e3 ⟨Nat.succ_pos _, r29⟩ c1 c2 v1 hu lm) ?_
    rintro ⟨out, _⟩ ⟨g1, g2, k, rfl, g3⟩
    rw [if_pos r29]
    exact (spec_ok _).2 ⟨⟨⟨n1, hg⟩, ⟨c1, c2, by show i3.val = y.round + 1; omega, by show 1 ≤ y.round + 1; omega, by show y.round + 1 ≤ 32; omega⟩, ⟨v1, hu, g3⟩, lm,
      (kept_length ..).trans (List.length_mapIdx.trans (if_pos r29).symm)⟩, g1, rfl, by have : out.length = 32 * y.z.length := g2; omega⟩
  · have r29 : ¬ y.round < 30 := by scalar_tac
    unfold powers.Powers.sum
    simp only [lift, bind_tc_ok, bind_assoc_eq]
    step as ⟨fm, hf⟩
    refine spec_bind (power_sum hw u hu e.series (by rw [c1]; exact lm) (by omega) hs fm (holds_of (by rw [hf]) (one_vec zero_is) rfl)) ?_
    rintro ⟨s', fm'⟩ hf'
    simp only [uncurry_apply_pair, bind_assoc_eq]
    rw [c1] at hf'
    refine spec_bind (send_spec c { e with round := i3, g := g, mu := u } y' n1 hg e3 fm' hf' (by simp)) ?_
    rintro ⟨out, _⟩ ⟨g1, g2, k, rfl, g3⟩
    rw [if_neg r29]
    simp only [uncurry_apply_pair, bind_tc_ok]
    exact (spec_ok _).2 ⟨⟨⟨n1, hg⟩, ⟨c1, c2, by show i3.val = y.round + 1; omega, by show 1 ≤ y.round + 1; omega, by show y.round + 1 ≤ 32; omega⟩, ⟨v1, hu, g3⟩, lm,
      (kept_length ..).trans (if_neg r29).symm⟩, g1, rfl, by simp at g2 ⊢; omega⟩
omit hw hp hc in
theorem powered : Powered := fun hw Γ R p _ hp hc => ⟨⟨At, fun pid _ _ z _ hl hz hn => spec_mono (power_start hw hp hc pid hl z hz hn) fun _ h => ⟨h.1, h.2.1⟩,
    fun _ _ x h => spec_mono (power_step hw hp hc h x) fun r h => by
      generalize stepPowers R _ _ = w at h ⊢
      rcases r with (_ | _) | _ <;> rcases w with _ | (_ | _) <;> first | exact h | exact ⟨h.1, h.2.1⟩⟩,
  fun t n r k x ht hn hr hx hk => by
    obtain ⟨d, hd, -⟩ := hp.row
    have := row_facts hd
    refine spec_mono (power_relay hw t n r k (by omega) hn hr x hx hk) fun y h => ?_
    generalize relayPowers _ _ _ _ = w at h ⊢
    rcases y with _ | _ <;> rcases w with _ | _ <;> first | exact h | exact h.1⟩

end Refine.PingoHelped.Ahead
