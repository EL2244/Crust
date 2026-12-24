import Refine.GyreHelpedBatch.Proof.Circuit.LinBase
/-! # Bits, trits and picked bits as pairs -/
noncomputable section
namespace Refine.GyreHelpedBatch.Attempt
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open _root_.GyreHelped.Engine.Circuit hiding Natural Tables Prepares Counts Reads Degrees Live Draws
open _root_.GyreHelped.Ahead (BitPlace TritPlace)
open List (ofFn)

open Aeneas.Std.WP
attribute [-simp] Aeneas.ReduceZMod.reduceZModInv
variable [Wide] {κ : ℕ} {t : Fq} {A : Mat} {kid : Bytes} {τ : ℕ → Fq} {an : Ans κ} {r ph : ℕ} {x : circuit.Attempts}
  {s : shows.Show} {L : Lin κ Fq} {n : ℕ}
theorem add_bit_spec (h : Inv t A kid τ an r ph x) (hr : 0 < r) (hs : IsLin t s L n) (hn : n < 2 ^ 30) (p : BitPlace) (b : Usize)
    (hb : b.val = bi p) {w : U32} {ω : Fq} (hw : Is w ω) : x.add_bit s b w ⦃ s' =>
      IsLin t s' (L + bitLin (fresh τ (.bit p)) (weightAt an r p) fun _ => ω) (n + 1) ∧ s'.kind = s.kind ⦄ := by
  have hl := h.fix.len
  have hp := bi_lt p
  have e : ((fun _ => ω) * 2⁻¹ : Fin κ → Fq) = fun _ => ω * 2⁻¹ := funext fun _ => rfl
  unfold circuit.Attempts.add_bit
  refine spec_bind (mul_is hw half_is) fun half h1 => ?_
  refine spec_bind (at_spec _ _ (by omega)) fun a h2 => ?_
  refine spec_bind (at_spec _ _ (by omega)) fun d h3 => ?_
  rw [hb] at h2 h3
  refine spec_bind (mul_is h1 (h3 ▸ (h.rooted hr).point p)) fun m h4 => ?_
  rw [← at_scale, ← e] at h4
  refine spec_bind (lin_pair hs (by omega) (h2 ▸ (h.drawn (.inl hr)).bit p) h4) fun s1 h5 => ?_
  refine spec_mono (lin_plus h5.1 h1) fun s2 h6 => ⟨h6.1.to (by simp [bitLin]) ?_ le_rfl, h6.2.trans h5.2⟩
  simp only [low_add, low_held, bitLin, low_mk, map_zero, add_zero]
  rw [e, at_const h.fix.range.1 h.fix.range.2]
theorem add_trit_spec (h : Inv t A kid τ an r ph x) (hr : 1 < r) (hs : IsLin t s L n) (hn : n < 2 ^ 30) (p : TritPlace) (b : Usize)
    (hb : b.val = ti p) {w : U32} {ω : Fq} (hw : Is w ω) : x.add_trit s b w ⦃ s' =>
      IsLin t s' (L + tritL (At κ t) τ an p fun _ => ω) (n + 2) ∧ s'.kind = s.kind ⦄ := by
  have hl := h.fix.len
  have hq : x.trit_square.val.length = 5632 := h.fix.sizes .tritSq
  have hp := ti_lt p
  have hk : Is x.trit_square.val[ti p]! (a2 (At κ t) τ an p) := h.kept (.tritSq p) ⟨.inl (by simp [rndK]; omega), by simp [slot]⟩
  unfold circuit.Attempts.add_trit
  refine spec_bind (at_spec _ _ (by omega)) fun a h1 => ?_
  refine spec_bind (at_spec _ _ (by omega)) fun o h2 => ?_
  rw [hb] at h1 h2
  refine spec_bind (mul_is hw (h2 ▸ (h.cubed hr).one p)) fun m h3 => ?_
  rw [← at_scale] at h3
  refine spec_bind (lin_pair hs (by omega) (h1 ▸ (h.drawn (.inl (by omega))).trit p) h3) fun s1 h4 => ?_
  refine spec_bind (at_spec _ _ (by omega)) fun a' h5 => ?_
  refine spec_bind (neg_is hw) fun w' h6 => ?_
  refine spec_bind (at_spec _ _ (by omega)) fun o' h7 => ?_
  rw [hb] at h5 h7
  refine spec_bind (mul_is h6 (h7 ▸ (h.cubed hr).two p)) fun m' h8 => ?_
  rw [← at_scale, show ((fun _ => -ω) * (sqrtMinus3 • sroot an p ^ 2)⁻¹ : Fin κ → Fq) =
    -((fun _ => ω) * (sqrtMinus3 • sroot an p ^ 2)⁻¹) from funext fun _ => by simp] at h8
  refine spec_mono (lin_pair h4.1 (by omega) (h5 ▸ hk) h8) fun s2 h9 => ⟨h9.1.to ?_ ?_ le_rfl, h9.2.trans h4.2⟩
  · simp only [terms_add, List.append_assoc]; rfl
  · simp only [low_add, tritL, tritLin, low_mk, map_zero, add_zero]
/-- The picks of one coefficient, as a table of the crate holds them in its row `c`. -/
def Row' (picks : Slice Usize) (c : ℕ) (pick : Fin κ → Cand) : Prop :=
  (c + 1) * κ ≤ picks.val.length ∧ c < 1536 ∧ ∀ s : Fin κ, picks.val[c * κ + s]!.val = ci (pick s)
omit [Wide] in
theorem first_snoc {X : Type} [DecidableEq X] (l : List X) (a : X) :
    (l ++ [a]).reverse.dedup.reverse = if a ∈ l then l.reverse.dedup.reverse else l.reverse.dedup.reverse ++ [a] := by
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
  split_ifs with h
  · rw [List.dedup_cons_of_mem (by simpa using h)]
  · rw [List.dedup_cons_of_notMem (by simpa using h), List.reverse_cons]
omit [Wide] in
theorem pre_fin {pre : List (Fin κ)} {a : Fin κ} (h : pre ++ [a] <+: List.finRange κ) (y : Fin κ) : y ∈ pre ↔ y < a := by
  obtain ⟨q, e⟩ := h
  have p := e ▸ List.pairwise_lt_finRange κ
  have m : y ∈ pre ++ [a] ++ q := e ▸ List.mem_finRange y
  rw [List.append_assoc, List.pairwise_append] at p
  refine ⟨fun hy => p.2.2 y hy a (by simp), fun hy => ?_⟩
  simp only [List.mem_append, List.mem_singleton] at m
  rcases m with (m | m) | m
  · exact m
  · exact absurd hy (m ▸ lt_irrefl _)
  · exact absurd hy (not_lt.2 (List.rel_of_pairwise_cons p.2.1 m).le)
omit [Wide] in
theorem weight_cand (c : Cand) (b : Fin 23) : weightAt an r (c.bit b) = dlt an (c.bit b) := by cases c <;> rfl
omit [Wide] in
theorem holds_cells {v : List U32} {f : Fin κ → Fq} {k : ℕ} (hk : k = κ) (hl : v.length = k)
    (h : ∀ j < k, ∀ hj : j < κ, Is v[j]! (f ⟨j, hj⟩)) : Holds v (ofFn f) :=
  holds_ofFn (hl.trans hk) fun i => h i (hk ▸ i.2) i.2
theorem add_picked_lanes_spec (h : Inv t A kid τ an r ph x) (hr : 0 < r) (hs : IsLin t s L n) (hn : n < 2 ^ 30)
    (picks : Slice Usize) (c i : Usize) (pick : Fin κ → Cand) (hp : Row' picks c.val pick) (b : Fin 23) (hi : i.val = b)
    (w : Slice U32) (ω : Fin κ → Fq) (hw : Holds w.val (ofFn ω)) : x.add_picked_lanes s picks c i w ⦃ s' =>
      IsLin t s' (L + pickedLin (fun p => fresh τ (.bit p)) (dlt an) pick b ω) (n + 128) ∧ s'.kind = s.kind ⦄ := by
  have := Wide.max
  have hl := h.fix.len
  have hk := h.fix.lanes
  obtain ⟨k1, k2⟩ := h.fix.range
  obtain ⟨p1, p2, p3⟩ := hp
  have hck : c.val * κ ≤ 1536 * 128 := Nat.mul_le_mul (by omega) k2
  rw [Nat.add_mul, Nat.one_mul] at p1
  have hwl : w.val.length = κ := by simpa using hw.length
  unfold circuit.Attempts.add_picked_lanes circuit.Attempts.add_picked_lanes_loop0 circuit.Attempts.add_picked_lanes_loop1
  step as ⟨row, hrow⟩
  rw [hk] at hrow
  refine spec_bind (zeros_spec _) fun z hz => ?_
  refine spec_bind (fill_vec _ (fun j y => ∀ hj : j < κ, Is y ((ω * 2⁻¹) ⟨j, hj⟩)) _ z (by simp [hz]) ?_ ?_) fun half ⟨f1, f2⟩ => ?_
  · intro u it it' y hu e hy
    simp only [circuit.Attempts.add_picked_lanes_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (slice_get _ _ (by omega)) fun a ha => ?_
    refine spec_bind (mul_is (ha ▸ hw.ofFn_get ⟨u.val, by omega⟩) half_is) fun m hm => ?_
    refine spec_bind (put_spec _ _ (by omega)) fun ⟨_, back⟩ ⟨_, hb⟩ => ?_
    exact (spec_ok _).2 ⟨m, _, fun _ => hm, hb m, rfl⟩
  · intro it it' y e
    simp only [circuit.Attempts.add_picked_lanes_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
  have hh : Holds half.val (ofFn (ω * 2⁻¹)) := holds_cells hk f1 f2
  refine spec_bind (view_at h.fix.view _ _ (by rw [deref_val]; exact hh)) fun a ha => ?_
  refine spec_bind (lin_plus_pub hs ha) fun s1 ⟨g1, g2⟩ => ?_
  refine spec_bind (zeros_spec _) fun fz hfz => ?_
  let T : Cand → Fq × (Fin κ → Fq) := fun c' =>
    (fresh τ (.bit (c'.bit b)), fun u => if pick u = c' then ω u * 2⁻¹ * dlt an (c'.bit b) u else 0)
  refine list_loop _ (List.finRange κ) Fin.val _ _ (by simp) (fin_range κ hk)
    (fun pre (y : shows.Show × alloc.vec.Vec U32) => IsLin t y.1 (L + Lin.ofPub (ω * 2⁻¹) +
      ⟨(pre.map pick).reverse.dedup.reverse.map T, 0, 0⟩) (n + pre.length) ∧ y.1.kind = s.kind ∧ y.2.val.length = κ) _ _
    ⟨g1.to (by simp) (by simp [low_mk]) le_rfl, g2, by simp [hfz, hk]⟩ ?_ ?_
  · rintro u it it' ⟨sh, fac⟩ pre y hpre hu e ⟨j1, j2, j3⟩
    dsimp only at j1 j2 j3
    have hy := y.2
    have hlen : pre.length < κ := by have := hpre.length_le; simpa using this
    simp only [circuit.Attempts.add_picked_lanes_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨i1, hi1⟩
    refine spec_bind (slice_get _ _ (by omega)) fun j hj => ?_
    have hjv : j.val = ci (pick y) := by rw [hj, hi1, hrow, hu]; exact p3 y
    have eqv (v : Fin κ) (i2 : Usize) (e2 : i2.val = row.val + v.val) : picks.val[i2.val]! = j ↔ pick v = pick y := by
      rw [UScalar.eq_equiv, hjv, e2, hrow, p3 v]; exact ci_inj.eq_iff
    unfold circuit.Attempts.add_picked_lanes_loop1_loop0
    refine spec_bind (all_loop _ (fun v => ∀ hv : v < κ, pick ⟨v, hv⟩ ≠ pick y) _ u true (by simp) ?_ ?_) fun first hf => ?_
    · intro v it it' fl _ hv e
      simp only [circuit.Attempts.add_picked_lanes_loop1_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      step as ⟨i2, hi2⟩
      refine spec_bind (slice_get _ _ (by omega)) fun o ho => ?_
      have := eqv ⟨v.val, by omega⟩ i2 hi2
      split
      · exact (spec_ok _).2 ⟨_, rfl, by simp only [Bool.false_eq_true, false_iff, not_and, not_forall, not_not]; exact fun _ => ⟨by omega, this.1 (ho ▸ ‹_›)⟩⟩
      · exact (spec_ok _).2 ⟨_, rfl, by simp only [iff_self_and]; exact fun _ _ q => ‹¬ _› (ho ▸ this.2 q)⟩
    · intro it it' fl e
      simp only [circuit.Attempts.add_picked_lanes_loop1_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    have hmem : first = true ↔ pick y ∉ pre.map pick := by
      rw [hf, List.mem_map]
      refine ⟨fun ⟨_, q⟩ ⟨v, hv, ev⟩ => q v (by simp) (by rw [hu]; exact (pre_fin hpre v).1 hv) v.2 ev, fun q => ⟨rfl, fun v _ hv hv' ev => ?_⟩⟩
      exact q ⟨⟨v, hv'⟩, (pre_fin hpre _).2 (by rw [hu] at hv; exact hv), ev⟩
    split
    · have hci := ci_lt (pick y)
      have hb := b.2
      have := width_val
      step with width_mul j (by omega) as ⟨i2, hi2⟩
      rw [width_val] at hi2
      step as ⟨bb, hbb⟩
      have hbv : bb.val = bi ((pick y).bit b) := by rw [bi_cand, hbb, hi2, hjv, hi]
      have hbl := bi_lt ((pick y).bit b)
      have hbk : (bb.val + 1) * κ ≤ 85334 * κ := Nat.mul_le_mul_right _ (by omega)
      have hbk' : 85334 * κ ≤ 85334 * 128 := Nat.mul_le_mul_left _ k2
      rw [Nat.add_mul, Nat.one_mul] at hbk
      unfold circuit.Attempts.add_picked_lanes_loop1_loop1
      refine spec_bind (fill_vec _ (fun v o => ∀ hv : v < κ, Is o ((T (pick y)).2 ⟨v, hv⟩)) _ fac (j3.trans hk.symm) ?_ ?_)
        fun fac' ⟨q1, q2⟩ => ?_
      · intro v it it' fx hv e hx
        simp only [circuit.Attempts.add_picked_lanes_loop1_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
        step as ⟨i3, hi3⟩
        refine spec_bind (slice_get _ _ (by omega)) fun o ho => ?_
        have ev := eqv ⟨v.val, by omega⟩ i3 hi3
        refine spec_bind (Pₘ := fun m => Is m ((T (pick y)).2 ⟨v.val, by omega⟩)) ?_ fun m hm => ?_
        · split
          · refine spec_bind (at_spec _ _ (by omega)) fun a1 ha1 => ?_
            step as ⟨i4, hi4⟩
            step as ⟨i5, hi5⟩
            refine spec_bind (at_spec _ _ (by rw [hi5, hi4, hk]; omega)) fun a2 ha2 => ?_
            have d := (h.rooted hr).delta ((pick y).bit b) ⟨v.val, by omega⟩
            rw [weight_cand, ← hbv] at d
            rw [hi5, hi4, hk] at ha2
            refine spec_mono (mul_is (ha1 ▸ f2 v.val hv (by omega)) (ha2 ▸ d)) fun m hm => ?_
            simp only [T, if_pos (ev.1 (ho ▸ ‹_›))]; exact hm
          · refine (spec_ok _).2 ?_
            simp only [T, if_neg fun q => ‹¬ _› (ho ▸ ev.2 q)]; rfl
        refine spec_bind (put_u _ _ (by omega)) fun ⟨_, back⟩ ⟨_, hb⟩ => ?_
        exact (spec_ok _).2 ⟨m, _, fun _ => hm, hb m, rfl⟩
      · intro it it' y e
        simp only [circuit.Attempts.add_picked_lanes_loop1_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
      refine spec_bind (at_spec _ _ (by omega)) fun a1 ha1 => ?_
      rw [hbv] at ha1
      refine spec_bind (view_at h.fix.view _ _ (by rw [deref_val]; exact holds_cells hk q1 q2)) fun a2 ha2 => ?_
      refine spec_bind (lin_pair j1 (by omega) (ha1 ▸ (h.drawn (.inl hr)).bit _) ha2) fun s2 ⟨u1, u2⟩ => ?_
      refine (spec_ok _).2 ⟨_, rfl, u1.to ?_ (by simp [low_mk]) (by simp [Nat.add_assoc]), u2.trans j2, q1.trans hk⟩
      rw [List.map_append, List.map_singleton, first_snoc, if_neg (hmem.1 ‹_›)]; simp [T]
    · refine (spec_ok _).2 ⟨_, rfl, j1.to ?_ (by simp [low_mk]) (by simp), j2, j3⟩
      rw [List.map_append, List.map_singleton, first_snoc, if_pos (not_not.1 fun q => ‹¬ _› (hmem.2 q))]
  · rintro it it' ⟨sh, fac⟩ e ⟨j1, j2, -⟩
    simp only [circuit.Attempts.add_picked_lanes_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, j1.to (by simp [pickedLin, T]) (by simp [low_mk, pickedLin]) (by simp; omega), j2⟩
theorem add_picked_spec (h : Inv t A kid τ an r ph x) (hr : 0 < r) (hs : IsLin t s L n) (hn : n < 2 ^ 30)
    (picks : Slice Usize) (same : Bool) (c i : Usize) (pick : Fin κ → Cand) (hp : Row' picks c.val pick)
    (hsame : same = true → ∀ u u', pick u = pick u') (b : Fin 23) (hi : i.val = b) {w : U32} {ω : Fq} (hw : Is w ω) :
    x.add_picked s picks same c i w ⦃ s' =>
      IsLin t s' (L + pickedLin (fun p => fresh τ (.bit p)) (dlt an) pick b fun _ => ω) (n + 128) ∧ s'.kind = s.kind ⦄ := by
  have := Wide.max
  have hk := h.fix.lanes
  obtain ⟨k1, k2⟩ := h.fix.range
  unfold circuit.Attempts.add_picked
  split
  · obtain ⟨p1, p2, p3⟩ := hp
    have hck : c.val * κ ≤ 1536 * 128 := Nat.mul_le_mul (by omega) k2
    rw [Nat.add_mul, Nat.one_mul] at p1
    have hci := ci_lt (pick ⟨0, k1⟩)
    have hb := b.2
    step as ⟨i1, hi1⟩
    refine spec_bind (slice_get _ _ (by rw [hi1, hk]; omega)) fun j hj => ?_
    have hjv : j.val = ci (pick ⟨0, k1⟩) := by rw [hj, hi1, hk]; exact p3 ⟨0, k1⟩
    step with width_mul j (by omega) as ⟨i3, hi3⟩
    rw [width_val] at hi3
    step as ⟨i4, hi4⟩
    refine spec_mono (add_bit_spec h hr hs hn ((pick ⟨0, k1⟩).bit b) i4 (by rw [bi_cand, hi4, hi3, hjv, hi]) hw)
      fun s' ⟨u1, u2⟩ => ⟨u1.to ?_ (by simp [bitLin, pickedLin, low_mk]) (by omega), u2⟩
    have all (u) : pick u = pick ⟨0, k1⟩ := hsame ‹_› _ _
    have e : ((List.finRange κ).map pick).reverse.dedup.reverse = [pick ⟨0, k1⟩] := by
      rw [show (List.finRange κ).map pick = List.replicate κ (pick ⟨0, k1⟩) from
        List.eq_replicate_iff.2 ⟨by simp, fun y hy => by obtain ⟨u, -, rfl⟩ := List.mem_map.1 hy; exact all u⟩,
        List.reverse_replicate, List.replicate_dedup (by omega)]; rfl
    simp only [terms_add, bitLin, pickedLin, e, List.map_singleton, weight_cand, if_pos (all _)]; rfl
  · refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun v hv => ?_
    exact add_picked_lanes_spec h hr hs hn picks c i pick hp b hi _ _
      (by rw [deref_val, hv.1]; exact holds_ofFn (by simp [hk]) fun u => by simpa [hk] using hw)
end Refine.GyreHelpedBatch.Attempt
