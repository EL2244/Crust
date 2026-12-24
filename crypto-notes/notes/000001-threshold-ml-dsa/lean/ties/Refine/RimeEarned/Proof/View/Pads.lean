import Refine.RimeEarned.Proof.View.Sums
import Refine.RimeEarned.Proof.Spectrum.Words
/-! # The sums of pads over a signer set -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {gx : group.Group} {g : Group}
namespace Seeds
open Basics ControlFlow
theorem add_low_spec (C : Laws φ) (h : IsGroup gx g) (l : U16) (cm sd : Slice U8) (sum : Slice U16) (hs : sd.length = 48)
    (hS : sum.val.length = g.ρ.nP * g.ρ.K) (hb : ∀ p < sum.val.length, (sum.val[p]!).val < 2 ^ 15) :
    view.add_low gx l cm sd sum ⦃ r s => Gives (fun _ a =>
      s.val.length = sum.val.length ∧ ∀ p < sum.val.length, (s.val[p]!).val = (sum.val[p]!).val + a[p]! ∧ a[p]! < g.ρ.steps (p % g.ρ.nP)) r (do
      let x ← must .nobody (g.low φ l.val (bytes sd.val))
      need (x.1 = bytes cm.val) (.party l.val); pure x.2) ⦄ := by
  unfold view.add_low
  simp only [lift, bind_tc_ok]
  refine spec_bind (low_spec C h l sd hs) fun r hr => ?_
  cases e : g.low φ l.val (bytes sd.val) <;> rw [e] at hr <;> cases r
  · exact hr.elim
  · rw [try_err, bind_tc_ok]; dsimp only; rw [passed_on, bind_tc_ok]; exact (spec_ok _).2 hr
  · next z u =>
    obtain ⟨-, z2, z3⟩ := low_range h.row.1 e
    rw [try_ok, bind_tc_ok]; dsimp only
    step as ⟨b, hb'⟩
    have c : b = true ↔ z.1 = bytes cm.val := by rw [hb', ← hr.1, bytes_inj]; simp
    split_ifs with hc
    · have lp : u.pads.val.length = g.ρ.nP * g.ρ.K := by rw [← z2, ← hr.2, nats_length]
      refine spec_bind (add_pads_spec _ sum (by simp; omega) hb) fun s' ⟨a1, a2⟩ => (spec_ok _).2 ?_
      rw [must_some]
      show Gives _ _ (need _ _ >>= _)
      rw [need_pos (c.1 hc)]
      refine ⟨a1, fun p hp => ⟨by rw [a2 p hp, ← hr.2, nats_at, deref_val], z3 _ (by omega)⟩⟩
    · refine (spec_ok _).2 ?_
      rw [must_some]
      show Gives _ _ (need _ _ >>= _)
      rw [need_neg (mt c.2 hc)]; rfl
  · exact hr.elim
theorem add_high_spec (C : Laws φ) (h : IsGroup gx g) (l : U16) (cm sd : Slice U8) (sum : view.Highs) (hs : sd.length = 48)
    (hS : sum.top.val.length = g.ρ.nP * g.ρ.K) (hF : sum.fine.val.length = g.ρ.nR * g.ρ.K)
    (hb : ∀ p < sum.fine.val.length, (sum.fine.val[p]!).val < 2 ^ 15) :
    view.add_high gx l cm sd sum ⦃ r s => Gives (fun _ (a : (ℕ → ℤ) × List ℕ) =>
      (s.top.val.length = sum.top.val.length ∧
        ∀ p < sum.top.val.length, ((s.top.val[p]!).val : ℤ) = ((sum.top.val[p]!).val + a.1 p) % 16) ∧
      s.fine.val.length = sum.fine.val.length ∧
        ∀ p < sum.fine.val.length, (s.fine.val[p]!).val = (sum.fine.val[p]!).val + a.2[p]! ∧ a.2[p]! < g.ρ.L'') r (do
      let x ← must .nobody (g.high φ l.val (bytes sd.val))
      need (x.1 = bytes cm.val) (.party l.val); pure x.2) ⦄ := by
  unfold view.add_high
  simp only [lift, bind_tc_ok]
  refine spec_bind (high_spec C h l sd hs) fun r hr => ?_
  cases e : g.high φ l.val (bytes sd.val) <;> rw [e] at hr <;> cases r
  · exact hr.elim
  · rw [try_err, bind_tc_ok]; dsimp only; rw [passed_on, bind_tc_ok]; exact (spec_ok _).2 hr
  · next z u =>
    obtain ⟨-, z2, z3⟩ := high_range h.row.1 e
    obtain ⟨r1, r2, r3, r4⟩ := hr
    have r2 : 2 * u.top.val.length = g.ρ.nP * g.ρ.K := by
      have r2 : u.top.val.length = g.ρ.nP / 2 * g.ρ.K := r2
      have := h.row.sizes.nP
      rw [r2, ← Nat.mul_assoc]; congr 1; omega
    rw [try_ok, bind_tc_ok]; dsimp only
    step as ⟨b, hb'⟩
    have c : b = true ↔ z.1 = bytes cm.val := by rw [hb', ← r1, bytes_inj]; simp
    split_ifs with hc
    · have lp : u.fine.val.length = g.ρ.nR * g.ρ.K := by rw [← z2, ← r4, nats_length]
      simp only [alloc.vec.Vec.deref_mut]
      refine spec_bind (add_nibbles_spec _ sum.top.slice (by show sum.top.val.length = _; simp; omega)) fun t ⟨b1, b2⟩ => ?_
      refine spec_bind (add_pads_spec _ sum.fine.slice (by show sum.fine.val.length ≤ _; simp; omega) hb) fun s' ⟨a1, a2⟩ =>
        (spec_ok _).2 ?_
      rw [must_some]
      show Gives _ _ (need _ _ >>= _)
      rw [need_pos (c.1 hc)]
      refine ⟨b1, fun p hp => by rw [← r3, ← deref_val u.top]; exact b2 p hp, a1, fun p hp => ⟨?_, z3 _ (get_mem (by omega))⟩⟩
      rw [← r4, nats_at, ← deref_val u.fine]; exact a2 p hp
    · refine (spec_ok _).2 ?_
      rw [must_some]
      show Gives _ _ (need _ _ >>= _)
      rw [need_neg (mt c.2 hc)]; rfl
  · exact hr.elim
theorem unpadded_first (C : Laws φ) (h : IsGroup gx g) (signers : Slice U16) (list seeds : Slice U8) (sums : Slice U16)
    (hn : signers.length = g.ρ.T) (hl : list.length = 128 * g.ρ.T)
    (hs : seeds.length = 48 * g.ρ.T) (hS : Coarse g.ρ (g.ρ.nP * g.ρ.K) (nats sums.val)) :
    view.unpadded gx signers list seeds sums ⦃ r => Gives (fun v z => nats v.val = z ∧ Coarse g.ρ (g.ρ.nP * g.ρ.K) z) r
      (do
        let pads ← (List.range g.ρ.T).mapM fun l => do
          let x ← must .nobody (g.low φ (nats signers.val)[l]! (part (bytes seeds.val) (48 * l) 48))
          need (x.1 = part (bytes list.val) (128 * l) 64) (.party (nats signers.val)[l]!); pure x.2
        pure ((List.range (nats sums.val).length).map fun p =>
          ((nth (nats sums.val) p - (pads.map (nth · p)).sum) % (16 * g.ρ.steps (p % g.ρ.nP))).toNat)) ⦄ := by
  have hn : signers.val.length = g.ρ.T := hn
  have hl : list.val.length = 128 * g.ρ.T := hl
  have hs : seeds.val.length = 48 * g.ρ.T := hs
  have big := @usize_big
  have e48 : view.SEED.val = 48 := by simp [view.SEED]
  have e128 : view.PAIR.val = 128 := by simp [view.PAIR]
  have z := h.row.sizes
  have zT := z.T; have eT := h.row.t
  have lS : sums.val.length = g.ρ.nP * g.ρ.K := by rw [← nats_length]; exact hS.1
  unfold view.unpadded
  step as ⟨v, ev, lv⟩
  unfold view.unpadded_loop0
  refine spec_bind (try_loop _ (fun l => do
      let x ← must .nobody (g.low φ (nats signers.val)[l]! (part (bytes seeds.val) (48 * l) 48))
      need (x.1 = part (bytes list.val) (128 * l) 64) (.party (nats signers.val)[l]!); pure x.2)
    (fun k (s : alloc.vec.Vec U16) l => s.val.length = sums.val.length ∧ ∀ p < sums.val.length,
      ((s.val[p]!).val : ℤ) = (l.map (nth · p)).sum ∧ (s.val[p]!).val ≤ k * g.ρ.steps (p % g.ρ.nP)) _ v ?_ ?_ ?_ ?_) ?_
  · refine ⟨by simpa using lv, fun p _ => ?_⟩
    rw [ev, zeros_at _ _ _ rfl]; simp
  · rintro i it it' s l hi e ⟨a1, a2⟩
    unfold view.unpadded_loop0.body
    simp only [e, bind_tc_ok, lift, core.result.Result.is_ok, alloc.vec.Vec.deref_mut, if_true]
    have hi : i.val < g.ρ.T := by simpa [hn] using hi
    step as ⟨i0, h0⟩
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    rw [e128] at h0 h1
    refine spec_bind (slice_part list i0 i2 64 (by omega) (by omega)) fun cm ecm => ?_
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    step as ⟨i5, h5⟩
    rw [e48] at h3 h5
    refine spec_bind (slice_part seeds i3 i5 48 (by omega) (by omega)) fun sd esd => ?_
    refine spec_bind (slice_index signers i (by omega)) fun j ej => ?_
    refine spec_bind (add_low_spec C h j cm sd s.slice (by rw [Slice.length, esd]; exact part_length _ _ _ (by omega)) (a1.trans lS)
      fun p hp => ?_) fun y hy => ?_
    · have := (a2 p (a1 ▸ hp)).2
      have : i.val * g.ρ.steps (p % g.ρ.nP) ≤ 17 * 32 := Nat.mul_le_mul (by omega) (z.grid _).2.1
      show (s.val[p]!).val < _
      omega
    obtain ⟨r, s'⟩ := y
    refine (spec_ok _).2 ⟨_, _, rfl, ?_⟩
    rw [ecm, esd, bytes_part, bytes_part, h0, h3, ej, ← nats_at] at hy
    revert hy
    generalize (must _ _ >>= _ : Except Why (List ℕ)) = o
    intro hy
    cases r <;> cases o <;> try exact hy
    refine ⟨hy.1.trans a1, fun p hp => ?_⟩
    obtain ⟨b1, b2⟩ := hy.2 p (a1 ▸ hp)
    have b1 : (s'.val[p]!).val = (s.val[p]!).val + _ := b1
    show ((s'.val[p]!).val : ℤ) = _ ∧ (s'.val[p]!).val ≤ _
    have := a2 p hp
    refine ⟨by rw [b1, List.map_append, List.sum_append, ← this.1]; simp [nth], by rw [b1, Nat.add_mul]; omega⟩
  · intro i it it' s e' e
    unfold view.unpadded_loop0.body
    simp [e, core.result.Result.is_ok]
  · intro it it' s r e
    unfold view.unpadded_loop0.body
    simp [e]
  rintro ⟨s, r⟩ hy
  rw [show (Slice.len signers).val = g.ρ.T by simp [hn]] at hy
  dsimp only at hy ⊢
  show (core.result.Result.Insts.CoreOpsTry.branch r >>= _) ⦃ _ ⦄
  revert hy
  generalize (List.mapM _ _ : Except Why (List (List ℕ))) = o
  intro hy
  cases r <;> cases o
  · exact hy.elim
  · next l =>
    obtain ⟨a1, a2⟩ := hy
    rw [try_ok, bind_tc_ok]; dsimp only
    refine spec_bind (row_places_spec h.row) fun np enp => ?_
    have zP := z.nP
    unfold view.unpadded_loop1
    refine spec_bind (fill_list (·.val) _ (fun p (u : U16) => u.val = ((nth (nats sums.val) p - (l.map (nth · p)).sum) %
      (16 * g.ρ.steps (p % g.ρ.nP))).toNat ∧ u.val < 16 * g.ρ.steps (p % g.ρ.nP)) _ _ s (by simp) (by simp [a1]) ?_ ?_) ?_
    · intro i it it' w _ hi e hw _ h2
      have hi : i.val < sums.val.length := by simpa using hi
      unfold view.unpadded_loop1.body
      simp only [e, bind_tc_ok, lift]
      step as ⟨i1, e1⟩
      rw [enp] at e1
      refine spec_bind (steps_spec h.row i1) fun st est => ?_
      rw [e1] at est
      obtain ⟨g1, g2, -⟩ := z.grid (i.val % g.ρ.nP)
      have bk : g.ρ.T * g.ρ.steps (i.val % g.ρ.nP) ≤ 17 * g.ρ.steps (i.val % g.ρ.nP) := Nat.mul_le_mul_right _ (by omega)
      step as ⟨turn, et⟩
      refine spec_bind (slice_index sums i hi) fun a ha => ?_
      have ba := hS.2 i.val (by omega)
      rw [nats_at, ← ha] at ba
      step as ⟨i2, e2⟩
      step as ⟨i3, e3⟩
      refine spec_bind (vec_index w i (by omega)) fun b hb => ?_
      rw [h2 _ (.inr le_rfl)] at hb
      obtain ⟨c1, c2⟩ := a2 _ hi
      rw [← hb] at c1 c2
      simp only [core.convert.num.FromU32U16.from_val_eq] at e3
      step as ⟨i6, e6⟩
      step as ⟨i7, e7⟩
      simp only [core.convert.num.FromU32U16.from_val_eq] at e6
      have b7 : i7.val < 16 * g.ρ.steps (i.val % g.ρ.nP) := by rw [e7, et, est]; exact Nat.mod_lt _ (by omega)
      have c7 : (UScalar.cast .U16 i7).val = i7.val := by simp; omega
      step as ⟨_, back, _, fb⟩
      refine ⟨_, UScalar.cast .U16 i7, ?_, by omega, by rw [fb]; simp, rfl⟩
      have : ((i7.val : ℕ) : ℤ) = (nth (nats sums.val) i.val - (l.map (nth · i.val)).sum) % (16 * g.ρ.steps (i.val % g.ρ.nP)) := by
        rw [← c1, nth, nats_at, ← ha, e7, et, est]; push_cast
        rw [show (i6.val : ℤ) = a.val - b.val + 16 * g.ρ.steps (i.val % g.ρ.nP) * 2 by omega, Int.add_mul_emod_self_left]
      rw [c7, ← this, Int.toNat_natCast]
    · intro it it' w e
      unfold view.unpadded_loop1.body
      simp [e]
    rintro w ⟨b1, b2, -⟩
    have ew : NatsAre (nats sums.val).length w.val fun p =>
        ((nth (nats sums.val) p - (l.map (nth · p)).sum) % (16 * g.ρ.steps (p % g.ρ.nP))).toNat :=
      natsAre_iff.2 ⟨by rw [b1, a1, nats_length], fun p hp => (b2 p (by simp) (by simpa using hp)).1⟩
    refine (spec_ok _).2 ⟨ew, ?_⟩
    rw [← ew]
    refine ⟨by rw [nats_length]; omega, fun p hp => ?_⟩
    rw [nats_at]
    exact (b2 p (by simp) (by simp; omega)).2
  · rw [try_err, bind_tc_ok]; dsimp only; rw [passed_on]; exact (spec_ok _).2 hy
  · exact hy.elim
theorem highs_first (C : Laws φ) (h : IsGroup gx g) (signers : Slice U16) (list seeds : Slice U8) (hn : signers.length = g.ρ.T)
    (hl : list.length = 128 * g.ρ.T) (hs : seeds.length = 48 * g.ρ.T) : view.highs gx signers list seeds ⦃ (Gives (IsHighs g.ρ) · (do
      let pads ← (List.range g.ρ.T).mapM fun l => do
        let x ← must .nobody (g.high φ (nats signers.val)[l]! (part (bytes seeds.val) (48 * l) 48))
        need (x.1 = part (bytes list.val) (128 * l + 64) 64) (.party (nats signers.val)[l]!); pure x.2
      pure (fun p => (pads.map (·.1 p)).sum, fun i => (pads.map (nth ·.2 i)).sum))) ⦄ := by
  have hn : signers.val.length = g.ρ.T := hn
  have hl : list.val.length = 128 * g.ρ.T := hl
  have hs : seeds.val.length = 48 * g.ρ.T := hs
  have e48 : view.SEED.val = 48 := by simp [view.SEED]
  have e128 : view.PAIR.val = 128 := by simp [view.PAIR]
  have z := h.row.sizes
  have zT := z.T; have zL := z.L''; have zK := z.K; have zP := z.nP; have zR := z.nR
  have eT := h.row.t; have eK := h.row.k
  have := @usize_big
  unfold view.highs
  refine spec_bind (row_places_spec h.row) fun i0 e0 => ?_
  have bp : i0.val * gx.row.k.val ≤ 2048 * 129 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨i1, e1⟩
  step as ⟨v, ev, lv⟩
  refine spec_bind (row_refined_spec h.row) fun i2 e2 => ?_
  have bn : i2.val * gx.row.k.val ≤ 287 * 129 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨i3, e3⟩
  step as ⟨v1, ev1, lv1⟩
  have e1 : i1.val = g.ρ.nP * g.ρ.K := by rw [e1, e0, eK]
  have e3 : i3.val = g.ρ.nR * g.ρ.K := by rw [e3, e2, eK]
  unfold view.highs_loop
  refine spec_bind (try_loop _ (fun l => do
      let x ← must .nobody (g.high φ (nats signers.val)[l]! (part (bytes seeds.val) (48 * l) 48))
      need (x.1 = part (bytes list.val) (128 * l + 64) 64) (.party (nats signers.val)[l]!); pure x.2)
    (fun k (s : view.Highs) l => (s.top.val.length = g.ρ.nP * g.ρ.K ∧ ∀ p < g.ρ.nP * g.ρ.K,
      ((s.top.val[p]!).val : ℤ) = (l.map (·.1 p)).sum % 16) ∧ s.fine.val.length = g.ρ.nR * g.ρ.K ∧ ∀ p < g.ρ.nR * g.ρ.K,
      ((s.fine.val[p]!).val : ℤ) = (l.map (nth ·.2 p)).sum ∧ (s.fine.val[p]!).val ≤ k * g.ρ.L'') _ _ ?_ ?_ ?_ ?_) ?_
  · refine ⟨⟨by rw [← e1]; simpa using lv, fun p _ => ?_⟩, by rw [← e3]; simpa using lv1, fun p _ => ?_⟩
    · show ((v.val[p]!).val : ℤ) = _
      rw [ev, zeros_at _ _ _ rfl]; simp
    · show ((v1.val[p]!).val : ℤ) = _ ∧ (v1.val[p]!).val ≤ _
      rw [ev1, zeros_at _ _ _ rfl]; simp
  · rintro i it it' s l hi e ⟨⟨a1, a2⟩, a3, a4⟩
    unfold view.highs_loop.body
    simp only [e, bind_tc_ok, core.result.Result.is_ok, if_true]
    have hi : i.val < g.ρ.T := by simpa [hn] using hi
    have bk : i.val * g.ρ.L'' ≤ 17 * 85 := Nat.mul_le_mul (by omega) (by omega)
    step as ⟨j0, h0⟩
    step as ⟨j1, h1⟩
    step as ⟨j2, h2⟩
    step as ⟨j3, h3⟩
    rw [e128] at h0 h3
    refine spec_bind (slice_part list j1 j3 64 (by omega) (by omega)) fun cm ecm => ?_
    step as ⟨j4, h4⟩
    step as ⟨j5, h5⟩
    step as ⟨j6, h6⟩
    rw [e48] at h4 h6
    refine spec_bind (slice_part seeds j4 j6 48 (by omega) (by omega)) fun sd esd => ?_
    refine spec_bind (slice_index signers i (by omega)) fun j ej => ?_
    refine spec_bind (add_high_spec C h j cm sd s (by rw [Slice.length, esd]; exact part_length _ _ _ (by omega)) a1 a3
      fun p hp => ?_) fun y hy => ?_
    · have := (a4 p (a3 ▸ hp)).2
      omega
    obtain ⟨r, s'⟩ := y
    refine (spec_ok _).2 ⟨_, _, rfl, ?_⟩
    rw [ecm, esd, bytes_part, bytes_part, h1, h0, h4, ej, ← nats_at] at hy
    revert hy
    generalize (must _ _ >>= _ : Except Why ((ℕ → ℤ) × List ℕ)) = o
    intro hy
    cases r <;> cases o <;> try exact hy
    obtain ⟨⟨b1, b2⟩, b3, b4⟩ := hy
    refine ⟨b1.trans a1, fun p hp => ?_, b3.trans a3, fun p hp => ?_⟩
    · rw [b2 p (a1 ▸ hp), a2 p hp, List.map_append, List.sum_append, Int.emod_add_emod]; simp
    · obtain ⟨c1, c2⟩ := b4 p (a3 ▸ hp)
      have := a4 p hp
      exact ⟨by rw [c1, List.map_append, List.sum_append, ← this.1]; simp [nth], by rw [c1, Nat.add_mul]; omega⟩
  · intro i it it' s e' e
    unfold view.highs_loop.body
    simp [e, core.result.Result.is_ok]
  · intro it it' s r e
    unfold view.highs_loop.body
    simp [e]
  rintro ⟨s, r⟩ hy
  rw [show (Slice.len signers).val = g.ρ.T by simp [hn]] at hy
  dsimp only at hy ⊢
  show (core.result.Result.Insts.CoreOpsTry.branch r >>= _) ⦃ _ ⦄
  revert hy
  generalize (List.mapM _ _ : Except Why (List ((ℕ → ℤ) × List ℕ))) = o
  intro hy
  cases r <;> cases o
  · exact hy.elim
  · rw [try_ok, bind_tc_ok]
    have bk : g.ρ.T * g.ρ.L'' ≤ 17 * g.ρ.L'' := Nat.mul_le_mul_right _ (by omega)
    refine (spec_ok _).2 ⟨hy.1, hy.2.1, fun p hp => ⟨(hy.2.2 p hp).1, ?_⟩⟩
    have := hy.2.2 p hp
    show (List.sum _ : ℤ) ≤ _
    omega
  · rw [try_err, bind_tc_ok]; dsimp only; rw [passed_on]; exact (spec_ok _).2 hy
  · exact hy.elim
end Seeds
end Refine.RimeEarned
