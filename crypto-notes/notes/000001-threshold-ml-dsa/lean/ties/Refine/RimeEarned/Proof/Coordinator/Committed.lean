import Refine.RimeEarned.Proof.Coordinator.Waits
import Refine.RimeEarned.Proof.View
import Refine.RimeEarned.Proof.Session.Shared
/-! # Committed -/
noncomputable section
namespace Refine.RimeEarned.Co
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq vi IsMatrix)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group} {T : Type}
variable {y : coordinator.Coordinator} {s : Group} {F : File} {u : coordinator.Session} {t : Desk}

theorem add_coarse_spec (h : IsRow x ρ) (z w : Slice U16) (hz : w.val.length ≤ z.val.length) : coordinator.add_coarse x z w ⦃ r =>
    r.val.length = w.val.length ∧ ∀ p < w.val.length, (r.val[p]!).val = ((w.val[p]!).val + (z.val[p]!).val) % (16 * ρ.steps (p % ρ.nP)) ⦄ := by
  have := h.sizes.nP
  unfold coordinator.add_coarse coordinator.add_coarse_loop
  refine spec_bind (row_places_spec h) fun pl hpl => ?_
  refine spec_mono (fill_list (·.val) _ (fun p (e : U16) => e.val = ((w.val[p]!).val + (z.val[p]!).val) % (16 * ρ.steps (p % ρ.nP))) _ w
    (by simp) ?_ ?_) fun r h => ⟨h.1, fun p hp => h.2 p (by simpa using hp)⟩
  · intro p it it' v hp e hl hw
    have hp : p.val < w.val.length := by simpa using hp
    have gr := h.sizes.grid (p.val % ρ.nP)
    unfold coordinator.add_coarse_loop.body
    simp only [e, bind_tc_ok, lift]
    refine spec_bind (slice_index v p (by omega)) fun a ha => spec_bind (slice_index z p (by omega)) fun b hb => ?_
    step as ⟨c, hc⟩
    step as ⟨i, hi⟩
    refine spec_bind (steps_spec h i) fun n hn => ?_
    rw [hi, hpl] at hn
    step as ⟨M, hM⟩
    step as ⟨d, hd⟩
    step as ⟨r, hr⟩
    have : d.val < M.val := by rw [hd]; exact Nat.mod_lt _ (by omega)
    refine ⟨_, _, ?_, by rw [hr]; simp; rfl, rfl⟩
    have : (UScalar.cast .U16 d).val = d.val := by scalar_tac
    rw [this, hd, hc, hM, hn, ← hw, ← ha, ← hb]; simp
  · intro it it' w e
    simp [coordinator.add_coarse_loop.body, e]
theorem add_commit_spec (h : IsGroup gx g) (b : Slice U8) (hb : b.val.length = 128 + g.ρ.K * g.ρ.lenA) (w : Slice U16)
    (hs : w.val.length = g.ρ.nP * g.ρ.K) : coordinator.add_commit gx b w ⦃ fine w' =>
      (fine = true ↔ (g.sums ((bytes b.val).drop 128)).isSome) ∧ w'.val.length = w.val.length ∧ (fine = true → ∀ p < g.ρ.nP * g.ρ.K,
        (w'.val[p]!).val = ((w.val[p]!).val + ((g.sums ((bytes b.val).drop 128)).getD [])[p]!) % (16 * g.ρ.steps (p % g.ρ.nP))) ⦄ := by
  have pv := pair_val
  unfold coordinator.add_commit
  refine spec_bind (slice_from b _ (by omega)) fun y hy => ?_
  refine spec_bind (take_sums_spec h.row y (by simp [hy, hb, pv])) fun r hr => ?_
  rw [hy, bytes_drop, pv] at hr
  rcases gives_must hr with ⟨v, S, rfl, e, hv⟩ | ⟨_, rfl, e⟩ <;> rw [e]
  · have lv : v.val.length = g.ρ.nP * g.ρ.K := by rw [← nats_length, hv, (sums_range h.row.1 e).1]
    refine spec_bind (add_coarse_spec h.row v.deref w (by simp [lv, hs])) fun z ⟨z1, z2⟩ => (spec_ok _).2 ⟨by simp, z1, fun _ p hp => ?_⟩
    rw [z2 p (by omega), Option.getD_some, ← hv, nats_get _ (by omega), deref_val]
  · simp
/-- The loop that adds the vectors of all commitments. -/
theorem sum_loop (h : IsGroup gx g) (v : alloc.vec.Vec (alloc.vec.Vec U8)) (lv : v.val.length = g.ρ.T)
    (fits : ∀ b ∈ owned v.val, b.length = 128 + g.ρ.K * g.ρ.lenA) (zero : alloc.vec.Vec U16) (hz : zero.val = List.replicate (g.ρ.nP * g.ρ.K) 0#u16) :
    coordinator.Session.committed_loop0 ⟨0#usize, gx.row.t⟩ v gx zero 0#usize ⦃ r => r.1.val.length = g.ρ.nP * g.ρ.K ∧
      r.2.val = least (fun l => (g.sums ((owned v.val)[l - 1]!.drop 128)).isSome) g.ρ.T ∧ (r.2.val = 0 → ∀ p < g.ρ.nP * g.ρ.K, (r.1.val[p]!).val =
        ((owned v.val).map fun b => ((g.sums (b.drop 128)).getD [])[p]!).sum % (16 * g.ρ.steps (p % g.ρ.nP))) ⦄ := by
  have ⟨_, _⟩ := h.row.sizes.T; have ht := h.row.t
  let F (p : ℕ) (c : Bytes) : ℕ := ((g.sums (c.drop 128)).getD [])[p]!
  let P (l : ℕ) : Prop := (g.sums ((owned v.val)[l - 1]!.drop 128)).isSome
  unfold coordinator.Session.committed_loop0
  refine index_loop _ (fun k (r : alloc.vec.Vec U16 × Usize) => r.1.val.length = g.ρ.nP * g.ρ.K ∧ r.2.val = least P k ∧
    (r.2.val = 0 → ∀ p < g.ρ.nP * g.ρ.K, (r.1.val[p]!).val = (((owned v.val).take k).map (F p)).sum % (16 * g.ρ.steps (p % g.ρ.nP)))) _ _ _ _ (by simp)
    ⟨by rw [hz]; simp, rfl, fun _ p hp => ?_⟩ ?_ ?_
  · show (zero.val[p]!).val = _
    rw [hz, getElem!_pos (List.replicate _ _) p (by simpa using hp)]; simp
  · rintro l it it' ⟨w, f⟩ hl e ⟨i1, i2, i3⟩
    dsimp only at i1 i2 i3
    unfold coordinator.Session.committed_loop0.body
    simp only [e, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
    refine spec_bind (vec_index v l (by omega)) fun c hc => ?_
    have ec : (owned v.val)[l.val]! = bytes c.val := by rw [owned_get _ (by omega), hc]
    have lc : c.val.length = 128 + g.ρ.K * g.ρ.lenA := by
      rw [← bytes_length, ← ec]; exact fits _ (Basics.get_mem (by rw [owned_length]; omega))
    refine spec_bind (add_commit_spec h c.deref (by simpa using lc) w.slice i1) ?_
    rintro ⟨fine, w'⟩ ⟨j1, j2, j3⟩
    rw [deref_val, ← ec] at j1 j3
    simp only [uncurry_apply_pair]
    split <;> rename_i d
    · refine (spec_ok _).2 ⟨_, rfl, j2.trans i1, least_keep i2 (.inr (j1.1 d)), fun z p hp => ?_⟩
      show (w'.val[p]!).val = _
      rw [j3 d p hp, map_take _ _ (by rw [owned_length]; omega), List.sum_append, List.sum_singleton]
      show ((w.val[p]!).val + _) % _ = _
      rw [i3 z p hp, Nat.mod_add_mod]
    split <;> rename_i d'
    · refine note_spec l (by omega) i2 d' (fun z => d (j1.2 z)) (fun f => cont (it', (⟨w'⟩ : alloc.vec.Vec U16), f))
        fun f hf => ⟨_, rfl, j2.trans i1, hf, fun z => ?_⟩
      exact absurd (j1.2 (least_eq_zero.1 (hf ▸ z) _ (by omega) le_rfl)) d
    · exact (spec_ok _).2 ⟨_, rfl, j2.trans i1, least_keep i2 (.inl d'), fun z => absurd (by scalar_tac) d'⟩
  · rintro it it' ⟨w, f⟩ e ⟨i1, i2, i3⟩
    unfold coordinator.Session.committed_loop0.body
    simp only [e, bind_tc_ok, spec_ok]
    rw [ht] at i2 i3
    exact ⟨_, rfl, i1, i2, by rwa [List.take_of_length_le (by rw [owned_length, lv])] at i3⟩
theorem committed_spec (C : Laws φ) (h : IsCoordinator y s F) (hu : IsDesk φ s F u t) (v) :
    coordinator.Session.committed u y v ⦃ (Gives (Asks (IsDesk φ s F)) · (t.committed φ s (owned v.val))) ⦄ := by
  have big := usize_big; have pv := pair_val; have sz := h.row.sizes
  have ⟨_, _⟩ := sz.T; have ⟨_, _⟩ := sz.K; have ⟨_, _⟩ := sz.len; have ⟨_, _, _⟩ := sz.nP
  have hk := h.row.k
  have KA : s.ρ.K * s.ρ.lenA ≤ 129 * 2432 := Nat.mul_le_mul ‹_› ‹_›
  have PK : s.ρ.nP * s.ρ.K ≤ 2048 * 129 := Nat.mul_le_mul ‹_› ‹_›
  unfold coordinator.Session.committed Desk.committed coordinator.Coordinator.group
  simp only [takes_eq, owned_length]
  refine spec_bind (advance_at h hu .Commit .Open v.len (st := .commit) (m := v.val.length) rfl (by simp)) ?_
  rintro ⟨r, u'⟩ hr
  simp only [uncurry_apply_pair]
  refine try_bind hr (fun _ => passed_on _) ?_
  rintro _ _ - ⟨⟨st, lv⟩, rfl⟩
  simp only [bind_tc_ok]
  refine bodies_bind hu v lv (fun _ => passed_on _) fun o lo => ?_
  refine spec_bind (coarse_len_spec h.row) fun len hlen => ?_
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  refine spec_bind (misfit_spec o.deref b (by simp; omega)) fun f hf => ?_
  rw [hb, ha, pv, hk, hlen, deref_val, lo] at hf
  refine fits_bind _ hu.party f hf (fun _ => passed_on _) fun _ fits => ?_
  replace fits := all_of_places (P := (·.length = 128 + s.ρ.K * s.ρ.lenA)) ((owned_length _).trans lo) fits
  refine spec_bind (row_places_spec h.row) fun pl hpl => ?_
  refine spec_bind (Usize.mul_spec (x := pl) (y := y.g.row.k) (by rw [hpl, hk]; omega)) fun n hn => ?_
  step as ⟨zero, z1, z2⟩
  refine spec_bind (sum_loop h.group o lo fits zero (by rw [z1, hn, hk, hpl])) ?_
  rintro ⟨sums, f⟩ ⟨i1, i2, i3⟩
  dsimp only at i1 i2 i3
  simp only [uncurry_apply_pair]
  refine fits_bind _ hu.party f i2 (fun _ => passed_on _) fun all _ => ?_
  have eS := nats_ext i1 (i3 all)
  generalize hS : (List.range (s.ρ.nP * s.ρ.K)).map _ = S at eS ⊢
  have rS : Coarse s.ρ (s.ρ.nP * s.ρ.K) S := ⟨by rw [← eS, nats_length, i1], fun p hp => by
    rw [← eS, nats_get _ (by omega), i3 all p hp]; exact Nat.mod_lt _ (by have := (sz.grid (p % s.ρ.nP)).1; omega)⟩
  refine spec_bind (Pₘ := fun r : alloc.vec.Vec U8 => bytes r.val = (List.range s.ρ.K).flatMap (fun j => s.ρ.encA (part S (s.ρ.nP * j) s.ρ.nP)) ∧
    r.val.length = s.ρ.K * s.ρ.lenA) ?_ fun sent ⟨s1, s2⟩ => ?_
  · unfold coordinator.Session.committed_loop1
    refine index_loop _ (fun k (r : alloc.vec.Vec U8) => bytes r.val = (List.range k).flatMap (fun j => s.ρ.encA (part S (s.ρ.nP * j) s.ρ.nP)) ∧
      r.val.length = k * s.ρ.lenA) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
    · rintro j it it' r hj e ⟨j1, j2⟩
      unfold coordinator.Session.committed_loop1.body
      simp only [e, bind_tc_ok]
      refine block_bind sz sums i1 pl j hpl (by omega) fun w hw _ => ?_
      have es : nats w.val = part S (s.ρ.nP * j.val) s.ρ.nP := by rw [hw, nats_part, eS]
      have cs := rS.part h.row.1 (show j.val < s.ρ.K by omega)
      have : j.val * s.ρ.lenA ≤ 129 * 2432 := Nat.mul_le_mul (by omega) ‹_›
      refine spec_bind (put_coarse_spec h.row r w (es ▸ cs) (by show r.val.length ≤ _; omega)) fun z hz => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
      · rw [hz, j1, es, List.range_succ, List.flatMap_append]; simp
      · rw [← bytes_length, hz, List.length_append, bytes_length, j2, es, encA_length h.row.1 cs.1]; ring
    · rintro it it' r e ⟨j1, j2⟩
      unfold coordinator.Session.committed_loop1.body
      simp only [e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, hk ▸ j1, hk ▸ j2⟩
  refine spec_bind (concat_spec o.deref view.PAIR (by simp; omega) (by omega) fun c hc => by rw [fits c (by simpa using hc)]; omega)
    fun list ⟨l1, l2⟩ => ?_
  rw [pv, deref_val] at l1 l2; rw [lo] at l2
  refine spec_bind (view_spec C h.group u.fd u.set list.deref sent.deref (by simp; omega)) fun vw hvw => ?_
  simp only [lift, bind_tc_ok]
  refine spec_bind (set_len_spec h.row) fun sl hset => ?_
  have : s.ρ.setLen ≤ 8 := by unfold Row.setLen; split <;> omega
  refine spec_bind (Pₘ := fun z : Slice U8 => bytes z.val = (le 8 t.set).take s.ρ.setLen ∧ z.val.length ≤ 8) ?_ fun nm ⟨n1, n2⟩ => ?_
  · refine spec_mono (slice_to (Array.to_slice (core.num.U64.to_le_bytes u.set)) sl (by simp; omega)) fun z hz => ?_
    rw [hz, bytes_take, to_slice_val, u64_to_le, hu.set.1, hset]; simp
  refine spec_bind (join_spec _ nm (by simp; omega)) fun w1 e1 => ?_
  refine spec_bind (join_spec w1.deref list.deref (by simp [e1]; omega)) fun w2 e2 => ?_
  refine spec_bind (join_spec w2.deref sent.deref (by simp [e2, e1]; omega)) fun w3 e3 => ?_
  have ll : ((owned o.val).flatMap (·.take 128)).length = 128 * s.ρ.T := by rw [← l1, bytes_length, l2]
  rw [deref_val, deref_val, l1, s1, hu.fd.1, hu.set.1] at hvw
  refine send_asks C ‹_› hu.count hu.seed ⟨hu.rounds.1, hu.few sz⟩ step_vals.2.1 h.gid (fun _ => ⟨l1, ll⟩) (by simp [e3, e2, e1]; omega)
    (by simp [empty_val]) ?_ (by rw [empty_val]; rfl) fun i e hi he => ?_
  · rw [deref_val, e3, deref_val, e2, deref_val, e1, bytes_append, bytes_append, bytes_append, deref_val, deref_val, to_slice_val, hu.fd.1, n1, l1, s1]
  have rd := hu.rounds.2
  exact ⟨hu.fd, rfl, hu.set, hu.signers, hu.seed, ⟨hi, by simp [send_fst, Stage.rank, st] at rd ⊢; omega⟩, hu.asks, he,
    ⟨rfl, fun _ => ⟨(owned_length _).trans lo, fits⟩⟩, ⟨l1, ll⟩, hvw, ⟨eS, fun _ => rS⟩,
    ⟨hu.low.1, by simp [send_fst, Stage.rank]⟩, ⟨hu.high.1, by simp [send_fst, Stage.rank]⟩, fun _ => hu.fresh (by simp [st, Stage.rank]),
    by simp [send_fst, Stage.rank], hu.ctx, hu.msg, hu.asked,
    ⟨hu.last.1, hu.last.2.1, hu.last.2.2.1, by simp [send_fst, Stage.Asking]⟩, by simp [send_fst]⟩
end Refine.RimeEarned.Co
