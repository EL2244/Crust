import Refine.RimeEarned.Proof.Coordinator.Waits
import Refine.RimeEarned.Proof.View
import Refine.RimeEarned.Proof.Places
import Refine.RimeEarned.Proof.File
import Refine.RimeEarned.Proof.Steer
/-! # Opened -/
noncomputable section
namespace Refine.RimeEarned.Co
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq vi IsMatrix)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group} {T : Type}
variable {y : coordinator.Coordinator} {s : Group} {F : File} {u : coordinator.Session} {t : Desk}

theorem steer_one (C : Laws φ) (h : IsCoordinator y s F) (u : coordinator.Session) {S low vw} (hS : nats u.sums.val = S ∧ S.length = s.ρ.nP * s.ρ.K)
    (hl : Same u.low_seeds low ∧ low.length = 48 * s.ρ.T) (hv : bytes u.vw.val = vw) (j : Usize) (hj : j.val < s.ρ.K) :
    coordinator.Session.steer u y j ⦃ (Option.Rel (IsAttempt φ s.ρ) · (do
      let base := part S (s.ρ.nP * j.val) s.ρ.nP; let e ← s.steer F base; let z := F.off s e base
      if (∃ p < 256, 2 ^ 18 ≤ |z.1 p|) ∨ 8 * 2 ^ 17 < s.hints base z.2 then none else
      pure ⟨e, z.1, z.2, ← s.places φ vw low j.val base z.2, List.replicate s.ρ.nR 0, none⟩)) ⦄ := by
  have big := usize_big; have sz := h.row.sizes; have ⟨_, _, _⟩ := sz.nP
  have ⟨_, _⟩ := sz.T; have ⟨_, _⟩ := sz.K; have ⟨_, _⟩ := sz.L''
  have lS : u.sums.val.length = s.ρ.nP * s.ρ.K := by rw [← nats_length, hS.1, hS.2]
  unfold coordinator.Session.steer coordinator.Coordinator.group
  simp only [bind_tc_ok]
  refine spec_bind (row_places_spec h.row) fun pl hpl => block_bind sz u.sums lS pl j hpl hj fun w es ls => ?_
  replace es : nats w.val = part S (s.ρ.nP * j.val) s.ρ.nP := by rw [es, nats_part, hS.1]
  refine spec_bind (steer_spec h.group h.file.1 h.file.2 h.steering w ls) fun o ho => ?_
  rw [← es, ← ho]
  cases o with
  | none => exact try_none rfl ((spec_ok _).2 .none)
  | some e =>
    refine try_some (spec_bind (off_spec h.group h.file.1 h.file.2 e w (by show 256 ≤ w.val.length; omega)) fun off hoff => ?_)
    refine spec_bind (serves_spec h.group w (by omega) hoff) fun nm hnm => ?_
    simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some]
    split <;> rename_i c
    swap
    · rw [if_pos (not_not.1 (mt hnm.2 c))]; exact (spec_ok _).2 .none
    rw [if_neg (hnm.1 c)]
    simp only [lift, bind_tc_ok]
    have ej : (UScalar.cast .U16 j).val = j.val := by scalar_tac
    have ll : u.low_seeds.val.length = 48 * s.ρ.T := by rw [← bytes_length, hl.1, hl.2]
    refine spec_bind (places_spec C (g := s) h.row u.vw u.low_seeds.deref _ w off.o.deref (by simp; omega) ls (by simpa using hoff.o))
      fun o ho => ?_
    rw [deref_val, hl.1, hv, ej] at ho
    generalize s.places φ vw low j.val (nats w.val) _ = I at ho
    cases ho with
    | none => exact try_none rfl ((spec_ok _).2 .none)
    | some r =>
      refine try_some (spec_bind (row_refined_spec h.row) fun n hn => ?_)
      step as ⟨z, z1, z2⟩
      exact .some ⟨rfl, hoff, r, ⟨by rw [z1, hn]; simp [nats], by simp, fun e he => by rw [List.eq_of_mem_replicate he]; omega⟩, .none⟩

theorem opened_spec (C : Laws φ) (h : IsCoordinator y s F) (hu : IsDesk φ s F u t) (v) :
    coordinator.Session.opened u y v ⦃ (Gives (Asks (IsDesk φ s F)) · (t.opened φ s F (owned v.val))) ⦄ := by
  have big := usize_big; have sv := seed_val; have sz := h.row.sizes
  have ⟨_, _⟩ := sz.T; have ⟨_, _⟩ := sz.K; have hk := h.row.k
  unfold coordinator.Session.opened Desk.opened
  simp only [takes_eq, owned_length]
  refine spec_bind (advance_at h hu .Open .Refine v.len (st := .open) (m := v.val.length) rfl (by simp)) ?_
  rintro ⟨r, u'⟩ hr
  simp only [uncurry_apply_pair]
  refine try_bind hr (fun _ => passed_on _) ?_
  rintro _ _ - ⟨⟨st, lv⟩, rfl⟩
  have rk : t.stage.rank = 1 := by rw [st]; rfl
  refine bodies_bind hu v lv (fun _ => passed_on _) fun o lo => ?_
  refine spec_bind (misfit_spec o.deref _ (by simp; omega)) fun f hf => ?_
  rw [sv, deref_val, lo] at hf
  refine fits_bind _ hu.party f hf (fun _ => passed_on _) fun _ fits => ?_
  replace fits := all_of_places (P := (·.length = 48)) ((owned_length _).trans lo) fits
  refine spec_bind (concat_spec o.deref view.SEED (by simp; omega) (by omega) fun c hc => by rw [fits c (by simpa using hc)]; omega)
    fun low ⟨l1, l2⟩ => ?_
  rw [sv, deref_val] at l1 l2; rw [flatMap_take_eq fits] at l1; rw [lo] at l2
  refine spec_bind (unpadded_spec C h.group u.signers.deref u.list.deref low.deref u.sums.deref hu.party.2
    (by rw [← hu.listed rk.ge, ← hu.list.1]; simp) (by simpa using l2) (by rw [deref_val, hu.sums.1]; exact hu.sums.2 rk.ge)) fun r hr => ?_
  rw [deref_val, deref_val, deref_val, deref_val, hu.signers, hu.list.1, l1, hu.sums.1] at hr
  refine try_bind hr (fun _ => passed_on _) ?_
  rintro val S - ⟨s1, s2⟩
  have ll : (owned o.val).flatten.length = 48 * s.ρ.T := by rw [← l1, bytes_length, l2]
  dsimp only
  generalize hn : (fun j : ℕ => (do
    let e ← s.steer F (part S (s.ρ.nP * j) s.ρ.nP)
    if (∃ p < 256, 2 ^ 18 ≤ |(F.off s e (part S (s.ρ.nP * j) s.ρ.nP)).1 p|) ∨
      8 * 2 ^ 17 < s.hints (part S (s.ρ.nP * j) s.ρ.nP) (F.off s e (part S (s.ρ.nP * j) s.ρ.nP)).2 then none else
    pure ⟨e, (F.off s e (part S (s.ρ.nP * j) s.ρ.nP)).1, (F.off s e (part S (s.ρ.nP * j) s.ρ.nP)).2,
      ← s.places φ t.vw (owned o.val).flatten j (part S (s.ρ.nP * j) s.ρ.nP) (F.off s e (part S (s.ρ.nP * j) s.ρ.nP)).2,
      List.replicate s.ρ.nR 0, none⟩ : Option Attempt)) = named
  have hn' (j : ℕ) := congrFun hn j
  simp only [hn']
  refine spec_bind (Pₘ := fun r : alloc.vec.Vec (Option coordinator.Attempt) × alloc.vec.Vec U8 => Plays φ s.ρ r.1.val named ∧
    bytes r.2.val = (List.range s.ρ.K).flatMap (fun j => (named j).elim [] (le 2 ·.e)) ∧ r.2.val.length ≤ 2 * s.ρ.K) ?_ ?_
  · unfold coordinator.Session.opened_loop
    refine index_loop _ (fun k (r : alloc.vec.Vec (Option coordinator.Attempt) × alloc.vec.Vec U8) => r.1.val.length = k ∧
      (∀ j < k, Option.Rel (IsAttempt φ s.ρ) r.1.val[j]! (named j)) ∧
      bytes r.2.val = (List.range k).flatMap (fun j => (named j).elim [] (le 2 ·.e)) ∧ r.2.val.length ≤ 2 * k) _ _ _ _ (by simp)
      ⟨by simp [(hu.fresh (by omega)).1], by simp, rfl, by simp⟩ ?_ ?_
    · rintro j it it' ⟨w, offs⟩ hj e ⟨i1, i2, i3, i4⟩
      dsimp only at i1 i2 i3 i4
      unfold coordinator.Session.opened_loop.body
      simp only [e, bind_tc_ok]
      refine spec_bind (steer_one C h _ (by exact ⟨s1, s2.1⟩) (by exact ⟨l1, ll⟩) (by exact hu.vw) j (by omega)) fun o ho => ?_
      rw [show _ = named j.val from hn' j.val] at ho
      have more (z : alloc.vec.Vec (Option coordinator.Attempt)) (hz : z.val = w.val ++ [o]) :
          z.val.length = j.val + 1 ∧ ∀ i < j.val + 1, Option.Rel (IsAttempt φ s.ρ) z.val[i]! (named i) :=
        ⟨by simp [hz, i1], fun i hi => by
          rw [hz, get_concat]; split
          · rw [i1] at *; subst i; exact ho
          · exact i2 i (by omega)⟩
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ← i3]
      generalize named j.val = a at ho
      cases ho with
      | none =>
        simp only [bind_tc_ok, uncurry_apply_pair]
        refine spec_bind (alloc.vec.Vec.push_spec w _ (by omega)) fun z hz => (spec_ok _).2 ⟨_, rfl, (more z hz).1, (more z hz).2, by simp, by dsimp only; omega⟩
      | @some p a r =>
        simp only [bind_tc_ok, lift, bind_assoc, uncurry_apply_pair]
        refine spec_bind (extend_spec offs _ (by simp; omega)) fun q hq => ?_
        refine spec_bind (alloc.vec.Vec.push_spec w _ (by omega)) fun z hz => (spec_ok _).2 ⟨_, rfl, (more z hz).1, (more z hz).2, ?_, by simp [hq]; omega⟩
        show bytes q.val = _
        rw [hq, bytes_append, Option.elim_some, ← r.index, ← u16_to_le]; simp
    · rintro it it' ⟨w, offs⟩ e ⟨i1, i2, i3, i4⟩
      unfold coordinator.Session.opened_loop.body
      simp only [e, bind_tc_ok, spec_ok]
      rw [hk] at i1 i2 i3 i4
      exact ⟨_, rfl, ⟨i1, i2⟩, i3, i4⟩
  rintro ⟨w, offs⟩ ⟨i1, i2, i3⟩
  simp only [uncurry_apply_pair, lift, bind_tc_ok]
  dsimp only at i1 i2 i3
  refine spec_bind (playing_spec _) fun bits hb => ?_
  replace hb := hb.trans i1.playing
  have lb : bitsLen bits.val.length ≤ 17 := by rw [hb]; simp [bitsLen]; omega
  refine spec_bind (put_bits_spec _ bits.deref (by simp; omega)) fun b1 e1 => ?_
  replace e1 : bytes b1.val = bitsToBytes bits.val := by simpa using e1
  have lb1 : b1.val.length ≤ 17 := by rw [← bytes_length, e1, bitsToBytes_length]; exact lb
  rw [hb] at e1
  refine spec_bind (view2_spec C h.row u.vw low.deref b1.deref offs.deref (by simp; omega)) fun vw hvw => ?_
  rw [deref_val, deref_val, deref_val, hu.vw, l1, e1, i2] at hvw
  refine spec_bind (join_spec low.deref b1.deref (by simp; omega)) fun w1 e2 => ?_
  refine spec_bind (join_spec w1.deref offs.deref (by simp [e2]; omega)) fun w2 e3 => ?_
  refine send_asks C ‹_› hu.count hu.seed ⟨hu.rounds.1, hu.few sz⟩ step_vals.2.2.1 h.gid (fun _ => ⟨hu.list.1, hu.listed rk.ge⟩)
    (by simp [e3, e2]; omega) (by simp [empty_val]) ?_ (by rw [empty_val]; rfl) fun i e hi he => ?_
  · rw [deref_val, e3, deref_val, e2, bytes_append, bytes_append, deref_val, deref_val, deref_val, l1, e1, i2]
  have rd := hu.rounds.2
  exact ⟨hu.fd, rfl, hu.set, hu.signers, hu.seed, ⟨hi, by simp [send_fst, Stage.rank, st] at rd ⊢; omega⟩, hu.asks, he,
    ⟨hu.commits.1, fun _ => hu.commits.2 rk.ge⟩, ⟨hu.list.1, hu.listed rk.ge⟩, hvw, ⟨s1, fun _ => s2⟩, ⟨l1, fun _ => ll⟩,
    ⟨hu.high.1, by simp [send_fst, Stage.rank]⟩, by simp [send_fst, Stage.rank], fun _ => i1, hu.ctx, hu.msg,
    hu.asked, ⟨hu.last.1, hu.last.2.1, hu.last.2.2.1, by simp [send_fst, Stage.Asking]⟩, fun _ j a ha => by
      simp only [send_fst, ← hn' j, Option.mem_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at ha
      obtain ⟨_, -, ha⟩ := ha
      split_ifs at ha
      obtain ⟨_, -, ha⟩ := Option.bind_eq_some_iff.1 ha
      cases ha; rfl⟩
end Refine.RimeEarned.Co
