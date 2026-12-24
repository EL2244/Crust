import Refine.RimeEarned.Proof.Coordinator.Next
import Refine.RimeEarned.Proof.Coordinator.Picks
import Refine.RimeEarned.Proof.View
import Refine.RimeEarned.Proof.Session.Shared
/-! # Reveal and Revealed -/
noncomputable section
namespace Refine.RimeEarned.Co
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq vi IsMatrix)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group} {T : Type}
variable {y : coordinator.Coordinator} {s : Group} {F : File} {u : coordinator.Session} {t : Desk}

theorem reveal_spec (C : Laws φ) (h : IsCoordinator y s F) (hu : IsDesk φ s F u t) (ctx msg : Slice U8) (hm : msg.length < 2 ^ 31) :
    coordinator.Session.reveal u y ctx msg ⦃ (Gives (Asks (IsDesk φ s F)) · (t.reveal φ s (bytes ctx.val) (bytes msg.val))) ⦄ := by
  have big := usize_big; have sz := h.row.sizes; have ⟨_, _⟩ := sz.T; have ⟨_, _⟩ := sz.K; have ⟨_, _⟩ := sz.len
  have hm : msg.val.length < 2 ^ 31 := hm
  unfold coordinator.Session.reveal Desk.reveal
  refine spec_bind (advance_at h hu .Ready .Reveal _ (st := .ready) rfl h.row.t) ?_
  rintro ⟨r, u'⟩ hr
  simp only [uncurry_apply_pair]
  by_cases st : t.stage = .ready
  swap
  · rw [need_neg fun z => st z.1] at hr ⊢
    cases r with
    | Ok _ => exact hr.elim
    | Err e => simp only [try_err, bind_tc_ok, passed_on]; exact (spec_ok _).2 hr
  rw [need_pos ⟨st, rfl⟩] at hr
  obtain ⟨_⟩ | _ := r
  swap; · exact hr.elim
  obtain ⟨-, rfl⟩ := hr
  simp only [try_ok, bind_tc_ok]
  split <;> rename_i c
  · rw [spec_ok, need_neg fun z => by have := z.2; rw [bytes_length] at this; scalar_tac]; rfl
  have lc : ctx.val.length ≤ 255 := by scalar_tac
  rw [need_pos ⟨st, by simpa using lc⟩]
  have pl := hu.attempts (rank_ge st (by decide))
  refine spec_bind (playing_spec _) fun bits hb => ?_
  replace hb := hb.trans pl.playing
  have lb : bitsLen bits.val.length ≤ 17 := by rw [hb]; simp [bitsLen]; omega
  refine spec_bind (put_bits_spec _ bits.deref (by simp; omega)) fun b0 e0 => ?_
  replace e0 : bytes b0.val = bitsToBytes (t.playing s) := by rw [e0, deref_val, hb]; rfl
  have l0 : b0.val.length ≤ 17 := by rw [← bytes_length, e0, bitsToBytes_length, Desk.playing, ← hb]; exact lb
  refine spec_bind (Pₘ := fun r : alloc.vec.Vec U8 => bytes r.val = (List.range s.ρ.K).flatMap
    (fun j => (t.attempts j).elim [] (s.ρ.encB ·.S')) ∧ r.val.length ≤ 256 * s.ρ.K) ?_ fun b1 ⟨e1, l1⟩ => ?_
  · unfold coordinator.Session.reveal_loop
    refine index_loop _ (fun k (r : alloc.vec.Vec U8) => bytes r.val = (List.range k).flatMap
      (fun j => (t.attempts j).elim [] (s.ρ.encB ·.S')) ∧ r.val.length ≤ 256 * k) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
    · rintro j it it' r hj e ⟨i1, i2⟩
      have hj : j.val < s.ρ.K := by simpa [pl.1] using hj
      unfold coordinator.Session.reveal_loop.body
      simp only [e, bind_tc_ok]
      refine spec_bind (vec_index u.attempts j (pl.1 ▸ hj)) fun o ho => ?_
      have r' := ho ▸ pl.2 j.val hj
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ← i1]
      generalize t.attempts j.val = a at r'
      cases r' with
      | none => exact (spec_ok _).2 ⟨_, rfl, by simp, by omega⟩
      | @some p a r' =>
        have ⟨s0, s1, s2⟩ := r'.sum
        refine spec_bind (put_fine_spec h.row r p.sum.deref ⟨by rw [← s1, ← s0]; simp, by rw [deref_val, s0]; exact s2⟩
          (by show r.val.length ≤ _; omega)) fun z hz => (spec_ok _).2 ⟨_, rfl, by rw [hz, deref_val, s0]; rfl, ?_⟩
        rw [← bytes_length, hz, List.length_append, bytes_length, deref_val, s0, encB_length h.row.1 s1]; omega
    · rintro it it' r e hI
      unfold coordinator.Session.reveal_loop.body
      simp only [e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa [pl.1] using hI⟩
  refine spec_bind (message_hash_spec C h.group ctx msg (by show ctx.val.length < _; omega)
    (by show 66 + ctx.val.length + msg.val.length ≤ _; omega)) fun mu hmu => ?_
  refine spec_bind (view3_spec C h.row u.vw mu b0.deref b1.deref (by simp; omega)) fun vw hvw => ?_
  rw [deref_val, deref_val, hu.vw, hmu, e0, e1] at hvw
  simp only [lift, bind_tc_ok, to_vec_eq]
  refine spec_bind (alloc.vec.Vec.push_spec b1 _ (by omega)) fun b2 e2 => ?_
  refine spec_bind (join_spec b0.deref b2.deref (by simp [e2]; omega)) fun b3 e3 => ?_
  refine spec_bind (join_spec b3.deref ctx (by simp [e3, e2]; omega)) fun b4 e4 => ?_
  refine spec_bind (join_spec b4.deref msg (by simp [e4, e3, e2]; omega)) fun b5 e5 => ?_
  have e6 : bytes b5.deref.val = bitsToBytes (t.playing s) ++ (List.range s.ρ.K).flatMap (fun j => (t.attempts j).elim [] (s.ρ.encB ·.S')) ++
      le 1 (bytes ctx.val).length ++ bytes ctx.val ++ bytes msg.val := by
    have : (UScalar.cast .U8 ctx.len).val = ctx.val.length := by scalar_tac
    simp only [deref_val, e5, e4, e3, e2, bytes_append, e1, e0, bytes_length, ← this, le_one, List.append_assoc]; rfl
  have rd := hu.rounds.2
  simp only [st, Stage.rank] at rd
  refine send_spec C (t := t) ‹_› (by exact hu.count) (by exact hu.seed) (by exact ⟨hu.rounds.1, hu.few sz⟩) _ step_vals.2.2.2.1 _ h.gid
    (fun _ => by exact ⟨hu.list.1, hu.listed (rank_ge st (by decide))⟩) b5.deref (by simp [e5, e4, e3, e2]; omega) _ (by simp [empty_val]) e6
    (congrArg bytes empty_val) core.result.Result.Ok fun i e r hi he hr => ⟨?_, hr⟩
  exact next hu (rank_ge st le_rfl) (st := .reveal) ⟨rfl, by decide⟩ ⟨hi, by simp only [Stage.rank]; omega⟩ hu.asks he hvw ⟨hu.high.1, by simp [Stage.rank]⟩ pl
    ⟨rfl, by simp; omega⟩ ⟨rfl, by simpa using hm⟩ hu.asked (idle hu (by simp [Stage.Asking]))

theorem revealed_spec (C : Laws φ) (h : IsCoordinator y s F) (hu : IsDesk φ s F u t) (v : Slice (alloc.vec.Vec U8)) :
    coordinator.Session.revealed u y v ⦃ (Gives (Asks (IsDesk φ s F)) · (t.revealed φ s (owned v.val))) ⦄ := by
  have big := usize_big; have sv := seed_val; have sz := h.row.sizes; have ⟨_, _⟩ := sz.T; have ⟨_, _⟩ := sz.K
  have hp := h.group; have hτ := tag_le s.ρ
  have : s.ρ.tagLen * (s.ρ.T - 1) ≤ 32 * 16 := Nat.mul_le_mul hτ (by omega)
  unfold coordinator.Session.revealed Desk.revealed
  simp only [takes_eq, owned_length]
  refine spec_bind (advance_at h hu .Reveal .Sign v.len (st := .reveal) (m := v.val.length) rfl (by simp)) ?_
  rintro ⟨r, u'⟩ hr
  simp only [uncurry_apply_pair]
  refine try_bind hr (fun _ => passed_on _) ?_
  rintro _ _ - ⟨⟨st, lv⟩, rfl⟩
  refine bodies_bind hu v lv (fun _ => passed_on _) fun o lo => spec_bind (tag_len_spec h.row) fun tag tv => ?_
  refine spec_bind (Usize.sub_spec (x := o.len) (y := 1#usize) (by simp; omega)) fun i2 ⟨e2, _⟩ => ?_
  replace e2 : i2.val = s.ρ.T - 1 := by simpa [lo] using e2
  refine spec_bind (Usize.mul_spec (x := tag) (y := i2) (by rw [tv, e2]; omega)) fun i3 e3 => ?_
  rw [tv, e2] at e3
  step as ⟨i4, e4⟩
  rw [sv, e3] at e4
  refine spec_bind (misfit_spec o.deref _ (by simp; omega)) fun f hf => ?_
  rw [e4, deref_val, lo] at hf
  refine fits_bind _ hu.party f hf (fun _ => passed_on _) fun _ fits => ?_
  replace fits := all_of_places ((owned_length _).trans lo) (P := (·.length = 48 + s.ρ.tagLen * (s.ρ.T - 1))) fits
  refine spec_bind (concat_spec o.deref view.SEED (by simp; omega) (by omega) fun c hc => by rw [fits c (by simpa using hc)]; omega)
    fun high ⟨l1, l2⟩ => ?_
  rw [sv, deref_val] at l1 l2; rw [lo] at l2
  have ll := hu.listed (rank_ge st (by decide))
  refine spec_bind (highs_spec C hp u.signers.deref u.list.deref high.deref hu.party.2 (by rw [← ll, ← hu.list.1]; simp) (by simpa using l2))
    fun r hr => ?_
  rw [deref_val, deref_val, deref_val, hu.signers, hu.list.1, l1] at hr
  refine try_bind hr (fun _ => passed_on _) ?_
  rintro hi pads - hh
  have lc : u.ctx.val.length < 256 := by rw [← bytes_length, hu.ctx.1]; exact hu.ctx.2
  have lm : u.msg.val.length < 2 ^ 31 := by rw [← bytes_length, hu.msg.1]; exact hu.msg.2
  refine spec_bind (message_hash_spec C hp u.ctx.deref u.msg.deref (by simpa using lc) (by simp; omega)) fun mu hmu => ?_
  rw [deref_val, deref_val, hu.ctx.1, hu.msg.1] at hmu
  have lh : ((owned o.val).flatMap (·.take 48)).length = 48 * s.ρ.T := by rw [← l1, bytes_length, l2]
  refine spec_bind (picks_loop C hp ⟨hu.sums.1, hu.sums.2 (rank_ge st (by decide))⟩ ⟨l1, by omega⟩ hh
    (hu.attempts (rank_ge st (by decide)))) fun w hw => ?_
  rw [hmu, hu.vw] at hw
  simp only [vec_clone, lift, bind_tc_ok]
  refine spec_bind (requests_spec C (t := t) ‹_› (by exact hu.count) (by exact hu.seed) (by exact ⟨hu.rounds.1, hu.few sz⟩) _
    step_vals.2.2.2.2.1 _ h.gid (fun _ => by exact ⟨hu.list.1, ll⟩) high.deref (by simp; omega) []) ?_
  rintro ⟨rq, _⟩ ⟨r1, ⟨-, r2⟩, i, hi, rfl⟩
  simp only [uncurry_apply_pair]
  refine spec_bind (tags_loop o rq tag tv hτ lo (by omega) fits r1 fun b hb => by rw [r2 b hb]; simp; omega) fun r ⟨r3, r4⟩ => ?_
  rw [deref_val, l1] at r3
  replace r3 := r3.trans (List.map_congr_left fun a _ => List.append_assoc _ _ _)
  refine spec_bind (expect_spec C _ r.deref _ fun b hb => by have := r4 b (by simpa using hb); rw [empty_val]; simp; omega) ?_
  rintro _ ⟨e, rfl, he⟩
  rw [deref_val, r3, empty_val] at he
  have rd := hu.rounds.2
  simp only [st, Stage.rank] at rd
  exact (spec_ok _).2 ⟨next hu (rank_ge st (by decide)) (st := .sign) ⟨rfl, by decide⟩ ⟨hi, by simp only [Stage.rank]; omega⟩ hu.asks ⟨he, by simp⟩
    hu.vw ⟨l1, fun _ => lh⟩ hw hu.ctx hu.msg hu.asked (idle hu (by simp [Stage.Asking])), r3⟩
end Refine.RimeEarned.Co
