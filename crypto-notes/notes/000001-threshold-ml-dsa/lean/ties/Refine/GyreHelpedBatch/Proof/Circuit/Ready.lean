import Refine.GyreHelpedBatch.Proof.Circuit.Take
import Refine.GyreHelpedBatch.Proof.Circuit.BuildBase
/-! # A new program, its counts and its outputs -/
noncomputable section
namespace Refine.GyreHelpedBatch.Attempt
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open _root_.GyreHelped.Engine.Circuit hiding Natural Tables Prepares Counts Reads Degrees Live Draws
open _root_.GyreHelped.Ahead (BitPlace TritPlace)
open List (ofFn)

open Aeneas.Std.WP
variable [Wide] {κ : ℕ} {t : Fq} {A : Mat} {kid : Bytes} {τ : ℕ → Fq} {an : Ans κ} {r ph : ℕ} {x : circuit.Attempts}

omit [Wide] in
theorem fresh_spec (x : circuit.Attempts) : circuit.Attempts.Insts.Gyre_helpedShowsProgram.fresh x ⦃ n => n.val = 98416 ⦄ := by
  unfold circuit.Attempts.Insts.Gyre_helpedShowsProgram.fresh
  step*
omit [Wide] in
theorem shows_spec (h : x.lanes.val = κ) : circuit.Attempts.Insts.Gyre_helpedShowsProgram.shows x ⦃ a =>
    nats a.val = [if κ = 1 then 20532 else 36456, 99952] ⦄ := by
  have := n1_val; have := n2_val
  unfold circuit.Attempts.Insts.Gyre_helpedShowsProgram.shows
  refine spec_bind (Pₘ := fun (s : Usize) => s.val = if κ = 1 then 0 else 15924) ?_ fun s hs => ?_
  · split
    · exact (spec_ok _).2 (by rw [if_pos (by scalar_tac)]; rfl)
    · rw [if_neg (by scalar_tac)]; step*
  · have : s.val ≤ 15924 := by split_ifs at hs <;> omega
    step*
    have := n2_val
    simp only [nats, Array.make]
    split_ifs at hs ⊢ <;> simp <;> omega
omit [Wide] in
theorem rep_spec {T : Type} (inst : core.clone.Clone T) (a : T) (h : inst.clone a = ok a) (i : Usize) {n : ℕ} (hi : i.val = n) :
    alloc.vec.from_elem inst a i ⦃ v => v.val = List.replicate n a ⦄ :=
  spec_mono (alloc.vec.from_elem_spec inst a i h) fun _ e => hi ▸ e.1
theorem lanes_mul (i k : Usize) {n : ℕ} (hi : i.val = n) (hn : n < 2 ^ 20) (hk : k.val = κ) (h : κ ≤ 128) : i * k ⦃ r => r.val = n * κ ⦄ :=
  spec_mono (umul i k (by have : n * κ ≤ 2 ^ 20 * 128 := Nat.mul_le_mul hn.le h
                          rw [hi, hk]; omega)) fun _ e => by rw [e, hi, hk]
theorem for_key_spec {P : Setting} {p} (hp : IsPublic p P) {w} (h1 : 1 ≤ κ) (h2 : κ ≤ 128) (hw : IsView κ w t) :
    circuit.Attempts.for_key w p ⦃ a => ∀ τ (an : Ans κ), Inv t P.a.2 P.kid τ an 0 0 a ⦄ := by
  have hk : w.row.len.val = κ := by simpa using hw.length
  obtain ⟨M, -, hM, eM⟩ := hp.matrix
  unfold circuit.Attempts.for_key
  refine spec_bind (Pₘ := fun y => ∀ τ (an : Ans κ), Inv t P.a.2 P.kid τ an 0 0 { y with kid := p.kid }) ?_ fun y hy => (spec_ok _).2 hy
  unfold circuit.Attempts.new shows.View.lanes
  simp only [bind_tc_ok]
  refine spec_bind (Mldsa.matrix_clone_spec _) fun m hm => ?_
  have z (i : Usize) {n : ℕ} (hi : i.val = n) := rep_spec core.clone.CloneU32 0#u32 rfl i hi
  refine spec_bind bits_spec fun _ e => spec_bind (z _ e) fun v hv => ?_
  refine spec_bind bits_spec fun _ e => spec_bind (lanes_mul _ _ e (by norm_num) hk h2) fun _ e => spec_bind (z _ e) fun v1 hv1 => ?_
  refine spec_bind bits_spec fun _ e => spec_bind (z _ e) fun v2 hv2 => ?_
  refine spec_bind tests_spec fun _ e => spec_bind (lanes_mul _ _ e (by norm_num) hk h2) fun _ e => spec_bind (z _ e) fun v3 hv3 => ?_
  refine spec_bind trits_spec fun _ e => spec_bind (z _ e) fun v4 hv4 => spec_bind trits_spec fun _ e => spec_bind (z _ e) fun v5 hv5 => ?_
  refine spec_bind trits_spec fun _ e => spec_bind (z _ e) fun v6 hv6 => spec_bind trits_spec fun _ e => spec_bind (z _ e) fun v7 hv7 => ?_
  refine spec_bind cands_spec fun _ e => spec_bind (z _ e) fun v8 hv8 => ?_
  have two (i : Usize) (e : i.val = 2842) : 2#usize * i ⦃ r => r.val = 5684 ⦄ := by step as ⟨r, hr⟩; omega
  refine spec_bind cands_spec fun _ e => spec_bind (two _ e) fun _ e => spec_bind (z _ e) fun v9 hv9 => ?_
  refine spec_bind cands_spec fun _ e => spec_bind (two _ e) fun _ e => spec_bind (z _ e) fun v10 hv10 => ?_
  refine spec_bind tests_spec fun _ e => spec_bind (z _ e) fun v11 hv11 => spec_bind tests_spec fun _ e => spec_bind (z _ e) fun v12 hv12 => ?_
  refine spec_bind (z _ n2_val) fun v13 hv13 => ?_
  refine spec_bind (lanes_mul _ _ n1_val (by norm_num) hk h2) fun _ e => spec_bind (rep_spec _ _ rfl _ e) fun v14 hv14 => ?_
  refine spec_bind (lanes_mul _ _ n2_val (by norm_num) hk h2) fun _ e => spec_bind (rep_spec _ _ rfl _ e) fun v15 hv15 => ?_
  refine spec_bind (rep_spec _ _ rfl _ n1_val) fun v16 hv16 => spec_bind (rep_spec _ _ rfl _ n2_val) fun v17 hv17 => ?_
  refine spec_bind (z _ n1_val) fun v18 hv18 => spec_bind (z _ n2_val) fun v19 hv19 => spec_bind (z _ n1_val) fun v20 hv20 => ?_
  refine spec_bind (lanes_mul _ _ n2_val (by norm_num) hk h2) fun _ e => spec_bind (z _ e) fun v21 hv21 => ?_
  refine spec_bind (z _ n2_val) fun v22 hv22 => spec_bind (rep_spec _ _ rfl _ hk) fun v23 hv23 => (spec_ok _).2 fun τ an => ?_
  refine ⟨⟨⟨h1, h2⟩, hw, hk, ⟨M, hm ▸ hM, eM⟩, hp.kid, rfl, fun F => ?_, ?_⟩, by simp [circuit.SQUARES], by omega, by omega,
    by omega, by omega, by omega, fun s => ?_, fun k hk => absurd hk.1 (by omega), by omega, by omega⟩
  · cases F <;> simp only [fld, Fld.size, *, List.length_replicate]
  · simp only [*, List.length_replicate]
  · simp [hv23, voidAt]
omit [Wide] in
theorem clone_eq {T : Type} (inst : core.clone.Clone T) (h : ∀ a, inst.clone a = ok a) (v : alloc.vec.Vec T) :
    alloc.vec.CloneVec.clone inst v = ok v := by
  obtain ⟨s, e, hs⟩ := spec_imp_exists (Slice.clone_spec (clone := inst.clone) (s := v.slice) fun a _ => h a)
  rw [alloc.vec.CloneVec.clone, e, ← hs, bind_tc_ok]
omit [Wide] in
theorem void_last (s : Fin κ) : voidAt an 13 s ↔ (outOf (At κ t) step τ an).void s = true := by
  have e : early an s = true → live an s = false := fun h => by simp [live, h]
  simp only [outOf, voidAt, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  constructor
  · rintro (⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨j, k, -, h⟩)
    · exact .inl (e (decide_eq_true (.inl h)))
    · exact .inl (e (decide_eq_true (.inr (.inl h))))
    · exact .inl h
    · rcases fin3 j with rfl | rfl | rfl
      exacts [.inr ⟨k, .inl h⟩, .inr ⟨k, .inr (.inl h)⟩, .inr ⟨k, .inr (.inr h)⟩]
  · rintro (h | ⟨k, h | h | h⟩)
    exacts [.inr (.inr (.inl ⟨by omega, h⟩)), .inr (.inr (.inr ⟨0, k, by simp, h⟩)), .inr (.inr (.inr ⟨1, k, by simp, h⟩)),
      .inr (.inr (.inr ⟨2, k, by simp, h⟩))]
omit [Wide] in
theorem void_list (o : Out κ Fq) {v : List Bool} (hl : v.length = κ) (h : ∀ s : Fin κ, v[s.val]! = true ↔ o.void s = true) :
    v = ofFn fun s => ((readyOf o).lane s).1 :=
  List.ext_getElem (by simpa using hl) fun i h1 h2 => by
    have := h ⟨i, hl ▸ h1⟩
    rw [getElem!_pos v i h1] at this
    rw [List.getElem_ofFn, Bool.eq_iff_iff, this]; rfl
theorem ready_spec (h : Inv t A kid τ an 13 0 x) : GivesOut kid x (outOf (At κ t) step τ an) := by
  have := Wide.max
  have hk := h.fix.lanes
  have hr := h.fix.range
  have ld := h.fix.len.2.2.2.2.2.2.2.2.2.2.2.2.1
  have done : x.round ≥ circuit.DONE := by have := h.round; simp only [circuit.DONE]; scalar_tac
  have cells (F : Fld) {n : ℕ} (hn : F.size = n) (k : Fin n → Kept) (hs : ∀ i, slot (k i) = (F, i.val)) (hv : ∀ i, rndK (k i) < 13)
      (hf : F ≠ .form) : Holds (fld x F) (ofFn fun i => held t τ an (k i)) :=
    holds_ofFn ((h.fix.sizes F).trans hn) fun i => by
      simpa [cell, hs] using h.kept (k i) ⟨.inl (hv i), fun e => absurd (by simpa [hs] using e) hf⟩
  unfold GivesOut circuit.Attempts.ready
  simp only [h.fix.handed, Bool.false_eq_true, if_false, circuit.Attempts.done, done, decide_true, bind_tc_ok, if_true,
    clone_eq core.clone.CloneU32 fun _ => rfl, clone_eq core.clone.CloneBool fun _ => rfl]
  refine spec_bind (Pₘ := fun v : alloc.vec.Vec U32 => Holds v.val (ofFn fun k => At κ t (an.o6 k) + RH (At κ t) τ an k)) ?_ fun x1 hx => ?_
  · unfold circuit.Attempts.ready_loop0
    refine spec_mono (push_loop _ (fun j a => ∀ hj : j < 6 * 256, Is a (At κ t (an.o6 ⟨j, hj⟩) + RH (At κ t) τ an ⟨j, hj⟩)) _ _ rfl ?_ ?_)
      fun v hv => holds_ofFn (by simpa using hv.1) fun i => hv.2 i (by simp) i.2
    · intro j it it' v hj e hl
      have hj : j.val < 6 * 256 := by simpa using hj
      have b1 : (j.val + 1) * κ ≤ 1536 * κ := Nat.mul_le_mul_right _ hj
      have b2 : j.val * κ ≤ (j.val + 1) * κ := Nat.mul_le_mul_right _ (by omega)
      simp only [circuit.Attempts.ready_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      refine spec_bind (lanes_mul _ _ rfl (by omega) hk hr.2) fun a ha => ?_
      step as ⟨j1, hj1⟩
      refine spec_bind (lanes_mul _ _ hj1 (by omega) hk hr.2) fun b hb => spec_bind (vrange _ a b (by omega) (by omega)) fun s hs => ?_
      refine spec_bind (view_at h.fix.view s (an.o6 ⟨j, hj⟩) (by
        rw [hs, ha, hb]; exact holds_row (by omega) (h.d (by omega) ⟨j, hj⟩))) fun u hu => ?_
      refine spec_bind (h.read (.r ⟨j, hj⟩) (by simp [rndK]) (by simp [slot]) _ rfl j rfl) fun w hw => ?_
      refine spec_bind (add_is hu hw) fun y hy => ?_
      step as ⟨v', hv'⟩
      exact ⟨y, v', fun _ => hy, hv', rfl⟩
    · intro it it' v e
      simp only [circuit.Attempts.ready_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 rfl
  refine spec_bind (Pₘ := fun v : alloc.vec.Vec U32 => Holds v.val (ofFn fun i => ((mLin (At κ t) τ an i).toShow (At κ t)).value)) ?_
    fun m1 hm => ?_
  · unfold circuit.Attempts.ready_loop1
    refine spec_mono (push_loop _ (fun j a => ∀ hj : j < 5 * 256, Is a ((mLin (At κ t) τ an ⟨j, hj⟩).toShow (At κ t)).value) _ _ rfl ?_ ?_)
      fun v hv => holds_ofFn (by simpa using hv.1) fun i => hv.2 i (by simp) i.2
    · intro j it it' v hj e hl
      have hj : j.val < 5 * 256 := by simpa using hj
      simp only [circuit.Attempts.ready_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      refine spec_bind (show circuit.Attempts.mask { x with handed := true } j ⦃ _ ⦄ from mask_spec h (by omega) j ⟨j, hj⟩ rfl) fun s hs => ?_
      refine spec_bind (show_value hs) fun y hy => ?_
      step as ⟨v', hv'⟩
      exact ⟨y, v', fun _ => hy, hv', rfl⟩
    · intro it it' v e
      simp only [circuit.Attempts.ready_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 rfl
  refine spec_bind (Pₘ := fun v : alloc.vec.Vec (alloc.vec.Vec U32) =>
    List.Forall₂ (fun v s => Holds v.val (ofFn fun k => an.o6 k s)) v.val (List.finRange κ)) ?_ fun d1 hd => ?_
  · unfold circuit.Attempts.ready_loop2
    refine spec_mono (push_loop _ (fun s (a : alloc.vec.Vec U32) => ∀ hs : s < κ, Holds a.val (ofFn fun k => an.o6 k ⟨s, hs⟩)) _ _ rfl ?_ ?_)
      fun v hv => List.forall₂_iff_get.2 ⟨by simpa [hk] using hv.1, fun i h1 h2 => by
        have h2 : i < κ := by simpa using h2
        have := hv.2 i (hk ▸ h2) h2
        rw [getElem!_pos v.val i h1] at this
        rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_finRange]
        exact this⟩
    · intro s it it' v hs e hl
      have hs : s.val < κ := hk ▸ hs
      simp only [circuit.Attempts.ready_loop2.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      refine spec_bind (Pₘ := fun a : alloc.vec.Vec U32 => Holds a.val (ofFn fun k => an.o6 k ⟨s, hs⟩)) ?_ fun a ha => ?_
      · unfold circuit.Attempts.ready_loop2_loop0
        refine spec_mono (push_loop _ (fun j a => ∀ hj : j < 6 * 256, Is a (an.o6 ⟨j, hj⟩ ⟨s, hs⟩)) _ _ rfl ?_ ?_)
          fun v hv => holds_ofFn (by simpa using hv.1) fun i => hv.2 i (by simp) i.2
        · intro j it it' v hj e hl
          have hj : j.val < 6 * 256 := by simpa using hj
          have b := idx_lt (n := 1536) hj hs
          simp only [circuit.Attempts.ready_loop2_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
          refine spec_bind (lanes_mul _ _ rfl (by omega) hk hr.2) fun a ha => spec_bind (uadd _ _ (by omega)) fun c hc => ?_
          refine spec_bind (at_spec _ c (by omega)) fun y hy => ?_
          step as ⟨v', hv'⟩
          exact ⟨y, v', fun _ => by rw [hy, hc, ha]; exact h.d (by omega) ⟨j, hj⟩ ⟨s, hs⟩, hv', rfl⟩
        · intro it it' v e
          simp only [circuit.Attempts.ready_loop2_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
          exact (spec_ok _).2 rfl
      · step as ⟨v', hv'⟩
        exact ⟨a, v', fun _ => ha, hv', rfl⟩
    · intro it it' v e
      simp only [circuit.Attempts.ready_loop2.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 rfl
  refine (spec_ok _).2 ⟨⟨cells .xi rfl .xi (fun _ => rfl) (fun _ => by simp [rndK]) (by simp), hx,
    cells .e rfl .e (fun _ => rfl) (fun _ => by simp [rndK]) (by simp), hm, hd, ?_⟩, h.fix.kid, ?_⟩
  · exact void_list _ h.fix.len.2.2.2.2.2.2.2.2.2.2.2.2.2 fun s => (h.void s).trans (void_last s)
  · simp only [if_true]
    exact spec_bind (rep_spec _ _ rfl _ hk) fun v hv => (spec_ok _).2 ⟨rfl, hv⟩
end Refine.GyreHelpedBatch.Attempt
