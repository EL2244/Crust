import Refine.MoulinHelped.Proof.Sign.Lists
open Common Refine.Moulin MoulinHelped
/-! # The challenges of a phase and the accepted attempts -/
noncomputable section
namespace Refine.Helped.Sign
open Rust hiding le span_loop slice_eq array_eq
open Classical Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority
open Moulin.Engine (nth)
open Shared.Gauss (Chal conj)
set_option linter.unusedSectionVars false
variable [X : moulin_majority.Ext] {G : Setup}

/-- A challenge in bytes: each coefficient mod 3. -/
def chalBytes (c : Fin 256 → ℤ) : Bytes := List.ofFn fun e => .ofNat 256 (c e % 3).toNat
theorem one_challenge (body : Span × alloc.vec.Vec U8 → Result (ControlFlow (Span × alloc.vec.Vec U8) (alloc.vec.Vec U8)))
    (a : Std.Array I64 256#usize) (hbody : ∀ it v, body (it, v) = sign.Signing.pick_loop0_loop0.body a it v)
    {c : Fin 256 → ℤ} (hc : IntsAre a.val c) (h1 : ∀ k, |c k| ≤ 1) (v : alloc.vec.Vec U8) (n : Usize)
    (hn : n.val = 256) (hv : v.val.length + 256 ≤ Usize.max) :
    loop body (⟨0#usize, n⟩, v) ⦃ r => bytes r.val = bytes v.val ++ chalBytes c ⦄ := by
  refine Rust.range_loop _ 256 (fun k (r : alloc.vec.Vec U8) => bytes r.val = bytes v.val ++ (chalBytes c).take k ∧
    r.val.length = v.val.length + k) _ _ _ hn (by simp) (by simp) ?_ ?_
  · rintro i it it' r hi e ⟨hr, hl⟩
    simp only [hbody, sign.Signing.pick_loop0_loop0.body, e, bind_tc_ok]
    refine spec_bind (Steer.array_get a i hi) fun x ex => ?_
    replace ex : x.val = c ⟨i, hi⟩ := ex ▸ ((Steer.map_ofFn _ _ _).1 hc).2 ⟨i, hi⟩
    have := abs_le.1 (h1 ⟨i, hi⟩)
    step as ⟨y, ey⟩
    simp only [Std.lift, bind_tc_ok]
    have cy : (IScalar.hcast .U8 y).val = y.val := by
      simpa only [Std.lift, spec_ok] using IScalar.hcast_inBounds_spec .U8 y (by scalar_tac)
    step as ⟨z, ez⟩
    step as ⟨r', er⟩
    refine ⟨r', rfl, ?_, by simp [er, hl]; omega⟩
    rw [er, bytes_append, hr, List.take_add_one, List.append_assoc, chalBytes, List.getElem?_ofFn, dif_pos hi]
    congr 2
    simp only [bytes_cons, bytes_nil, Option.toList_some, List.cons.injEq, and_true]
    refine Fin.ext ?_
    rw [byte_val, ez, Fin.val_ofNat]; omega
  · rintro it r e ⟨hr, -⟩
    simp only [hbody, sign.Signing.pick_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨r, rfl, by rw [hr, List.take_of_length_le (by rw [chalBytes, List.length_ofFn])]⟩
theorem steer_small {r H A mu wt} {y : Pick} (h : Steer.steerOf r H A mu wt = some y) (k) : |y.c k| ≤ 1 := by
  obtain ⟨j, -, -, e⟩ := Steer.of_steerOf r H A mu wt h
  rcases Fips.ball_entry (H y.ct) k with u | u | u <;> simp [e, u]

variable {role : Role} {keep : OutputShares} {pub : ℕ → ℕ → Fq} {img : ℕ → Vec 6 Fq} {b : sign.Batch} {H : Here G} {p : ReadyBatch} {l : List ℕ}
/-- The loop that picks a challenge for each attempt of l, where dig gives the digits of each attempt. -/
theorem pick_loop_spec (hb : Loaded role b H keep p) (mu : Array U8 64#usize) {live : alloc.vec.Vec (Option sign.Attempt)}
    (hl : LiveIs role keep pub img live.val l) (h32 : l.length ≤ 32) {w : alloc.vec.Vec U32} {wv : ℕ → Fq}
    (hw : Tab w.val (1536 * l.length) wv) (dig : ℕ → Digits)
    (hd : ∀ i (hi : i < l.length), dig l[i] = enc' 14 fun k => wv (1536 * i + k) + img l[i] k)
    (picks : alloc.vec.Vec (Option pick.Pick)) (h0 : picks.val = []) (nm : alloc.vec.Vec U8) (hn : nm.val.length ≤ 2) :
    let got (τ : ℕ) := Steer.steerOf H.l.task.row X.toExt.H p.A (bytes mu.val) (dig τ)
    sign.Signing.pick_loop0 ⟨0#usize, live.len⟩ mu live picks b w (alloc.vec.Vec.new Bool) nm ⦃ r =>
      List.Forall₂ (fun o τ => Option.Rel (Steer.PickIs p.A (dig τ)) o (got τ)) r.1.val l ∧
      r.2.1.val = l.map (fun τ => (got τ).isSome) ∧
      bytes r.2.2.val = bytes nm.val ++ l.flatMap fun τ => (got τ).elim [] fun y => chalBytes y.c ⦄ := by
  intro got
  have hwl := hw.1
  unfold sign.Signing.pick_loop0
  refine Rust.range_loop _ l.length (fun i (x : alloc.vec.Vec (Option pick.Pick) × alloc.vec.Vec Bool × alloc.vec.Vec U8) =>
      List.Forall₂ (fun o τ => Option.Rel (Steer.PickIs p.A (dig τ)) o (got τ)) x.1.val (l.take i) ∧
      x.2.1.val = (l.take i).map (fun τ => (got τ).isSome) ∧ x.2.2.val.length ≤ 2 + 256 * i ∧
      bytes x.2.2.val = bytes nm.val ++ (l.take i).flatMap fun τ => (got τ).elim [] fun y => chalBytes y.c) _ _ _
    (by simpa using hl.length_eq) (by simp) ⟨by simp [h0], by simp, by simpa using hn, by simp⟩ ?_ ?_
  · rintro i it it' ⟨v, marks, nn⟩ hi e ⟨hv, hm, ln, hnm⟩
    dsimp only at hv hm ln hnm
    obtain ⟨h', a, ea, ha⟩ := rel_get hl hi
    have lv : v.val.length = i.val := by rw [hv.length_eq]; simp; omega
    have lm : marks.val.length = i.val := by rw [hm]; simp; omega
    simp only [sign.Signing.pick_loop0.body, e, bind_tc_ok]
    step as ⟨o, eo⟩
    rw [show o = some a by rw [eo, ← ea]]
    simp only [Steer.LEN_K_eq, bind_tc_ok]
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i5, e5⟩
    step as ⟨s, es⟩
    have hs : Tab s.val 1536 fun k => wv (1536 * i.val + k) := by
      have := hw.slice (a := i2.val) (b := i5.val) (by rw [e5, e3]; nlinarith)
      rw [show i5.val - i2.val = 1536 by omega, e2] at this
      rw [es, e2]; exact this
    refine spec_bind (challenge_spec hb mu ha hs) fun o2 h2 => ?_
    rw [← hd i hi] at h2
    rw [show sign.boxed o2 = ok o2 by cases o2 <;> rfl, bind_tc_ok]
    step as ⟨v2, ev⟩
    have g2 : ∀ h, v2.val[i.val]'h = o2 := fun h => by simp [ev, ← lv]
    have l2 : i.val < v2.val.length := by simp [ev, lv]
    step as ⟨o3, e6⟩
    step as ⟨m1, em⟩
    step as ⟨o4, e7⟩
    rw [show o4 = o2 by rw [e7, g2]]
    have t1 : l.take (i.val + 1) = l.take i.val ++ [l[i.val]] := List.take_succ_eq_append_getElem hi
    have r1 : List.Forall₂ (fun o τ => Option.Rel (Steer.PickIs p.A (dig τ)) o (got τ)) v2.val (l.take (i.val + 1)) := by
      rw [ev, t1]; exact List.rel_append hv (.cons h2 .nil)
    have r2 : m1.val = (l.take (i.val + 1)).map fun τ => (got τ).isSome := by
      rw [em, t1, List.map_append, List.map_singleton, hm, e6, g2]
      change Option.Rel _ o2 (got l[i.val]) at h2
      generalize got l[i.val] = z at h2 ⊢
      cases h2 <;> rfl
    change Option.Rel _ o2 (got l[i.val]) at h2
    rw [t1, List.flatMap_append, List.flatMap_singleton, ← t1]
    generalize ez : got l[i.val] = z at h2 ⊢
    cases h2 with
    | none => exact (spec_ok _).2 ⟨_, rfl, r1, r2, by dsimp only; omega, by simpa using hnm⟩
    | some hp =>
      simp only [Std.lift, bind_tc_ok]
      unfold sign.Signing.pick_loop0_loop1
      refine spec_bind (one_challenge _ _ (fun _ _ => rfl) hp.2.2.2.1 (steer_small ez) nn _ (by simp [Slice.len]) (by scalar_tac))
        fun n1 en => (spec_ok _).2 ⟨_, rfl, r1, r2, ?_, by rw [en, hnm, List.append_assoc, Option.elim_some]⟩
      have := congrArg List.length en
      simp only [bytes_length, List.length_append, chalBytes, List.length_ofFn] at this
      dsimp only; omega
  · rintro it ⟨v, marks, nn⟩ e ⟨hv, hm, -, hnm⟩
    simp only [sign.Signing.pick_loop0.body, e, bind_tc_ok]
    rw [List.take_length] at hv hm hnm
    exact (spec_ok _).2 ⟨_, rfl, hv, hm, hnm⟩

/-- The marks of the opened bits that are 1. -/
theorem respond_loop_spec {bits : alloc.vec.Vec U64} {n : ℕ} {v : ℕ → Moulin.Fp} (h : Tab bits.val n v) :
    sign.Signing.respond_loop ⟨0#usize, bits.len⟩ bits (alloc.vec.Vec.new Bool) ⦃ r => r.val = (List.range n).map fun i => decide (v i = 1) ⦄ := by
  have := h.1
  unfold sign.Signing.respond_loop
  refine Rust.range_loop _ n (fun i (m : alloc.vec.Vec Bool) => m.val = (List.range i).map fun i => decide (v i = 1)) _ _ _
    (by simpa using this) (by simp) (by simp) ?_ ?_
  · intro i it it' m hi e hm
    simp only [sign.Signing.respond_loop.body, e, bind_tc_ok]
    refine spec_bind (h.vec i hi) fun f ef => ?_
    have lm : m.val.length = i.val := by simp [hm]
    simp only [field.Fp.Insts.CoreCmpPartialEqFp.eq, bind_tc_ok]
    step as ⟨m', em⟩
    refine ⟨m', rfl, ?_⟩
    rw [em, hm, List.range_succ, List.map_append]
    congr 2
    refine decide_eq_decide.2 ⟨fun u => ?_, fun u => UScalar.eq_of_val_eq ?_⟩
    · rw [← (Fips.okp_of ef).2, u]; unfold field.Fp.ONE; rfl
    · rw [ef, u]; unfold field.Fp.ONE; rfl
  · intro it m e hm
    simp only [sign.Signing.respond_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨m, rfl, hm⟩

end Refine.Helped.Sign
