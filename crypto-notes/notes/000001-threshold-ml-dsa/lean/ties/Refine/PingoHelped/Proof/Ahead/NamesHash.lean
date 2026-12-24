import Refine.PingoHelped.Proof.Ahead.Pads
import Refine.Pingo.Proof.Locks.Views
/-! # Helpers ahead: names and short lists -/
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

theorem namedA (l : String) (h : l ∈ ["pingo/helped-list", "pingo/helped-first", "pingo/helped-second", "pingo/helped-sums", "pingo/helped-lock"]) :
    Named (Rust.toStr l) l := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> exact ⟨(toStr_bytes _ (by decide)).trans (by decide), by decide, by decide⟩
variable (hw : Words64) {Z : Form}
include hw
theorem request_spec (set signers : Slice Usize) (h1 : set.length < 2 ^ 32) (h2 : signers.length < 2 ^ 32) (s : Shape) : glaze_helped.ahead.request set signers s ⦃ r =>
    bytes r.val = request (nats set.val) (nats signers.val) ⟨s.coin, s.series.val, s.blocks.val, s.attempts.val⟩ ⦄ := by
  have m := hw.max
  have len (l : List Usize) : (l.flatMap fun a => two a.val).length = 2 * l.length := Nm.flat_length _ 2 (fun a : Usize => Nm.two_length a.val) l
  unfold glaze_helped.ahead.request request_loop0 request_loop1
  simp only [lift, bind_tc_ok]
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  step as ⟨k, hk⟩
  refine spec_bind (Nm.append_loop hw set.val (fun a => two a.val) 2 (fun _ => Nm.two_length _) (by omega) _ _ _ (by simp) h1 (by simp) ?_ ?_) fun u hu => ?_
  · intro i it it' v h e hl
    simp only [request_loop0.body, e, bind_tc_ok, lift]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    exact ⟨c, rfl, by rw [hc, bytes_append, to_slice_val, hb, ha]⟩
  · intro it it' v e
    simp [request_loop0.body, e]
  have lu : u.val.length = 2 * set.val.length := by simpa [len] using congrArg List.length hu
  have h1' : set.val.length < 2 ^ 32 := h1
  have h2' : signers.val.length < 2 ^ 32 := h2
  refine spec_bind (Nm.append_loop hw signers.val (fun a => two a.val) 2 (fun _ => Nm.two_length _) (by omega) _ _ u (by simp) h2
    (by show u.val.length < _; omega) ?_ ?_) fun v hv => ?_
  · intro i it it' v h e hl
    simp only [request_loop1.body, e, bind_tc_ok, lift]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    exact ⟨c, rfl, by rw [hc, bytes_append, to_slice_val, hb, ha]⟩
  · intro it it' v e
    simp [request_loop1.body, e]
  have lv : v.val.length = 2 * set.val.length + 2 * signers.val.length := by
    have := congrArg List.length hv
    rwa [bytes_length, List.length_append, bytes_length, len, lu] at this
  cases hc : s.coin <;> simp only [Bool.false_eq_true, if_false, if_true] <;>
  · step as ⟨o, ho⟩
    have lo : o.val.length = v.val.length + 1 := by simp [ho]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    have lb : b.val.length = o.val.length + 2 := by simp [hb]
    step as ⟨c, hc⟩
    step as ⟨d, hd⟩
    have ld : d.val.length = b.val.length + 2 := by simp [hd]
    step as ⟨e, he⟩
    step as ⟨f, hf⟩
    rw [hf, hd, hb, ho]
    simp only [bytes_append, to_slice_val, ha, hc, he, hv, hu, request, nats, List.flatMap_map]
    simp [bytes]
    rfl
theorem fine_spec (s : Shape) : Shape.fine s ⦃ r => (r = true ↔ Form.Fine ⟨s.coin, s.series.val, s.blocks.val, s.attempts.val⟩) ⦄ := by
  have m := hw.max
  have most : params.MOST_ATTEMPTS = ok 65536#usize := by
    have : params.MOST_ATTEMPTS ⦃ m => m.val = 2 ^ 16 ⦄ := by
      unfold params.MOST_ATTEMPTS
      have w : System.Platform.numBits = 64 := hw
      step as ⟨m, hm, _⟩
      rw [hm, Usize.size, Usize.numBits, UScalarTy.numBits, w]; rfl
    obtain ⟨y, e, h⟩ := spec_imp_exists this
    rw [e]; congr 1; exact UScalar.eq_of_val_eq (by simpa using h)
  unfold Shape.fine Form.Fine
  simp only [most, bind_tc_ok]
  by_cases a : s.series.val < 2 ^ 16
  swap
  · rw [if_neg (by scalar_tac)]; simp; omega
  by_cases b : s.blocks.val < 2 ^ 16
  swap
  · rw [if_pos (by scalar_tac), if_neg (by scalar_tac)]; simp; omega
  by_cases c : s.attempts.val < 2 ^ 16
  swap
  · rw [if_pos (by scalar_tac), if_pos (by scalar_tac), bind_tc_ok, if_neg (by simp; scalar_tac)]; simp; omega
  rw [if_pos (by scalar_tac), if_pos (by scalar_tac), bind_tc_ok, if_pos (by simp; scalar_tac)]
  have p : s.series.val * s.blocks.val < 2 ^ 32 := by nlinarith
  have q : s.series.val * s.blocks.val * s.attempts.val < 2 ^ 48 := by nlinarith
  step as ⟨x, hx⟩
  split
  swap
  · simp only [spec_ok, Bool.false_eq_true, false_iff]; scalar_tac
  step as ⟨y, hy⟩
  step as ⟨u, hu⟩
  rw [hy] at hu
  split
  swap
  · simp only [spec_ok, Bool.false_eq_true, false_iff]; scalar_tac
  step as ⟨y', hy'⟩
  step as ⟨u', hu'⟩
  rw [hy'] at hu'
  simp only [decide_eq_true_eq, ← hx]
  scalar_tac
theorem list_spec (pid dg : Digest) : glaze_helped.ahead.list pid dg ⦃ r => bytes r.val = listName (bytes pid.val) (bytes dg.val) ⦄ := by
  unfold glaze_helped.ahead.list
  simp only [lift, bind_tc_ok]
  refine spec_mono (digest_spec (laws hw) (namedA _ (by simp)) _ (by simp)) fun r hr => ?_
  simpa [parts, listName] using hr
theorem first_view_spec (ct : Digest) (x : Slice U8) (hx : Short x) (l : Slice (alloc.vec.Vec U8)) (hl : ∀ v ∈ l.val, v.length < 2 ^ 56) :
    first_view ct x l ⦃ r => bytes r.val = firstView (bytes ct.val) (bytes x.val) (owned l.val) ⦄ := by
  have _ := hw
  unfold first_view
  simp only [lift, bind_tc_ok]
  step with xof_two_spec (namedA "pingo/helped-first" (by simp)) (Array.make 2#usize [ct.to_slice, x]).to_slice
    (by simpa using hx.trans (show 2 ^ 56 < 2 ^ 61 by norm_num)) l (fun v hv => (hl v hv).trans (by norm_num)) as ⟨s, hs⟩
  simp only [Array.to_slice_mut]
  step with Mldsa.squeeze_spec s _ hs as ⟨t, u, h1, h2, h3⟩
  have l64 : (Array.repeat 64#usize 0#u8).to_slice.val.length = 64 := by simp
  rw [l64] at h1 h2
  rw [back_val _ _ h1, h2]
  simp [digest, parts, firstView]
theorem second_view_spec (first : Digest) {x v} (hx : Is x v) (l : Slice (alloc.vec.Vec U8)) (hl : ∀ v ∈ l.val, v.length < 2 ^ 56) (ll : l.length < 2 ^ 16) :
    second_view first x l ⦃ vw γ => bytes vw.val = (secondView (bytes first.val) v (owned l.val)).1 ∧ Holds γ.val (secondView (bytes first.val) v (owned l.val)).2 ⦄ := by
  have m := hw.max
  unfold second_view
  simp only [lift, bind_tc_ok]
  step with encode_is hx as ⟨a, ha⟩
  step with xof_two_spec (namedA "pingo/helped-second" (by simp)) (Array.make 2#usize [first.to_slice, a.to_slice]).to_slice (by simp) l
    (fun v hv => (hl v hv).trans (by norm_num)) as ⟨s, hs⟩
  have e : parts (Array.make 2#usize [first.to_slice, a.to_slice]).to_slice.val ++ owned l.val = bytes first.val :: putF v :: owned l.val := by simp [parts, ha]
  rw [e] at hs
  step as ⟨n, hn⟩
  simp only [Array.to_slice_mut]
  step with Mldsa.squeeze_spec s _ hs as ⟨t, u, h1, h2, h3⟩
  have l64 : (Array.repeat 64#usize 0#u8).to_slice.val.length = 64 := by simp
  rw [l64] at h1 h2 h3
  step as ⟨k, hk⟩
  have lo : (owned l.val).length + 1 = k.val := by simp [owned, hk]
  simp only [secondView, lo]
  generalize stream cshake "pingo/helped-second" (bytes first.val :: putF v :: owned l.val) = f at *
  have w : second_view_loop ⟨0#usize, k⟩ t (alloc.vec.Vec.with_capacity field.Fe n) ⦃ γ => Holds γ.val ((range k.val).map fun p => drawF f (64 + 32 * p)) ⦄ := by
    unfold second_view_loop
    refine index_loop _ (fun k (y : mldsa.keccak.Stream × alloc.vec.Vec field.Fe) => Gives y.1 f (64 + 32 * k) ∧
      Holds y.2.val ((range k).map fun p => drawF f (64 + 32 * p))) _ _ _ _ (by simp) ⟨by simpa using h3, ⟨by simp, rfl⟩⟩ ?_ ?_
    · rintro i it it' ⟨a, b⟩ hi e ⟨g1, g2⟩
      have bl : b.val.length = i.val := by simpa using g2.length
      simp only [second_view_loop.body, e, bind_tc_ok]
      step with field_spec a g1 as ⟨y, a', y1, y2⟩
      step as ⟨b', hb⟩
      exact ⟨_, rfl, by rwa [Nat.mul_succ, ← Nat.add_assoc], by rw [hb, List.range_succ, List.map_append]; exact g2.snoc y1⟩
    · rintro it it' ⟨a, b⟩ e ⟨-, g2⟩
      simp only [second_view_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, g2⟩
  step with w as ⟨γ, hγ⟩
  exact ⟨by rw [back_val _ _ h1, h2], hγ⟩
theorem plain_view_spec (ct : Digest) (x : Slice U8) (hx : Short x) (l : Slice (alloc.vec.Vec U8)) (hl : ∀ v ∈ l.val, v.length < 2 ^ 56) :
    names.view ct x l ⦃ vw γ => bytes vw.val = (plainView (bytes ct.val) (bytes x.val) (owned l.val)).1 ∧ Holds γ.val (plainView (bytes ct.val) (bytes x.val) (owned l.val)).2 ⦄ := by
  have _ := hw
  refine spec_mono (view_spec ct l hl x hx) ?_
  rintro ⟨vw, γ⟩ ⟨h1, h2⟩
  have e : (owned l.val).length = l.length := by simp [owned]
  unfold plainView
  rw [e]
  exact ⟨by rw [← ofFn_dig, h1], h2⟩
theorem last_view_spec (vw : Digest) (x : Slice U8) (hx : x.length = 64) : last_view vw x ⦃ r => bytes r.val = lastView (bytes vw.val) (bytes x.val) ⦄ := by
  unfold last_view
  simp only [lift, bind_tc_ok]
  step as ⟨a, ha, la⟩
  step as ⟨b, hb, lb⟩
  refine spec_mono (digest_spec (laws hw) (namedA _ (by simp)) _ (by simp; scalar_tac)) fun r hr => ?_
  simpa [parts, lastView, ha, hb, bytes_take, bytes_drop, List.slice] using hr
theorem lock_spec (τ : Tower) (vw : Digest) (i : Usize) {x v} (hx : Is x v) (y) : glaze_helped.ahead.lock vw i x y ⦃ s => Gives s (lockOf τ (bytes vw.val) i.val v (bigVal τ y)) 0 ⦄ := by
  unfold glaze_helped.ahead.lock
  simp only [lift, bind_tc_ok]
  step as ⟨b, hb⟩
  step with encode_is hx as ⟨c, hc⟩
  step with encode_spec τ y as ⟨d, hd⟩
  refine spec_mono ((laws hw).xof _ _ (namedA _ (by simp)) _ (by simp)) fun r hr => ?_
  simpa [parts, lockOf, hb, hc, hd] using hr
theorem statement_spec (pid : Digest) {c y} (hc : IsCall Γ c y) (i s : Usize) (chi : U16) : glaze_helped.ahead.statement pid c i s chi ⦃ r =>
    bytes r.val = statement (input (bytes pid.val) [y.b, i.val]) y.ct y.k y.hash ++ two s.val ++ two chi.val ∧ r.length < 2 ^ 16 ⦄ := by
  have m := hw.max
  obtain ⟨c1, c2, c3, c4, -⟩ := hc
  unfold glaze_helped.ahead.statement
  simp only [lift, bind_tc_ok]
  step with input_spec hw pid as ⟨v, hv⟩
  have lv : v.val.length = 68 := by simpa [input_length, nats] using congrArg List.length hv
  step with Refine.Pingo.statement_spec hw (alloc.vec.Vec.deref v) c.ct c.k c.hash.to_slice (by show _ < _; simp [lv]) (by show _ < _; simp) as ⟨u, hu⟩
  have lu : u.val.length = 182 := by simpa [Refine.Pingo.statement, lv, Nm.two_length] using congrArg List.length hu
  step as ⟨a, ha⟩
  step as ⟨w, hw⟩
  have lw : w.val.length = 184 := by simp [hw, lu]
  step as ⟨o, ho⟩
  refine ⟨?_, by simp [ho, lw]⟩
  rw [ho, hw, bytes_append, bytes_append, to_slice_val, to_slice_val, u16_to_le, ha, hu, deref_val, hv, to_slice_val, to_slice_val, c2, c3, c4]
  simp [nats, c1, two]
theorem seconds_spec (l : Slice (alloc.vec.Vec U8)) : blocks.seconds l ⦃ r =>
    Res (fun a v => List.Forall₂ (fun x y => Holds x.val y ∧ y.length = 11) a.val v) r ((owned l.val).mapM (getAll 11)) ⦄ := by
  have s : fold.SECOND.val = 11 := by simp [fold.SECOND]
  have w : blocks.seconds_loop ⟨0#usize, l.len⟩ l (alloc.vec.Vec.with_capacity _ l.len) true ⦃ out fine => match (owned l.val).mapM (getAll 11) with
      | .ok v => fine = true ∧ List.Forall₂ (fun x y => Holds x.val y ∧ y.length = 11) out.val v
      | .error e => fine = false ∧ e = .Malformed ⦄ := by
    unfold blocks.seconds_loop
    refine index_loop _ (fun k (y : alloc.vec.Vec (alloc.vec.Vec field.Fe) × Bool) => y.1.val.length ≤ k ∧ match ((owned l.val).take k).mapM (getAll 11) with
      | .ok v => y.2 = true ∧ List.Forall₂ (fun x y => Holds x.val y ∧ y.length = 11) y.1.val v
      | .error e => y.2 = false ∧ e = .Malformed) _ _ _ _ (by simp) ⟨by simp, rfl, .nil⟩ ?_ ?_
    · rintro i it it' ⟨o, f⟩ hi e ⟨g1, g2⟩
      have hi : i.val < l.val.length := by simpa using hi
      have := l.property
      dsimp only at g1 g2
      simp only [blocks.seconds_loop.body, e, bind_tc_ok]
      step as ⟨v, hv⟩
      step with read_spec hw (alloc.vec.Vec.deref v) fold.SECOND (by omega) as ⟨r, hr⟩
      rw [List.take_succ_eq_append_getElem (by simpa [owned] using hi), List.mapM_append, List.mapM_cons, List.mapM_nil]
      have ev : (owned l.val)[i.val]'(by simpa [owned] using hi) = bytes v.val := by simp [owned, hv]
      rw [ev]
      rw [s, deref_val] at hr
      have mal : ∀ e, getAll 11 (bytes v.val) = .error e → e = .Malformed := by
        intro e h; unfold getAll formed at h
        generalize (if (bytes v.val).length = 32 * 11 then _ else none : Option (List F)) = q at h
        cases q <;> cases h; rfl
      rcases r with y | y <;> rcases e2 : getAll 11 (bytes v.val) with a | a <;> rw [e2] at hr <;> try exact hr.elim
      · step as ⟨o', ho⟩
        refine ⟨_, rfl, by simp [ho]; omega, ?_⟩
        rcases e3 : ((owned l.val).take i.val).mapM (getAll 11) with b | b <;> rw [e3] at g2
        · exact g2
        · exact ⟨g2.1, by rw [ho]; exact List.rel_append g2.2 (.cons hr .nil)⟩
      · refine (spec_ok _).2 ⟨_, rfl, by dsimp only; omega, ?_⟩
        rcases e3 : ((owned l.val).take i.val).mapM (getAll 11) with b | b <;> rw [e3] at g2
        exacts [⟨rfl, g2.2⟩, ⟨rfl, mal _ e2⟩]
    · rintro it it' ⟨o, f⟩ e ⟨-, g2⟩
      simp only [blocks.seconds_loop.body, e, bind_tc_ok]
      rw [List.take_of_length_le (by simp [owned])] at g2
      exact (spec_ok _).2 ⟨_, rfl, g2⟩
  unfold blocks.seconds
  step with w as ⟨o, f, h⟩
  rcases e : (owned l.val).mapM (getAll 11) with b | b <;> rw [e] at h <;> obtain ⟨rfl, h⟩ := h
  · subst h; exact (spec_ok _).2 rfl
  · exact (spec_ok _).2 h
theorem all_chi_spec (τ : Tower) (l : Slice glaze_helped.ahead.Proof) {y} (h : List.Forall₂ (IsProof Z) l.val y) (hl : y.length ≤ 17) :
    all_chi l ⦃ r => bigVal τ r = bitsIn τ (y.map (·.chi)) ⦄ := by
  have m := hw.max
  have ll := h.length_eq
  have e : l.val.map (·.chi.val) = y.map (·.chi) := by
    refine List.ext_getElem (by simp [ll]) fun i h1 h2 => ?_
    have := (List.forall₂_iff_get.1 h).2 i (by simpa using h1) (by simpa using h2)
    simpa using this.2.2.2.1
  have w : all_chi_loop ⟨0#usize, l.len⟩ l (alloc.vec.Vec.with_capacity U16 l.len) ⦃ v => v.val = l.val.map (·.chi) ⦄ := by
    unfold all_chi_loop
    refine index_loop _ (fun k (v : alloc.vec.Vec U16) => v.val = (l.val.take k).map (·.chi)) _ _ _ _ (by simp) rfl ?_ ?_
    · intro i it it' v hi e g
      have hi : i.val < l.val.length := by simpa using hi
      have lv : v.val.length = i.val := by simp [g]; omega
      simp only [all_chi_loop.body, e, bind_tc_ok]
      step as ⟨p, hp⟩
      step as ⟨o, ho⟩
      exact ⟨_, rfl, by rw [ho, g, List.take_succ_eq_append_getElem hi, List.map_append, hp]; rfl⟩
    · intro it it' v e g
      simp only [all_chi_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at g⟩
  unfold all_chi
  step with w as ⟨v, hv⟩
  refine spec_mono (of_bits_spec τ _ (by simp [hv]; omega)) fun r hr => ?_
  rw [hr, deref_val, hv, nats, List.map_map, ← e]; rfl
theorem kappas_spec (l : Slice glaze_helped.ahead.Roots) {y} (h : List.Forall₂ (IsRoots Z) l.val y) (hl : y.length ≤ 17) (u : Slice field.Fe) {v} (hu : Holds u.val v)
    (lu : v.length = 1 + 128 * y.length) : glaze_helped.ahead.kappas l u ⦃ r => Holds r.val (kappas (y.map (·.1)) v) ⦄ := by
  have m := hw.max
  have ll := h.length_eq
  have ul := hu.length
  have k : params.KAPPA.val = 128 := by simp [params.KAPPA]
  let g (a : ℕ) (κ : List ℤ) (t : ℕ) : F := ((κ[t]! : ℤ) : F) * v[0]! - v[1 + 128 * a + t]!
  have inner (a : Usize) (ha : a.val < y.length) (o : alloc.vec.Vec field.Fe) (A) (ho : Holds o.val A) (la : A.length = 128 * a.val) :
      kappas_loop0_loop0 ⟨0#usize, params.KAPPA⟩ l u o a ⦃ r => Holds r.val (A ++ (range 128).map (g a.val y[a.val].1)) ⦄ := by
    obtain ⟨r1, -, r3, -⟩ : IsRoots Z (l.val[a.val]'(by omega)) y[a.val] := (List.forall₂_iff_get.1 h).2 a.val (by omega) ha
    have lk : (l.val[a.val]'(by omega)).kappa.val.length = 128 := by rw [← r3, ← r1, ints_length]
    unfold kappas_loop0_loop0
    refine index_loop _ (fun t (o : alloc.vec.Vec field.Fe) => Holds o.val (A ++ (range t).map (g a.val y[a.val].1))) _ _ _ _ (by simp) (by simpa using ho) ?_ ?_
    · intro t it it' o ht e q
      have lo : o.val.length = 128 * a.val + t.val := by simpa [la] using q.length
      simp only [kappas_loop0_loop0.body, e, bind_tc_ok]
      step as ⟨r, hr⟩
      subst hr
      step as ⟨x, hx⟩
      step with signed_spec x as ⟨f, hf⟩
      step as ⟨f1, h1⟩
      step with mul_is hf (h1 ▸ hu.get 0 (by omega)) as ⟨f2, h2⟩
      step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      step as ⟨i3, e3⟩
      have i3e : i3.val = 1 + 128 * a.val + t.val := by rw [e3, e2, e1, k]
      step as ⟨f3, h3⟩
      step with sub_is h2 (h3 ▸ hu.get i3.val (by omega)) as ⟨f4, h4⟩
      step as ⟨o', ho'⟩
      refine ⟨_, rfl, ?_⟩
      rw [ho', List.range_succ, List.map_append, ← List.append_assoc]
      refine q.snoc (h4.congr ?_)
      simp only [g, ← r1, i3e, hx]
      rw [getElem!_pos (ints _) _ (by rw [ints_length]; omega)]
      simp [ints]
    · intro it it' o e q
      simp only [kappas_loop0_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, k ▸ q⟩
  unfold glaze_helped.ahead.kappas kappas_loop0
  step as ⟨n, hn⟩
  have len (w : List (List ℤ)) : (kappas w v).length = 128 * w.length := by
    simp [kappas, List.length_flatten, List.mapIdx_eq_zipIdx_map, Function.comp_def, Nat.mul_comm]
  refine index_loop _ (fun a (o : alloc.vec.Vec field.Fe) => Holds o.val (kappas ((y.map (·.1)).take a) v)) _ _ _ _ (by simp) ⟨by simp, rfl⟩ ?_ ?_
  · intro a it it' o ha e q
    have ha : a.val < y.length := by simpa [ll] using ha
    simp only [kappas_loop0.body, e, bind_tc_ok]
    step with inner a ha o _ q (by rw [len]; simp; omega) as ⟨o', ho'⟩
    refine ⟨_, rfl, ?_⟩
    rw [List.take_succ_eq_append_getElem (by simpa using ha), kappas, List.mapIdx_concat, List.flatten_append]
    simpa [kappas, g, min_eq_left ha.le] using ho'
  · intro it it' o e q
    simp only [kappas_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [ll])] at q⟩

end Refine.PingoHelped.Ahead
