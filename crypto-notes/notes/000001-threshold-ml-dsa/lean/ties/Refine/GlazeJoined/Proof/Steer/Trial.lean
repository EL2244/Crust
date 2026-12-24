import Refine.GlazeJoined.Proof.Steer.Whole
import Refine.Glaze.Proof.Centred.Trial
/-! # One trial of the test of a file -/
noncomputable section
namespace Refine.GlazeJoined.Steers
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical ControlFlow Finset
open Common (Bytes Fq q modpm)
open Fips204 (R Rq real decompose w1Encode)
open Mldsa (par ri rq vi used Red AllRed AllUnder IsMatrix ballLoop Poly intProduct read_spec set_get Gives Took)
open Glaze (Vec Ints Small ip setOf cellsOf Q_val N_val Runs Words64 cshake stream digest two)
open Glaze.Centred (noise noise_runs row_test up64)
open Glaze.Steer.Tab (Each snoc_get fill_row)
open Glaze.Steer (Upto cells_get cells_length abs_spec)
open Fips204 (highBits useHint)
open Mldsa (read r2)
open Glaze.Steering (Key File FileIs grid sign turn product centring centredScore near commitment challenge Admits keyOf spreadOf)
open Glaze.Steer (lay Has u32 i64 k_le FirstIs slice_read rows_spec clone_array)
open Glaze.Ans (q_eq get_set)
open Glaze.Comb (vec_read format_set)

attribute [local irreducible] noise
theorem labels (l : String) (h : l ∈ ["glaze-joined/rate", "glaze-joined/rate-picks", "glaze-joined/steer-name", "glaze-joined/pass"]) :
    Glaze.Named (Rust.toStr l) l := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> exact ⟨(toStr_bytes _ (by decide)).trans (by decide), by decide, by decide⟩
theorem record_length (r : rows.Row) : (record r).length < 2 ^ 10 := by
  have : r.core.widths.val.length = 2 := r.core.widths.property
  have : r.groups.val.length = 2 := r.groups.property
  simp only [record, List.length_flatMap, Glaze.Centred.word, le_length, List.map_const', List.sum_replicate, List.length_append, columns, ints,
    List.length_map]
  split_ifs <;> simp only [*, List.length_cons, List.length_nil, List.length_map, smul_eq_mul] <;> decide
theorem two_bytes_spec {f i} (d) (h : Gives d f i) (m : U16) (w : ℕ) (hm : m.val = 2 ^ w - 1) : install.two_bytes d m ⦃ a d' =>
    (∀ j < 256, (a.val[j]!).val = number (read f (i + 2 * j) 2) % 2 ^ w) ∧ Gives d' f (i + 512) ⦄ :=
  (show install.two_bytes d m = glaze.centred.two_bytes d m from rfl) ▸ Glaze.Centred.two_bytes_spec d h m w hm
theorem Frame.t0 {T S Φ n} (h : Frame T S Φ n) (v t) : Frame { T with t0 := v } { S with t0 := t } Φ n :=
  ⟨h.format, h.signers, h.cell, h.counts, h.file, h.first, h.second, h.moved, h.coarse, h.reach⟩
/-- The loop that forms the seen values is that of Glaze, on the same values in wider words. -/
theorem seen_loop (v : Vec Poly) (a : Usize) (la : a.val < v.val.length) (e ct s) : ∃ w : Vec Ints, w.val.length = v.val.length ∧
    (∀ j < 256, ((w.val[a.val]!).val[j]!).val = ((v.val[a.val]!).val[j]!).val) ∧
    install.trial_loop3_loop0 ⟨0#usize, 256#usize⟩ v a e ct s = glaze.centred.trial_loop3_loop0 ⟨0#usize, 256#usize⟩ w a e ct s := by
  let up (x : Poly) : Ints := Array.from (x.val.map (UScalar.hcast .I64)) (by rw [List.length_map]; exact x.property)
  let w : Vec Ints := alloc.vec.Vec.from (v.val.map up) (by rw [List.length_map]; exact v.property)
  have ew : w.val = v.val.map up := by simp [w]
  refine ⟨w, by rw [ew, List.length_map], fun j hj => ?_, ?_⟩
  · have l : v.val[a.val].val.length = 256 := v.val[a.val].property
    rw [ew, getElem!_pos (v.val.map up) _ (by simpa using la), List.getElem_map, getElem!_pos v.val _ la, getElem!_pos _ j (by simp [up]; omega),
      getElem!_pos _ j (by omega)]
    simp only [up, Array.from_val, List.getElem_map, Glaze.Steer.hcast32]
  · unfold install.trial_loop3_loop0 glaze.centred.trial_loop3_loop0
    congr 1
    funext ⟨it, x⟩
    simp only [install.trial_loop3_loop0.body, glaze.centred.trial_loop3_loop0.body]
    congr 1
    funext ⟨o, it'⟩
    rcases o with _ | j
    · rfl
    obtain ⟨r1, e1, rfl⟩ := spec_imp_exists (vec_read v a la)
    obtain ⟨r2, e2, rfl⟩ := spec_imp_exists (vec_read w a (by rw [ew, List.length_map]; exact la))
    have : w.val[a.val]! = up v.val[a.val]! := by rw [ew, getElem!_pos (v.val.map up) _ (by simpa using la), List.getElem_map, getElem!_pos v.val _ la]
    simp only [alloc.vec.Vec.index_slice_index, e1, e2, bind_tc_ok, this, lift, Array.index_usize, Array.getElem?_Usize_eq, up, Array.from_val, List.getElem?_map]
    simp only [uncurry_apply_pair]
    generalize (v.val[a.val]!).val[j.val]? = z
    cases z <;> simp only [Option.map_none, Option.map_some, bind_tc_ok, bind_tc_fail]

theorem trial_runs {T S Φ} (r : rows.Row) (h : Frame T S Φ r.core.signers.val) (hr : Facts r) (hc : rows.record r ⦃ v => bytes v.val = record r ⦄)
    (ef : S.P = par (setOf r.core.format)) (bd) (t : U16) : Runs (install.trial T r bd t) (trial S Φ r (bytes bd.val) t.val) fun x y =>
      x.1.1 = y.1 ∧ bytes x.1.2.val = y.2 ∧ Frame x.2 S Φ r.core.signers.val := by
  have k8 := h.k
  have big := usize_big
  unfold install.trial trial
  simp only [format_set, lift, bind_tc_ok]
  refine Runs.step ?_; step as ⟨k, ek⟩
  rw [← ef] at ek
  refine Runs.step (spec_mono hc fun a ea => ?_)
  have la : a.val.length < 2 ^ 10 := by rw [← bytes_length, ea]; exact record_length r
  refine Runs.step (spec_mono (Glaze.draw_new_spec (labels "glaze-joined/rate" (by simp)) _ (by simp; omega)) fun d hd => ?_)
  have ep : parts (Array.make 3#usize [bd.to_slice, a.deref, (core.num.U16.to_le_bytes t).to_slice]).to_slice.val =
      [bytes bd.val, record r, two t.val] := by simp [parts, ea, u16_to_le, two]
  rw [ep] at hd
  generalize stream cshake "glaze-joined/rate" _ = f at hd ⊢
  simp only [Array.to_slice_mut, uncurry_apply_pair]
  refine Runs.step (spec_mono (Glaze.fill_spec d _ hd) ?_)
  rintro ⟨d1, y⟩ ⟨l1, ey, g1⟩
  rw [uncurry_apply_pair]
  have l64 : (Array.repeat 64#usize 0#u8).to_slice.length = 64 := by simp
  rw [l64] at l1 ey g1
  have em : bytes ((Array.repeat 64#usize 0#u8).from_slice y).val = read f 0 64 := by rw [Glaze.back_val _ _ l1, ey]
  generalize (Array.repeat 64#usize 0#u8).from_slice y = mu at em
  refine Runs.step ?_; step with rows_spec core.clone.CloneI64 (fun _ => rfl) 0#i64 k as ⟨z, lz, _⟩
  refine Runs.step (spec_mono (?_ : WP.spec _ fun s : glaze.draw.Draw × Vec (Std.Array U16 256#usize) => Gives s.1 f (64 + 512 * S.P.k) ∧
    Each (fun a x => ∀ j < 256, (x.val[j]!).val = number (read f (64 + 2 * (a * 256 + j)) 2) % 2 ^ 11) S.P.k s.2.val) ?_)
  · unfold install.trial_loop0
    refine index_loop _ (fun n (s : glaze.draw.Draw × Vec (Std.Array U16 256#usize)) => Gives s.1 f (64 + 512 * n) ∧
      Each (fun a x => ∀ j < 256, (x.val[j]!).val = number (read f (64 + 2 * (a * 256 + j)) 2) % 2 ^ 11) n s.2.val)
      _ _ _ _ (by simp) ⟨g1, rfl, nofun⟩ ?_ ?_
    · rintro i it it' ⟨d, x⟩ hi e ⟨g, a⟩
      have lx := a.1
      have hb := hr.bits.1
      dsimp only at g a lx
      simp only [install.trial_loop0.body, e, bind_tc_ok]
      step as ⟨p, ep⟩
      have pv : p.val = 2 ^ 11 := by rw [ep, hb]; simp [U16.size, U16.numBits]
      step as ⟨m, em⟩
      step with two_bytes_spec d g m 11 (by omega) as ⟨b, d', b1, b2⟩
      step as ⟨x', ex⟩
      refine ⟨_, rfl, by rw [Nat.mul_succ, ← Nat.add_assoc]; exact b2, ex ▸ a.push fun j hj => ?_⟩
      rw [b1 j hj]; congr 3; omega
    · rintro it it' ⟨d, x⟩ e a
      simp only [install.trial_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, ek ▸ a⟩
  rintro ⟨d2, x⟩ ⟨g2, hx⟩
  dsimp only at g2 hx
  rw [uncurry_apply_pair]
  have ex : cellsOf x.val = (List.range (S.P.k * 256)).map fun x => number (read f (64 + 2 * x) 2) % 2 ^ 11 := by
    refine List.ext_getElem (by rw [cells_length, hx.1]; simp) fun i h1 h2 => ?_
    have hi : i < S.P.k * 256 := by simpa using h2
    have := cells_get x.val (i / 256) (i % 256) (by rw [hx.1]; omega) (by omega)
    rw [hx.2 _ (by omega) _ (by omega), Nat.div_add_mod'] at this
    rw [← getElem!_pos _ i h1, this, List.getElem_map, List.getElem_range]
  refine Runs.step (spec_mono (?_ : WP.spec _ fun s : glaze.draw.Draw × Vec Ints => Gives s.1 f (64 + 1024 * S.P.k) ∧
    Upto i64 S.P.k (fun a j => (number (read f (64 + 2 * ((S.P.k + a) * 256 + j)) 2) % 8192 : ℕ) - 4095) S.P.k s.2.val) ?_)
  · unfold install.trial_loop1
    refine index_loop _ (fun n (s : glaze.draw.Draw × Vec Ints) => Gives s.1 f (64 + 512 * S.P.k + 512 * n) ∧
      Upto i64 S.P.k (fun a j => (number (read f (64 + 2 * ((S.P.k + a) * 256 + j)) 2) % 8192 : ℕ) - 4095) n s.2.val)
      _ _ _ _ (by simp) ⟨g2, lz.trans ek, nofun⟩ ?_ ?_
    · rintro i it it' ⟨d, v⟩ hi e ⟨g, a⟩
      dsimp only at g a
      simp only [install.trial_loop1.body, e, bind_tc_ok]
      step with two_bytes_spec d g 8191#u16 13 rfl as ⟨b, d', b1, b2⟩
      refine spec_bind (fill_row i64 _ i.val v _ (by rw [a.1, ← ek]; exact hi) ?_ ?_) fun u ⟨c1, c2, c3⟩ =>
        (spec_ok _).2 ⟨_, rfl, by rw [Nat.mul_succ, ← Nat.add_assoc]; exact b2, a.next c1 c2 c3⟩
      · intro j it it' u hu hj e
        simp only [install.trial_loop1_loop0.body, e, bind_tc_ok, lift]
        step with read_spec b j hj as ⟨w, ew⟩
        have wb : w.val < 2 ^ 16 := w.hBounds
        have cw := up64 w (by omega)
        step as ⟨val, ev⟩
        step as ⟨a, back, ea, eb⟩
        step as ⟨a1, e1⟩
        refine ⟨_, _, rfl, by rw [eb, e1, ea, alloc.vec.Vec.set_val_eq], ?_⟩
        rw [i64, ev, cw, show 64 + 2 * ((S.P.k + i.val) * 256 + j.val) = 64 + 512 * S.P.k + 512 * i.val + 2 * j.val by omega,
          show 8192 = 2 ^ 13 from rfl, ← b1 _ hj, ← ew]
      · intro it it' u e; simp only [install.trial_loop1_loop0.body, e, bind_tc_ok]; rfl
    · rintro it it' ⟨d, v⟩ e ⟨g, a⟩
      simp only [install.trial_loop1.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rw [ek] at g; convert g using 1; omega, ek ▸ a⟩
  rintro ⟨d3, t0⟩ ⟨g3, ht⟩
  dsimp only at g3 ht
  have et : t0.val.map ip = (List.range S.P.k).map fun a =>
      .ofFn fun j => (number (read f (64 + 2 * ((S.P.k + a) * 256 + j.val)) 2) % 8192 : ℕ) - 4095 := by
    refine List.ext_getElem (by simp [ht.1]) fun a h1 h2 => ?_
    have ha : a < S.P.k := by simpa using h2
    rw [List.getElem_map, List.getElem_map, List.getElem_range, ← getElem!_pos t0.val a (ht.1 ▸ ha)]
    exact Glaze.ip_ext fun j hj => by rw [Vector.getElem_ofFn]; exact ht.2 a ha j hj
  have st : ∀ x ∈ t0.val, ∀ v ∈ ip x, -4095 ≤ v ∧ v ≤ 4096 := fun x hx v hv => by
    obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨j, hj, rfl⟩ := Vector.getElem_of_mem hv
    rw [Glaze.ip_get, ← getElem!_pos t0.val a ha, show ((t0.val[a]!).val[j]!).val = _ from ht.2 a (ht.1 ▸ ha) j hj]
    dsimp only
    omega
  have lt0 := ht.1
  rw [uncurry_apply_pair]
  refine Runs.step (spec_mono (set_t0_spec T t0.deref (by rw [deref_val]; exact st)) fun T1 ⟨eT, lT⟩ => ?_)
  rw [deref_val, lt0] at lT
  have h0 : Frame T1 S Φ r.core.signers.val := eT ▸ h.t0 _ S.t0
  have h1 : TableIs T1 { S with t0 := t0.val.map ip } Φ r.core.signers.val := ⟨h0.t0 T1.t0 _, lT⟩
  rw [← et, ← ex, ← em]
  refine Runs.step (spec_mono (with_image_spec h1 mu x.deref) ?_)
  rintro o ⟨o1, o2⟩
  rw [deref_val] at o1 o2
  have ok1 := picks_ok { S with t0 := t0.val.map ip } (by rw [show _ = par (setOf r.core.format) from ef]; exact Glaze.Steer.tau_le _)
    (by rw [show _ = par (setOf r.core.format) from ef]; cases r.core.format <;> decide) Φ (bytes mu.val) (cellsOf x.val) r.core.signers.val
  rw [GlazeJoined.steer] at ok1
  generalize steering { S with t0 := t0.val.map ip } Φ (bytes mu.val) (cellsOf x.val) r.core.signers.val = sp at o1 o2 ok1 ⊢
  clear ex et em hx ht
  rcases o with _ | ⟨pick, v⟩ <;> rcases sp with _ | ⟨pk, V⟩ <;> simp only [Option.map_some, Option.map_none, reduceCtorEq, Option.some.injEq] at o1
  · exact Runs.ok ⟨rfl, by simp [Array.repeat_val, bytes, zeros]; rfl, h0⟩
  subst o1
  obtain ⟨p1, p2, p3, -, p4⟩ : (pickOf pick).Ok S.P.l S.P.k := (ok1 (pickOf pick) rfl).1
  obtain ⟨hv, pr⟩ : Has u32 v.val S.P.k V ∧ _ := o2 _ rfl _ rfl
  clear ok1 o2
  have lw : pick.w1.val.length = S.P.k := by simpa [pickOf] using p3
  refine Runs.bind (noise_runs d3 g3 r.core.dev1 (by have := hr.dev1; rw [abs_lt]; omega)) ?_
  rintro ⟨y, d4⟩ ⟨Y, i⟩ - ⟨g4, hy⟩
  dsimp only at g4 hy ⊢
  obtain ⟨f1, f2, f3⟩ := Glaze.Comb.format_sizes r.core.format
  have lo : 0 < pick.offset.val.length := by have : pick.offset.val.length = S.P.l := by simpa [pickOf] using p1
                                             rw [this, ef]; omega
  refine Runs.step (spec_mono (?_ : WP.spec _ fun b : steer.Pick × Bool => b.1 = pick ∧
    (b.2 = true ↔ ∀ j < 256, |Y[j]! + ((pickOf pick).offset[0]!)[j]!| < (S.P.gamma1 - S.P.beta : ℤ))) fun ⟨pk, pass⟩ ⟨epk, hp⟩ => ?_)
  · unfold install.trial_loop2
    refine index_loop _ (fun n (b : Bool) => b = true ↔ ∀ j < n, |Y[j]! + ((pickOf pick).offset[0]!)[j]!| < (S.P.gamma1 - S.P.beta : ℤ))
      _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro j it it' b hj e hb
      have hj : j.val < 256 := hj
      simp only [install.trial_loop2.body, e, bind_tc_ok, glaze.params.Format.beta, format_set, glaze.fips.GAMMA1, lift]
      step with read_spec y j hj as ⟨a, ea⟩
      step with vec_read pick.offset 0#usize lo as ⟨row, er⟩
      step with read_spec row j hj as ⟨c, ec⟩
      have e0 : (pickOf pick).offset[0]! = ip row := by rw [pickOf, Glaze.Rules.map_get ip lo, er, ← getElem!_pos pick.offset.val 0 lo]
      have cv : c.val = ((pickOf pick).offset[0]!)[j.val]! := by rw [e0, Glaze.ip_get! _ _ hj, ec]
      have cb : |c.val| < 2 ^ 23 := by
        rw [cv, getElem!_pos ((pickOf pick).offset[0]!) _ hj]
        exact p2 _ (by rw [getElem!_pos _ 0 (by simpa [pickOf] using lo)]; exact List.getElem_mem _) _ (Vector.getElem_mem hj)
      obtain ⟨y1, y2⟩ := hy _ hj
      rw [← ea] at y1
      rw [abs_lt] at cb y2
      step as ⟨s, es⟩
      step with abs_spec s (by omega) as ⟨m, em⟩
      step as ⟨pp, hp⟩
      have eb := hp.beta
      have eb' := up64 pp.beta (by omega)
      step as ⟨g, eg⟩
      have gv : g.val = 2 ^ 19 := by rw [eg]; simp [I64.size, I64.numBits]; decide
      step as ⟨w, ew⟩
      refine ⟨_, rfl, ?_⟩
      rw [Bool.and_eq_true, hb, decide_eq_true_eq, Nat.forall_lt_succ_right, IScalar.lt_equiv, em, es, y1, cv, ew, gv, eb', eb, ef, f1]
      push_cast; rfl
    · intro it it' b e hb
      simp only [install.trial_loop2.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, rfl, hb⟩
  dsimp only at hp epk
  subst pk
  rw [uncurry_apply_pair, List.range_eq_range' (n := S.P.k), show List.range' 0 S.P.k = List.range' (0#usize : Usize).val (k.val - (0#usize : Usize).val) by
    rw [ek]; rfl]
  let seen (E : List ℤ) (a j : ℕ) : Fq := (V a j - E[j]! + (intProduct (t0.val.map ip)[a]! (pickOf pick).c)[j]! : ℤ)
  let hint (E : List ℤ) (a j : ℕ) : Bool := highBits S.P (seen E a j) ≠ ((pickOf pick).w1[a]!)[j]!
  let R (n : ℕ) (b : Bool) (o : Usize) (es : List (List ℤ)) : Prop :=
    (b = true ↔ pass = true ∧ ∀ a < n, ∀ j < 256, useHint S.P (hint es[a]! a j) (seen es[a]! a j) = ((pickOf pick).w1[a]!)[j]!) ∧
    o.val = ∑ a ∈ range n, (List.range 256).countP (hint es[a]! a)
  refine Runs.bind (Q := fun x y => x.1 = pick ∧ R S.P.k x.2.1 x.2.2 y.1) ?_ ?_
  · unfold install.trial_loop3
    refine Runs.index_loop _ _ (fun n (s : glaze.draw.Draw × Bool × Usize) (y : List (List ℤ) × ℕ) => Gives s.1 f y.2 ∧ y.1.length = n ∧
      s.2.2.val ≤ 256 * n ∧ R n s.2.1 s.2.2 y.1) _ _ _ _ _ (Nat.zero_le _) ⟨g4, rfl, le_rfl, by simp, rfl⟩ ?_ ?_
    · rintro a it it' ⟨d, b, o⟩ ⟨es, j⟩ - ha e ⟨g, le, ob, r1, r2⟩
      have ha : a.val < S.P.k := ek ▸ ha
      dsimp only at g le ob r1 r2 ⊢
      have la : a.val < t0.val.length := lt0 ▸ ha
      have body (dev : I64) (hd : |dev.val| < 2 ^ 20) (L : Ints → Ints → Poly → Result Poly)
          (hL : ∀ e ct s, L e ct s = install.trial_loop3_loop0 ⟨0#usize, 256#usize⟩ v a e ct s) :
          Runs (do
            let (e, d1) ← glaze.centred.noise d dev
            let x ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Ints) t0 a
            let ct0 ← glaze.ring.mul_sparse pick.c x
            let seen1 ← L e ct0 (Array.repeat 256#usize 0#u32)
            let a1 ← mldsa.round.high_bits (setOf r.core.format) seen1
            let a2 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Poly) pick.w1 a
            let hint ← mldsa.round.differences a1 a2
            let a3 ← mldsa.round.use_hints (setOf r.core.format) hint seen1
            let a4 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Poly) pick.w1 a
            let c ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqU32 a3 a4
            let i3 ← mldsa.round.weight hint
            let ones1 ← o + UScalar.cast .Usize i3
            ok (cont (it', d1, b && c, ones1) : ControlFlow (Span × glaze.draw.Draw × Bool × Usize) (steer.Pick × Bool × Usize)))
          ((noise dev.val f j).map fun x => (es ++ [x.1], x.2)) fun z y => ∃ s' : glaze.draw.Draw × Bool × Usize, z = cont (it', s') ∧
            Gives s'.1 f y.2 ∧ y.1.length = a.val + 1 ∧ s'.2.2.val ≤ 256 * (a.val + 1) ∧ R (a.val + 1) s'.2.1 s'.2.2 y.1 := by
        refine Runs.map (noise_runs d g dev hd) ?_
        rintro ⟨e, d1⟩ ⟨E, j'⟩ - ⟨g1, he⟩
        rw [uncurry_apply_pair]
        step as ⟨x, ex⟩
        step with Glaze.mul_sparse_spec pick.c x p4 (fun z hz => by have := st _ (ex ▸ List.getElem_mem _) z hz; rw [abs_lt]; omega) as ⟨ct, c1, c2⟩
        obtain ⟨v', v1, v2, v3⟩ := seen_loop v a (hv.1 ▸ ha) e ct (Array.repeat 256#usize 0#u32)
        rw [hL, v3]
        refine row_test r.core.format v' a (V a.val) (v1 ▸ hv.1 ▸ ha) (fun j hj => ⟨(v2 j hj).trans (hv.2 _ ha j hj), pr _ _⟩) e ct E he c2 pick.w1 (lw ▸ ha)
          _ (fun _ => rfl) o (by omega) _ _ ?_
        have w : ri pick.w1.val[a.val]! = (pickOf pick).w1[a.val]! := by
          rw [pickOf, Glaze.Rules.map_get ri (lw ▸ ha), getElem!_pos _ a.val (lw ▸ ha)]
        have p : ip ct = intProduct (t0.val.map ip)[a.val]! (pickOf pick).c := by rw [c1, Glaze.Rules.map_get ip la, ex]; rfl
        rw [w, p, ← ef]
        intro _ _ c n hc hn
        replace hn : n.val = o.val + (List.range 256).countP (hint E a.val) := hn
        have old (a') (h : a' < a.val) : (es ++ [E])[a']! = es[a']! := by rw [snoc_get, if_neg (by omega)]
        have new : (es ++ [E])[a.val]! = E := by rw [snoc_get, if_pos le.symm]
        have : (List.range 256).countP (hint E a.val) ≤ 256 := List.countP_le_length.trans (by simp)
        refine (spec_ok _).2 ⟨_, rfl, g1, by simp [le], by show n.val ≤ _; omega, ?_, ?_⟩ <;> dsimp only
        · rw [Bool.and_eq_true, r1, hc, Nat.forall_lt_succ_right (n := a.val), new, and_assoc]
          exact and_congr_right fun _ => and_congr_left fun _ => forall₂_congr fun a' h => by rw [old a' h]
        · rw [sum_range_succ, new, hn, r2]
          exact congrArg₂ _ (sum_congr rfl fun a' h => by rw [old a' (mem_range.1 h)]) rfl
      simp only [install.trial_loop3.body, e, bind_tc_ok, lift]
      rw [uncurry_apply_pair]
      dsimp only
      by_cases z : a = 0#usize
      · rw [if_pos z, if_pos (show a.val = 0 from congrArg UScalar.val z)]
        exact body _ (by have := hr.dev0; rw [abs_lt]; omega) _ fun _ _ _ => rfl
      · rw [if_neg z, if_neg (show ¬ a.val = 0 from fun y => z (UScalar.eq_of_val_eq y))]
        exact body _ (by have := hr.dev2; rw [abs_lt]; omega) _ fun _ _ _ => rfl
    · rintro it it' ⟨d, b, o⟩ ⟨es, j⟩ e ⟨-, -, -, g⟩
      simp only [install.trial_loop3.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, rfl, ek ▸ g⟩
  rintro ⟨_, b, o⟩ ⟨es, j⟩ - ⟨rfl, r1, r2⟩
  dsimp only at r1 r2
  simp only [uncurry_apply_pair, glaze.params.Format.omega, format_set, bind_tc_ok]
  rw [hp] at r1
  split <;> rename_i c
  · refine Runs.some ?_
    step as ⟨pp, hp⟩
    refine ⟨decide_eq_decide.2 ?_, rfl, h0⟩
    rw [UScalar.le_equiv, r2, hp.omega, ← ef]
    exact ⟨fun z => ⟨(r1.1 c).1, (r1.1 c).2, z⟩, fun z => z.2.2⟩
  · refine Runs.ok ⟨Eq.symm ?_, rfl, h0⟩
    dsimp only
    rw [decide_eq_false_iff_not, ← and_assoc]
    exact fun z => c (r1.2 z.1)

end Refine.GlazeJoined.Steers
