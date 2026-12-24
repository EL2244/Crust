import Refine.FrazilRobust.Proof.Audit.Answers
import Refine.SeedEngine.Proof.ListsK
/-! # Weights and sums -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Values
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group)
open frazil.sources (Want)
open frazil_robust.commit (At)
open Common (Bytes Vec)
open Refine.Mldsa (Gives)
open Rust.Scalar Refine.SeedEngine.Proof Refine.Frazil.Proof.Commit
open Refine.SeedEngine.Proof.Roots (sget vget vmut set_same set_other)
open Refine.SeedEngine.Proof.Gr (nats_at aget each_loop mask_spec)
open seed_engine (Abort)
open frazil_robust.letter (Reader)
open Refine.SeedEngine.Batch.Proof.Codes (unpack_some unpack_pack unpackQ_some unpackQ_pack unpackBits_some chunks chunk_length kBytes_kOf)
open Refine.Mldsa (read)
open Finset (range)
variable {p : Profile}

theorem rows_spec (W : Words64) (hp : Robust p) (part : Usize) (h : part.val < 2) {t i} (s : mldsa.keccak.Stream) (hs : Gives s t i) {n : ℕ}
    (hn : 8 * n = 64 * places part.val * (17 - part.val)) : audit.rows s p part ⦃ v s' =>
      nats v.val = split (17 - part.val) (64 * places part.val) (number (read t i n)) ∧ Gives s' t (i + n) ⦄ := by
  have := Frazil.Proof.places_le part.val
  have := usize_big
  have sv := sums_val
  unfold audit.rows
  refine spec_bind (Frazil.Proof.places_spec part h) fun a ha => spec_bind (Usize.mul_spec (by rw [sv]; omega)) fun c hc => ?_
  rw [sv, ha] at hc
  refine spec_bind (ring_spec hp part h) fun w hw => spec_bind (SeedEngine.Proof.bytes_spec W c w (by omega) (by omega)) fun k hk => ?_
  replace hk : k.val = n := by rw [hk, hc, hw]; omega
  refine spec_bind (Draw.fromElem_spec _ _ rfl _) fun z hz => ?_
  simp only [Draw.mut_eq, bind_tc_ok, Std.uncurry_apply_pair]
  refine spec_bind (Refine.Mldsa.squeeze_spec s z.slice hs) fun ⟨s2, y⟩ ⟨l, e, g⟩ => ?_
  have lz : z.slice.val.length = n := by show z.val.length = n; rw [hz, List.length_replicate, hk]
  rw [lz] at l e g
  refine spec_bind (Frazil.Proof.places_spec part h) fun a' ha' => spec_bind (Usize.mul_spec (by rw [sv]; omega)) fun c' hc' => ?_
  rw [sv, ha'] at hc'
  refine spec_bind (ring_spec hp part h) fun w' hw' => spec_bind (take_values_spec W _ c' w' (by omega) (by omega)) fun r hr => ?_
  rw [deref_val, vec_mk_val, e, hc', hw', unpack, if_pos ⟨by rw [← e, bytes_length, l]; omega, by
    rw [← e, Nat.mul_comm, ← hn, ← l]; exact Take.number_lt' _⟩] at hr
  obtain ⟨-, u⟩ | ⟨v, _, rfl, u, hv⟩ := Take.cases hr <;> cases u
  simp only [core.result.Result.unwrap_or_default, bind_tc_ok, spec_ok]
  exact ⟨hv, g⟩

theorem many_add {t : Tape} {a b i : ℕ} {x} (h : manyBelowQ t (a + b) i = some x) :
    ∃ u v, manyBelowQ t a i = some u ∧ manyBelowQ t b u.2 = some v ∧ x = (u.1 ++ v.1, v.2) := by
  induction a generalizing i x with
  | zero => exact ⟨([], i), x, rfl, by simpa using h, rfl⟩
  | succ a ih =>
    rw [Nat.add_right_comm, manyBelowQ] at h
    obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨u, v, hu, hv, rfl⟩ := ih hz
    exact ⟨(y.1 :: u.1, u.2), v, by rw [manyBelowQ, hy, Option.bind_some, hu]; rfl, hv, rfl⟩
theorem read_add (t : Tape) (i a b : ℕ) : read t i (a + b) = read t i a ++ read t (i + a) b := by
  simp only [Refine.Mldsa.read, List.ofFn_add, Fin.val_natAdd, Nat.add_assoc]; rfl
theorem read_length (t : Tape) (i a : ℕ) : (read t i a).length = a := List.length_ofFn

theorem weights_new (W : Words64) (hp : Robust p) (last : Digest) (y : Usize) (v : Slice U8) (w : Blend)
    (e : blend p (bytes last.val) y.val (bytes v.val) = some w) : audit.Weights.new p last y v ⦃ r => IsBlend p r w ⦄ := by
  have := hp.numbers
  have := usize_big
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hx
  unfold audit.Weights.new
  simp only [lift, bind_tc_ok]
  refine spec_bind (oracle_spec "frazil-robust/sums" _ ⟨by decide +kernel, by decide +kernel⟩) fun s hs => ?_
  rw [show joined _ = le 1 0 ++ bytes last.val ++ le 2 y.val ++ bytes v.val by
    simp [joined, parts, Array.make, Frazil.Proof.cast16]; rfl] at hs
  generalize oracle _ _ = t at *
  refine spec_bind (rows_spec W hp 0#usize (by simp) s hs (n := 174080) rfl) fun ⟨a, s1⟩ ⟨ha, g1⟩ => ?_
  refine spec_bind (rows_spec W hp 1#usize (by simp) s1 g1 (n := 196608) rfl) fun ⟨b, s2⟩ ⟨hb, g2⟩ => ?_
  simp only [Std.uncurry_apply_pair, Frazil.Proof.View.first_part, bind_tc_ok]
  refine spec_bind (core.num.Usize.div_ceil_spec _ _ (by simp [seed_engine.fq.DEGREE])) fun n hn => ?_
  replace hn : n.val = 117 := by simpa [seed_engine.fq.DEGREE] using hn
  refine spec_bind (Pₘ := fun r : mldsa.keccak.Stream × alloc.vec.Vec seed_engine.fq.F => Gives r.1 t z.2 ∧ RedF r.2.val ∧
    elsF r.2.val = (List.range 117).map fun n => fOf ((z.1.drop (11 * n)).take 11)) ?_ fun ⟨s3, mu⟩ ⟨g3, red, hmu⟩ => ?_
  · unfold audit.Weights.new_loop0
    refine index_loop _ (fun k (r : mldsa.keccak.Stream × alloc.vec.Vec seed_engine.fq.F) => ∃ j, Gives r.1 t j ∧ RedF r.2.val ∧
      (elsF r.2.val = (List.range k).map fun n => fOf ((z.1.drop (11 * n)).take 11)) ∧
      manyBelowQ t (11 * (117 - k)) j = some (z.1.drop (11 * k), z.2)) _ _ _ _ (by simp) ⟨_, g2, by simp [RedF], rfl, hz⟩ ?_ ?_
    · rintro i it it' ⟨s, m⟩ hi nx ⟨j, g, red, hm, rest⟩
      have lm : m.val.length = i.val := by simpa [elsF] using congrArg List.length hm
      rw [show 11 * (117 - i.val) = 11 + 11 * (117 - (i.val + 1)) by omega] at rest
      obtain ⟨u, u', hu, hu', e⟩ := many_add rest
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      obtain ⟨lu, lt, -⟩ := manyBelowQ_facts (l := u.1) (j := u.2) hu
      obtain ⟨-, c1, c2⟩ := cut lu e1.symm
      simp only [audit.Weights.new_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
      refine spec_bind (drawF_spec s g hu) fun ⟨f, s'⟩ ⟨hf, g'⟩ => spec_bind (alloc.vec.Vec.push_spec m f (by omega)) fun m' hm' => ?_
      refine (spec_ok _).2 ⟨_, rfl, u.2, g', fun c hc => ?_, ?_, by rw [hu', Nat.mul_succ, ← List.drop_drop, c2, e2]⟩
      · rcases List.mem_append.1 (hm' ▸ hc) with hc | hc
        · exact red c hc
        · exact fun d hd => lt _ (hf ▸ List.mem_map_of_mem (List.mem_singleton.1 hc ▸ hd))
      · rw [hm', elsF, List.map_append, ← elsF, hm, List.range_succ, List.map_append, List.map_singleton, List.map_singleton, c1, ← hf]; rfl
    · rintro it it' ⟨s, m⟩ nx ⟨j, g, red, hm, rest⟩
      simp only [audit.Weights.new_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
      rw [hn] at hm rest
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj rest)
      exact (spec_ok _).2 ⟨_, rfl, g, red, hm⟩
  refine spec_bind (size_spec p 1#usize (by simp)) fun c hc => spec_bind (size_spec p 1#usize (by simp)) fun c' hc' => ?_
  replace hc : c.val = p.t.val := hc.trans hp.panels.2.2
  replace hc' : c'.val = p.t.val := hc'.trans hp.panels.2.2
  refine spec_bind (Usize.add_spec (by simp; omega)) fun d hd => ?_
  replace hd : d.val = c'.val + 1 := hd
  have le : p.t.val * (p.t.val + 1) ≤ 17 * 18 := Nat.mul_le_mul (by omega) (by omega)
  refine spec_bind (Usize.mul_spec (by rw [hc, hd, hc']; omega)) fun m hm => ?_
  refine spec_bind (Usize.div_spec m (by simp)) fun k hk => ?_
  replace hk : k.val = m.val / 2 := hk
  rw [hm, hc, hd, hc'] at hk
  rw [← hk]
  refine spec_bind (Pₘ := fun r : alloc.vec.Vec seed_engine.k.K => (elsK r.val).flatMap kBytes = read t z.2 (32 * k.val)) ?_ fun keys hkeys => ?_
  · unfold audit.Weights.new_loop1
    refine index_loop _ (fun g (r : mldsa.keccak.Stream × alloc.vec.Vec seed_engine.k.K) => Gives r.1 t (z.2 + 32 * g) ∧
      (elsK r.2.val).flatMap kBytes = read t z.2 (32 * g)) _ _ _ _ (by simp) ⟨g3, rfl⟩ ?_ ?_
    · rintro i it it' ⟨s, m⟩ hi nx ⟨g, hm⟩
      have lm := congrArg List.length hm
      rw [(chunkK _).1, read_length, elsK, List.length_map] at lm
      simp only [audit.Weights.new_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair] at lm ⊢
      refine spec_bind (drawK_spec s g) fun ⟨f, s'⟩ ⟨hf, g'⟩ => spec_bind (alloc.vec.Vec.push_spec m f (by omega)) fun m' hm' => ?_
      refine (spec_ok _).2 ⟨_, rfl, g', ?_⟩
      rw [hm', elsK, List.map_append, List.flatMap_append, ← elsK, hm, Nat.mul_succ, read_add, List.map_singleton, List.flatMap_singleton, hf,
        kBytes_kOf (read_length ..)]
    · rintro it it' ⟨s, m⟩ nx ⟨-, hm⟩
      simp only [audit.Weights.new_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, hm⟩
  have bound (w c n : ℕ) : Bounded c (2 ^ w) (split w c n) := ⟨Batch.Proof.Codes.split_length .., Batch.Proof.Codes.split_lt _ _ _⟩
  refine (spec_ok _).2 ⟨?_, red, by dsimp only; exact bound .., by dsimp only; exact bound .., (List.length_map _).trans List.length_range,
    (elementsIn_length _).trans (by rw [read_length, hk]; omega)⟩
  rw [← hkeys, elements_flat, ← hmu]
  exact congrArg₂ (Blend.mk · · _ _) ha hb

theorem dot_spec (w : Slice U32) (x : Slice U64) (h : w.val.length ≤ x.val.length) :
    audit.dot w x ⦃ r => r.val = (∑ i ∈ range w.val.length, (nats w.val)[i]! * (nats x.val)[i]!) % 2 ^ 32 ⦄ := by
  unfold audit.dot audit.dot_loop
  refine index_loop _ (fun k (r : U32) => r.val = (∑ i ∈ range k, (nats w.val)[i]! * (nats x.val)[i]!) % 2 ^ 32) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' r hi nx hr
    have hi : i.val < w.val.length := by simpa using hi
    simp only [audit.dot_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, sget w i hi, sget x i (by omega), lift]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [core.num.U32.wrapping_add_val_eq, core.num.U32.wrapping_mul_val_eq, UScalar.cast_val_eq, size_eq, hr, Finset.sum_range_succ, nats_at, nats_at]
    show (_ + _ * (_ % 2 ^ 32) % 2 ^ 32) % 2 ^ 32 = _
    rw [Nat.mul_mod_mod, ← Nat.add_mod]
  · intro it it' r nx hr
    simp only [audit.dot_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hr⟩

theorem on_spec {w : audit.Weights} {y : Blend} (hw : IsBlend p w y) (part : Usize) (h : part.val < 2) (x : Slice U64) (hx : places part.val ≤ x.val.length) :
    audit.Weights.on w part x ⦃ r => nats r.val = y.on 32 part.val (nats x.val) ⦄ := by
  have := Frazil.Proof.places_le part.val
  have := usize_big
  have sv := sums_val
  obtain ⟨rfl, -, f1, f2, -⟩ := hw
  have row : (if part.val = 0 then (blendIn w).first else (blendIn w).second) = nats (w.x.val[part.val]!).val ∧
      (w.x.val[part.val]!).val.length = places part.val * 64 := by
    obtain e | e : part.val = 0 ∨ part.val = 1 := by omega
    · rw [e]; exact ⟨rfl, (nats_length _).symm.trans f1.1⟩
    · rw [e]; exact ⟨rfl, (nats_length _).symm.trans f2.1⟩
  unfold audit.Weights.on audit.Weights.on_loop Blend.on
  rw [row.1]
  refine spec_bind (Draw.fromElem_spec _ _ rfl _) fun o ho => ?_
  refine spec_mono (Roots.rewrite_loop _ (fun t v => v.val = (∑ i ∈ range (places part.val),
    (nats (w.x.val[part.val]!).val)[places part.val * t + i]! * (nats x.val)[i]!) % 2 ^ 32) _ o (by simp [ho]) ?_ ?_) fun r ⟨l, e⟩ =>
      Draw.nats_ext (by simp [l, sv]) fun j hj => by rw [Draw.Add.nth_eq, e j (l ▸ hj), Draw.range_at _ _ (by omega)]
  · rintro i it it' z hi nx l -
    have := Nat.mul_le_mul_left (places part.val) (show i.val + 1 ≤ 64 by omega)
    have lr := row.2
    simp only [audit.Weights.on_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, aget w.x part (by simpa using h), vmut z i (by omega), lift]
    generalize w.x.val[part.val]! = v at *
    refine spec_bind (Frazil.Proof.places_spec part h) fun a ha => spec_bind (Usize.mul_spec (by rw [ha]; rw [Nat.mul_succ] at this; omega))
      fun c hc => ?_
    rw [ha] at hc
    rw [Nat.mul_succ] at this
    step as ⟨s, hs, _⟩
    refine spec_bind (Frazil.Proof.places_spec part h) fun a' ha' => ?_
    refine spec_bind (Draw.Add.slice_to s a' (by rw [hs, List.length_drop]; omega)) fun u hu => ?_
    have lu : u.val.length = places part.val := by rw [hu, List.length_take, hs, List.length_drop]; omega
    refine spec_bind (dot_spec u x (by omega)) fun d hd => (spec_ok _).2 ⟨_, ?_, rfl⟩
    rw [U32.cast_U64_val_eq, hd, lu]
    refine congrArg (· % 2 ^ 32) (Finset.sum_congr rfl fun k hk => congrArg (· * _) ?_)
    exact (hu ▸ Draw.Add.nth_take _ (ha' ▸ Finset.mem_range.1 hk)).trans (hs ▸ hc ▸ Draw.Add.nth_drop ..)
  · rintro it it' z nx
    simp [audit.Weights.on_loop.body, nx]
theorem on_mod (y : Blend) {n : ℕ} (h : n ≤ 32) (a : ℕ) (x : List ℕ) : (y.on 32 a x).map (· % 2 ^ n) = y.on n a x := by
  simp only [Blend.on, List.map_map, Function.comp_def, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 h)]
theorem on_bounded (y : Blend) (n a : ℕ) (x : List ℕ) : Bounded 64 (2 ^ n) (y.on n a x) := ⟨by simp [Blend.on], fun z hz => by
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 hz; exact Nat.mod_lt _ (Nat.two_pow_pos n)⟩

theorem plane_spec {w : audit.Weights} {y : Blend} (hw : IsBlend p w y) (part : Usize) (h : part.val < 2) (x : Slice U64)
    (hx : places part.val ≤ x.val.length) (out : alloc.vec.Vec U64) (ho : out.val.length ≤ 2 ^ 20) :
    audit.Weights.plane w part x out ⦃ r => nats r.val = nats out.val ++ y.on 17 part.val (nats x.val) ⦄ := by
  have := usize_big
  have sv := sums_val
  unfold audit.Weights.plane audit.Weights.plane_loop
  refine spec_bind (on_spec hw part h x hx) fun v hv => ?_
  have lv : v.val.length = 64 := by rw [← nats_length, hv]; exact (on_bounded ..).1
  obtain ⟨m, hm⟩ := Refine.Mldsa.each_returns (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes).zeroize (fun _ => ⟨_, rfl⟩) v.val
  rw [← on_mod y (n := 17) (by norm_num), ← hv]
  refine spec_bind (index_loop _ (fun k (r : alloc.vec.Vec U64) => nats r.val = nats out.val ++ ((nats v.val).take k).map (· % 2 ^ 17))
    (fun r : alloc.vec.Vec U64 => nats r.val = nats out.val ++ (nats v.val).map (· % 2 ^ 17)) _ _ _ (by simp) (by simp) ?_ ?_) fun r hr => ?_
  · intro i it it' r hi nx hr
    have lr : r.val.length ≤ out.val.length + i.val := by rw [← nats_length, hr]; simp
    simp only [audit.Weights.plane_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, vget v i (by omega), lift]
    refine spec_bind (mask_spec _ (by simp)) fun m hm => ?_
    step as ⟨r', hr'⟩
    refine ⟨_, rfl, ?_⟩
    rw [hr', nats_append, hr, take_next (by simp; omega), List.map_append, List.append_assoc, nats_at, List.map_singleton, ← and_low (k := 17) hm]; rfl
  · intro it it' r nx hr
    simp only [audit.Weights.plane_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp; omega)] at hr⟩
  · simp only [_root_.alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize, hm, bind_tc_ok, spec_ok]
    exact hr

theorem all_planes {w : audit.Weights} {y : Blend} (hw : IsBlend p w y) (part : Usize) (h : part.val < 2) (x : Slice U64) {m : ℕ} (m8 : m ≤ 8)
    (hx : x.val.length = m * 2816) : audit.Weights.planes w part x ⦃ r =>
      nats r.val = (List.range m).flatMap fun c => y.on 17 part.val ((nats x.val).drop (2816 * c + 1280 * part.val)) ⦄ := by
  have := usize_big
  have sv := sums_val
  have both := Frazil.Proof.BOTH_val
  have pl : 1280 * part.val + places part.val ≤ 2816 := by unfold places; split <;> omega
  unfold audit.Weights.planes audit.Weights.planes_loop
  step as ⟨n8⟩
  step as ⟨k, hk⟩
  have hk : k.val = m := by rw [hk, both]; simp [hx]
  refine index_loop _ (fun g (r : alloc.vec.Vec U64) =>
    nats r.val = (List.range g).flatMap fun c => y.on 17 part.val ((nats x.val).drop (2816 * c + 1280 * part.val))) _ _ _ _ (by simp) rfl ?_ ?_
  · intro c it it' r hc nx hr
    have lr : r.val.length = 64 * c.val := by rw [← nats_length, hr, (chunk _ 64 _ fun _ _ => (on_bounded ..).1).1, List.length_range]
    simp only [audit.Weights.planes_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, Frazil.Proof.View.first_part]
    have : frazil.profile.BOTH.val * c.val ≤ Usize.max := by rw [both]; omega
    step as ⟨i, hi⟩
    step as ⟨i2, h2⟩
    rw [both] at hi
    step as ⟨i3, h3⟩
    step as ⟨s, hs, _⟩
    refine spec_bind (plane_spec hw part h s (by rw [hs, List.length_drop]; omega) r (by omega)) fun r' hr' => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hr', hr, List.range_succ, List.flatMap_append, List.flatMap_singleton, hs, show nats (x.val.drop i3.val) = (nats x.val).drop i3.val from List.map_drop,
      h3, hi, h2]
  · intro it it' r nx hr
    simp only [audit.Weights.planes_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hk ▸ hr⟩

end Refine.FrazilRobust.Proof.Values
