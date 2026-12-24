import Refine.Serac.Statement.Noise
import Refine.Serac.Proof.Profile
import Refine.Serac.Proof.Tests
import Refine.NunatakCores.Proof.View.Base
import Refine.MoulinCore.Proof.Gauss.DrawBase
import MoulinCores.Proof.Sampled.Exist
/-! # The claim on noise -/
noncomputable section
namespace Refine.Serac.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open serac.profile (Profile Kind)
open Common (Bytes)
open _root_.MoulinCores (Picked width smoothing stepSize deviation)
open _root_.MoulinCores.ChainRows
open Refine.Moulin.Draw (chainOf gaOf weightsOf)
open Moulin.Sampler (w weights)
variable {p : Profile}

@[step] theorem div_ceil128_spec (x y : U128) (hy : 0 < y.val) : core.num.U128.div_ceil x y ⦃ r => r.val = (x.val + y.val - 1) / y.val ⦄ := by
  exact Rust.roundUp_spec x y hy
theorem squares_step (m : ℕ) : squares (m + 1) 0 = squares m 0 + w (m + 1) ^ 2 := by rw [squares_succ, squares_last]
theorem squares_mono : Monotone (squares · 0) := monotone_nat_of_le_succ fun m => by simp only [squares_step]; omega
theorem w_le : ∀ i < 12, w (i + 1) < 2 ^ 31 ∧ ((List.range' 1 i).map w).sum + w (i + 1) < 2 ^ 31 := by decide +kernel
theorem square_spec (i : Usize) (hi : i.val < 12) : noise.square i ⦃ r => r.val = w (i.val + 1) ^ 2 ⦄ := by
  unfold noise.square
  have at' {a : Array U64 20#usize} (ha : nats a.val = (List.range' 1 20).map w) {x : U64} (hx : x = a.val[i.val]!) : x.val = w (i.val + 1) := by
    have := congrArg (·[i.val]!) ha
    rw [NunatakCores.Proof.nats_get _ (by simp; omega), getElem!_pos _ _ (by simp; omega), List.getElem_map, List.getElem_range'] at this
    rw [hx, getElem!_pos _ _ (by simp; omega), this]; congr 1; omega
  have := (w_le _ hi).1
  refine spec_bind Moulin.Draw.chain_spec fun a ha => spec_bind (Mldsa.read_spec a i (by simp; omega)) fun x hx => ?_
  step as ⟨y, hy⟩
  refine spec_bind Moulin.Draw.chain_spec fun a' ha' => spec_bind (Mldsa.read_spec a' i (by simp; omega)) fun x' hx' => ?_
  step as ⟨y', hy'⟩
  have e : y.val = w (i.val + 1) := by rw [hy, ← at' ha hx]; scalar_tac
  have e' : y'.val = w (i.val + 1) := by rw [hy', ← at' ha' hx']; scalar_tac
  have : y.val * y'.val < 2 ^ 31 * 2 ^ 31 := Nat.mul_lt_mul'' (by omega) (by omega)
  step as ⟨z, hz⟩
  rw [hz, e, e', sq]
/-- The rule on whole numbers. -/
def Least (n : ℕ) (d : ℕ × ℕ) : Prop := squares d.1 0 < n ∧ n ≤ squares (d.1 + 1) 0 ∧
  ∃ a, d.2 = a + 1 ∧ squares d.1 0 + a ^ 2 < n ∧ n ≤ squares d.1 0 + (a + 1) ^ 2
theorem noise_chain_spec (n : U128) (h0 : 0 < n.val) (h : n.val ≤ squares 12 0) : noise.chain n ⦃ g => Least n.val (chainOf g) ⦄ := by
  unfold noise.chain noise.chain_loop
  have s12 := values.2.2.2.2.2
  refine spec_bind (loop.spec_decr_nat (fun x => 12 - x.1.val) (fun x => x.2.val = squares x.1.val 0 ∧ x.2.val < n.val)
    (fun x => x.2.val = squares x.1.val 0 ∧ x.2.val < n.val ∧ n.val ≤ squares (x.1.val + 1) 0) _ _ ?_ ⟨rfl, h0⟩) ?_
  · rintro ⟨m, s⟩ ⟨h1, h2⟩
    dsimp only at h1 h2
    have hm : m.val < 12 := by
      by_contra c
      have : squares 12 0 ≤ squares m.val 0 := squares_mono (by omega)
      omega
    have hw := Nat.pow_le_pow_left (w_le _ hm).1.le 2
    have st := squares_step m.val
    unfold noise.chain_loop.body
    refine spec_bind (square_spec m hm) fun x hx => ?_
    step as ⟨y, hy⟩
    split
    · refine spec_bind (square_spec m hm) fun x' hx' => ?_
      step as ⟨y', hy'⟩
      step as ⟨m', hm'⟩
      rw [hm']
      scalar_tac
    · simp only [spec_ok]
      scalar_tac
  rintro ⟨m, s⟩ ⟨h1, h2, h3⟩
  dsimp only at h1 h2 h3 ⊢
  step as ⟨x, hx⟩
  step as ⟨y, hy⟩
  have lt : y.val.sqrt < 2 ^ 31 := Nat.sqrt_lt'.2 (by omega)
  simp only [core.num.U128.isqrt, bind_tc_ok, Std.lift]
  have e : (UScalar.cast .U64 (⟨BitVec.ofNat 128 y.val.sqrt⟩ : U128)).val = y.val.sqrt := by
    rw [UScalar.cast_val_eq]
    show (BitVec.ofNat 128 _).toNat % 2 ^ 64 = _
    rw [BitVec.toNat_ofNat]; omega
  generalize UScalar.cast .U64 (⟨BitVec.ofNat 128 y.val.sqrt⟩ : U128) = z at e
  step as ⟨v, hv⟩
  have a1 := Nat.sqrt_le' y.val
  have a2 : y.val < (y.val.sqrt + 1) ^ 2 := Nat.lt_succ_sqrt' y.val
  exact (spec_ok _).2 ⟨h1 ▸ h2, h3, y.val.sqrt, by rw [← e]; exact hv, by simp only [chainOf]; omega, by simp only [chainOf]; omega⟩
theorem Least.picked {F h : ℕ} {W : ℝ} {d : ℕ × ℕ} (h0 : 0 < h) (hW : W = √(F / (100 * h))) (hd : Least ((F + 17424 * h - 1) / (17424 * h)) d) :
    Picked W d := by
  have key (n : ℕ) : (F / (100 * h) : ℝ) ≤ 13.2 ^ 2 * n ↔ (F + 17424 * h - 1) / (17424 * h) ≤ n := by
    rw [div_le_iff₀ (by positivity), show (13.2 : ℝ) ^ 2 * n * (100 * h) = (17424 * h * n : ℕ) by push_cast; ring, Nat.cast_le,
      ← Nat.lt_succ_iff (m := _ / _), Nat.div_lt_iff_lt_mul (by omega)]
    have : 0 < 17424 * h := by omega
    generalize 17424 * h = U at *
    rw [Nat.succ_mul, Nat.mul_comm n]
    omega
  obtain ⟨m, _⟩ := d
  obtain ⟨h1, h2, a, rfl, h3, h4⟩ := hd
  refine picked_of hW m a (not_le.1 fun c => h1.not_ge ((key _).1 c)) ((key _).2 h2) ?_ (not_le.1 fun c => h3.not_ge ((key _).1 ?_))
  · exact_mod_cast (key _).2 h4
  · exact_mod_cast c
theorem Least.range {n k : ℕ} {d : ℕ × ℕ} (hd : Least n d) (h1 : 1 < n) (h : n ≤ squares (k + 1) 0) : 1 ≤ d.1 ∧ d.1 ≤ k := by
  refine ⟨Nat.pos_of_ne_zero fun e => ?_, not_lt.1 fun c => ?_⟩
  · have := hd.2.1; rw [e, zero_add, squares_one] at this; omega
  · have : squares (k + 1) 0 ≤ squares d.1 0 := squares_mono c
    have := hd.1; omega

@[step] theorem noise_new_spec (_ : Words64) (h : Row p) : noise.Noise.new p ⦃ x => IsNoise x p ⦄ := by
  unfold noise.Noise.new
  have hs := h.sizes
  simp only [T, f] at hs
  obtain ⟨-, -, s4, -, -, s12⟩ := values
  step as ⟨g, hg⟩
  step as ⟨g1, hg1⟩
  have hg1 : g1.val = g.val := by rw [hg1]; scalar_tac
  step as ⟨u, hu⟩
  step as ⟨k, hk⟩
  have hk : k.val = p.scale.val := by rw [hk]; scalar_tac
  step as ⟨q', hq⟩
  have hq : q'.val = 8380417 := by rw [hq]; simp [mldsa.ring.Q]
  have : k.val * q'.val ≤ 480 * 8380417 := by rw [hq]; omega
  step as ⟨s, hs'⟩
  step as ⟨i4, h4⟩
  have b5 : 170 * (384 * 8380417) * (384 * 8380417) ≤ i4.val * s.val ∧ i4.val * s.val ≤ 170 * (480 * 8380417) * (480 * 8380417) :=
    ⟨Nat.mul_le_mul (by rw [h4, hs', hq]; omega) (by rw [hs', hq]; omega), Nat.mul_le_mul (by omega) (by omega)⟩
  step as ⟨i5, h5⟩
  step as ⟨i6, h6⟩
  step as ⟨i7, h7⟩
  step as ⟨i8, h8⟩
  have h8 : i8.val = 3200 * 1183 * 1183 * 2 ^ 34 := by rw [h8, h7, h6]; simp [U128.size, U128.numBits, Nat.shiftLeft_eq]
  step as ⟨F, hF⟩
  step as ⟨n, hn⟩
  have n1 : 1 < n.val ∧ n.val ≤ squares 12 0 := by
    rw [hn, s12, Nat.lt_div_iff_mul_lt (by omega), Nat.div_le_iff_le_mul_add_pred (by omega)]; omega
  refine spec_bind (noise_chain_spec n (by omega) n1.2) fun c hc => ?_
  step as ⟨i10, h10⟩
  step as ⟨i11, h11⟩
  step as ⟨n', hn'⟩
  have n2 : 1 < n'.val ∧ n'.val ≤ squares 4 0 := by
    rw [hn', s4, Nat.lt_div_iff_mul_lt (by omega), Nat.div_le_iff_le_mul_add_pred (by omega)]; omega
  refine spec_bind (noise_chain_spec n' (by omega) (by omega)) fun c' hc' => (spec_ok _).2 ⟨?_, ?_, hc.range n1.1 n1.2, hc'.range n2.1 n2.2⟩
  · refine Least.picked (F := F.val) (h := g.val) (by omega) ?_ (by rwa [hn, hu, hg1] at hc)
    have : (g.val : ℝ) ≠ 0 := by exact_mod_cast (by omega : g.val ≠ 0)
    rw [first_eq, ← hg, hF, h5, h4, hs', hk, hq, h8, smoothing, stepSize]
    congr 1
    push_cast
    field_simp
    norm_num
    ring
  · refine Least.picked (F := i11.val) (h := g.val) (by omega) ?_ (by rwa [hn', hu, hg1] at hc')
    have : (g.val : ℝ) ≠ 0 := by exact_mod_cast (by omega : g.val ≠ 0)
    rw [second_eq, ← hg, h11, h10]
    congr 1
    push_cast
    field_simp
    norm_num
theorem picked_inj {W : ℝ} {d d' : ℕ × ℕ} (h : Picked W d) (h' : Picked W d') : d = d' := by
  have mono {m m' : ℕ} (e : width (m, 0) < width (m' + 1, 0)) : m ≤ m' := not_lt.1 fun c => e.not_ge (by
    rw [width_eq, width_eq]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (squares_mono c)) (by positivity)))
  have e : d.1 = d'.1 := le_antisymm (mono (h.1.trans_le h'.2.1)) (mono (h'.1.trans_le h.2.1))
  exact Prod.ext e (h.2.2.unique (e ▸ h'.2.2))
theorem noise_inj {x x' : noise.Noise} (h : IsNoise x p) (h' : IsNoise x' p) : x = x' := by
  have inj {g g' : moulin_core.gauss.widths.Gaussian} (e : chainOf g = chainOf g') : g = g' := by
    cases g; cases g'; simp only [chainOf, Prod.mk.injEq] at e; congr 1 <;> scalar_tac
  have e0 := inj (picked_inj h.1 h'.1)
  have e1 := inj (picked_inj h.2.1 h'.2.1)
  obtain ⟨a⟩ := x
  obtain ⟨b⟩ := x'
  refine congrArg _ ((Array.eq_iff a b).2 (List.ext_getElem (by simp) fun i hi _ => ?_))
  have : i < 2 := by simpa using hi
  interval_cases i
  exacts [e0, e1]
theorem weights_le {W : ℝ} {d : ℕ × ℕ} (h : Picked W d) (hd : d.1 ≤ 11) : (weights d.1 d.2).sum * 155 < 2 ^ 39 := by
  have a := (Picked.le h).1
  have b := (w_le d.1 (by omega)).2
  have : (weights d.1 d.2).sum = ((List.range' 1 d.1).map w).sum + d.2 := by unfold weights; split <;> simp [*]
  omega

variable [X : serac.Ext]
theorem streams_spec (seed : Array U8 64#usize) (i : U64) (hi : i.val ≤ 4) :
    noise.streams seed i ⦃ r => Moulin.Draw.Unread r fun j => noiseTape (bytes seed.val) (i.val + j) ⦄ := by
  have one (k : U64) : moulin_core.hash.seeded seed.to_slice (Std.Array.empty U8).to_slice k ⦃ s =>
      s.sponge.place = 136 ∧ s.sponge.out = noiseTape (bytes seed.val) k.val ⦄ := by
    rw [moulin_core.hash.seeded]
    refine (spec_ok _).2 ⟨rfl, ?_⟩
    have : moulin_core.hash.labelled (Rust.toStr "core/seed") = text "moulin-core/seed" := by
      rw [moulin_core.hash.labelled, moulin_core.hash.spelled]
      erw [toStr_text (s := "core/seed") (by unfold Label; decide +kernel)]
      decide +kernel
    rw [this, Array.val_to_slice, Array.val_to_slice]; simp [moulin_core.hash.opened, noiseTape, Std.Array.empty, bytes]
  unfold noise.streams
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (one i) fun s0 h0 => ?_
  step as ⟨i1, e1⟩
  refine spec_bind (one i1) fun s1 h1 => ?_
  step as ⟨i2, e2⟩
  refine spec_bind (one i2) fun s2 h2 => ?_
  step as ⟨i3, e3⟩
  refine spec_bind (one i3) fun s3 h3 => (spec_ok _).2 fun j hj => ?_
  have : j < 4 := by simpa using hj
  rw [e1] at h1; rw [e2] at h2; rw [e3] at h3
  interval_cases j
  exacts [h0, h1, h2, h3]
omit X in
theorem val_cast (r : U32) (z : ℤ) (h : (r.val : ℤ) = z % q) : r.val = (z : Fq).val := by
  have := ZMod.val_intCast (n := q) z
  omega
theorem noise_draw_spec (W : Words64) (x : noise.Noise) (seed : Array U8 64#usize) (a : Slice U32) (y low : alloc.vec.Vec U32) (_ : Row p)
    (hx : IsNoise x p) (ha : 1280 ≤ a.val.length) (hb : ∀ v ∈ a.val, v.val < 2 ^ 17) (hy : y.val.length < 2 ^ 59) (hl : low.val.length < 2 ^ 59) :
    noise.Noise.draw x seed a y low ⦃ y' low' => nats y'.val = nats y.val ++ noiseY (chains x) (bytes seed.val) (nats a.val) ∧
      nats low'.val = nats low.val ++ noiseLow (chains x) (bytes seed.val) ⦄ := by
  unfold noise.Noise.draw noise.Noise.draw_loop0 noise.Noise.draw_loop1
  have w1 := weights_le hx.1 hx.2.2.1.2
  have w2 := weights_le hx.2.1 (hx.2.2.2.2.trans (by omega))
  have m : Usize.max = 2 ^ 64 - 1 := by simp [Usize.max, Usize.numBits, show System.Platform.numBits = 64 from W]
  refine spec_bind (streams_spec seed 0#u64 (by simp)) fun s0 h0 => ?_
  step as ⟨g0, e0⟩
  have e0 : chainOf g0 = (chains x).first := by rw [e0]; rfl
  refine spec_bind (Moulin.Draw.sample_spec s0 g0 _ h0 ((congrArg Prod.fst e0).trans_le (hx.2.2.1.2.trans (by omega)))
    (by rw [← e0] at w1; exact w1.trans (by norm_num))) fun u hu => ?_
  refine spec_bind (streams_spec seed 4#u64 (by simp)) fun s1 h1 => ?_
  step as ⟨g1, e1⟩
  have e1 : chainOf g1 = (chains x).second := by rw [e1]; rfl
  refine spec_bind (Moulin.Draw.sample_spec s1 g1 _ h1 ((congrArg Prod.fst e1).trans_le (hx.2.2.2.2.trans (by omega)))
    (by rw [← e1] at w2; exact w2.trans (by norm_num))) fun v hv => ?_
  have hu : ints (show alloc.vec.Vec I64 from u).val = (List.range 1280).map (drawn (bytes seed.val) 0 (chains x).first) := by
    rw [hu, nonce_val, ← e0]; rfl
  have hv : ints (show alloc.vec.Vec I64 from v).val = (List.range 1536).map (drawn (bytes seed.val) 4 (chains x).second) := by
    rw [hv, core_val, ← e1]; rfl
  have at' {z : alloc.vec.Vec I64} {n : ℕ} {g : ℕ → ℤ} (e : ints z.val = (List.range n).map g) {l : ℕ} (hl : l < n) :
      ∃ h : l < z.val.length, z.val[l].val = g l := by
    have len : z.val.length = n := by simpa [ints] using congrArg List.length e
    exact ⟨by omega, by simpa [ints, len, hl] using congrArg (·[l]?) e⟩
  refine spec_bind (index_loop (post := fun r => nats r.val = nats y.val ++ noiseY (chains x) (bytes seed.val) (nats a.val)) _
    (fun k (r : alloc.vec.Vec U32) => nats r.val = nats y.val ++ (noiseY (chains x) (bytes seed.val) (nats a.val)).take k) _ _ _
    (by simp) (by simp) ?_ ?_) fun y' hy' => ?_
  · intro l it it' r hl e I
    rw [nonce_val] at hl
    have len : r.val.length = y.val.length + l.val := by have := congrArg List.length I; simp [noiseY] at this; omega
    obtain ⟨ul, uv⟩ := at' hu hl
    simp only [noise.Noise.draw_loop0.body, e, bind_tc_ok, moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref]
    refine spec_bind NunatakCores.Proof.castQ fun i hi => ?_
    step as ⟨c, hc⟩
    refine spec_bind (NunatakCores.Proof.cast32 c) fun c' hc' => ?_
    have cb : c.val < 2 ^ 17 := hb _ (hc ▸ List.getElem_mem _)
    have db : |drawn (bytes seed.val) 0 (chains x).first l.val| < 2 ^ 39 := (Moulin.Draw.gaOf_le ..).trans_lt (by exact_mod_cast w1)
    simp only [Std.lift, bind_tc_ok]
    step as ⟨d, hd⟩
    step as ⟨o, ho⟩
    have ho : o.val = 65536 := by rw [ho]; simp [I64.size, I64.numBits]; decide
    have hd : d.val = drawn (bytes seed.val) 0 (chains x).first l.val := by rw [hd]; exact uv
    rw [← hd, abs_lt] at db
    have f1 := wmul64 i c' (by rw [hi, hc', abs_lt]; omega)
    have f2 := wadd64 _ d (by rw [f1, hi, hc', abs_lt]; omega)
    have f3 := wadd64 _ o (by rw [f2, f1, hi, hc', abs_lt]; omega)
    rw [f2, f1, hi, hc', ho] at f3
    step as ⟨z, hz⟩
    rw [f3, Int.shiftRight_eq_div_pow] at hz
    refine spec_bind (Mldsa.reduce_signed_spec z (by omega)) fun r' hr' => ?_
    step as ⟨r2, hr2⟩
    refine ⟨_, rfl, ?_⟩
    rw [hr2, nats_append, I, List.take_add_one, List.append_assoc, noiseY, List.getElem?_map, List.getElem?_range hl]
    simp only [nats, List.map_cons, List.map_nil, Option.map_some, Option.toList_some]
    rw [val_cast r' _ hr', hz, hd, show (List.map UScalar.val a.val)[l.val]! = c.val by rw [hc]; exact NunatakCores.Proof.nats_get _ _]
    rfl
  · intro it it' r e I
    simp only [noise.Noise.draw_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [I, nonce_val, List.take_of_length_le (by simp [noiseY])]⟩
  refine spec_bind (index_loop (post := fun r => nats r.val = nats low.val ++ noiseLow (chains x) (bytes seed.val)) _
    (fun k (r : alloc.vec.Vec U32) => nats r.val = nats low.val ++ (noiseLow (chains x) (bytes seed.val)).take k) _ _ _
    (by simp) (by simp) ?_ ?_) fun low' hl' => (spec_ok _).2 ⟨hy', hl'⟩
  · intro l it it' r hl e I
    rw [core_val] at hl
    have len : r.val.length = low.val.length + l.val := by have := congrArg List.length I; simp [noiseLow] at this; omega
    obtain ⟨ul, uv⟩ := at' hv hl
    simp only [noise.Noise.draw_loop1.body, e, bind_tc_ok, moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref]
    have db : |drawn (bytes seed.val) 4 (chains x).second l.val| < 2 ^ 39 := (Moulin.Draw.gaOf_le ..).trans_lt (by exact_mod_cast w2)
    step as ⟨d, hd⟩
    have hd : d.val = drawn (bytes seed.val) 4 (chains x).second l.val := by rw [hd]; exact uv
    rw [← hd, abs_lt] at db
    refine spec_bind (Mldsa.reduce_signed_spec d (by omega)) fun r' hr' => ?_
    step as ⟨r2, hr2⟩
    refine ⟨_, rfl, ?_⟩
    rw [hr2, nats_append, I, List.take_add_one, List.append_assoc, noiseLow, List.getElem?_map, List.getElem?_range hl]
    simp only [nats, List.map_cons, List.map_nil, Option.map_some, Option.toList_some]
    rw [val_cast r' _ hr', hd]
  · intro it it' r e I
    simp only [noise.Noise.draw_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [I, core_val, List.take_of_length_le (by simp [noiseLow])]⟩

theorem noises_holds : Noises := fun W _ h => ⟨noise_new_spec W h, fun _ _ => noise_inj, fun x seed a y low => noise_draw_spec W x seed a y low h⟩

end Refine.Serac.Proof
