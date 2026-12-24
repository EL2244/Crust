import Refine.GlazeLasting.Proof.Session.Project
import Refine.GlazeLasting.Proof.Session.Fields
/-! # The padded samples of Upload -/
noncomputable section
namespace Refine.GlazeLasting.Session
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical
open Glaze (Runs Words64)
open Refine.MoulinUnaided (secret_new secret_deref)
open MoulinUnaided.Engine (set_loop)
open MoulinUnaided.Wire (Holding pack formOf)
open MoulinUnaided.Ring (big wrap wrap_eq)
open GlazeLasting.Ring (each)
open Draws (chain)

theorem runs_last {α β γ : Type} {x : Result α} {s : Option β} {Q : α → β → Prop} {f : α → Result γ} {R : γ → β → Prop}
    (h : Runs x s Q) (h' : ∀ a, ∀ y ∈ s, Q a y → f a ⦃ r => R r y ⦄) : Runs (x >>= f) s R := by
  simpa using Runs.map (g := id) h h'
theorem bmod64 {x : ℤ} (h : |x| < 2 ^ 62) : Int.bmod x (2 ^ 64) = x := by
  rw [abs_lt] at h; exact Int.bmod_eq_of_le (by omega) (by omega)
theorem wrap_sub (x y : I64) (h : |x.val - y.val| < 2 ^ 62) : (core.num.I64.wrapping_sub x y).val = x.val - y.val := by
  simp only [core.num.I64.wrapping_sub_val_eq, IScalar.size, IScalarTy.numBits]; exact bmod64 h
theorem set_get {α : Type} [Inhabited α] {l : List α} {i j : ℕ} (x : α) (hi : i < l.length) : (l.set i x)[j]! = if j = i then x else l[j]! := by
  split
  · next c => simp [c, hi]
  · next c => simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)]
/-- One coefficient: its phase and its top 75 bits. -/
theorem one_sample {sa nz : moulin_mpc.ring.int192.I192} {A : ℕ} {N : ℤ} (ha : big sa = A) (hA : A < 2 ^ 132) (hn : big nz = N) (hN : |N| < 2 ^ 59)
    {β} {k : U64 → U64 → I64 → I64 → Result β} {post} (next : ∀ a c f g,
      (core.num.I64.wrapping_sub g (core.num.I64.wrapping_sub (UScalar.hcast .I64 (a &&& c)) f)).val = N - (A % 2 ^ 57 - 2 ^ 56) → k a c f g ⦃ post ⦄) :
    (do let i4 ← Array.index_usize sa 0#usize
        let i5 ← 1#u64 <<< params.CUT
        let i6 ← i5 - 1#u64
        let i9 ← params.CUT - 1#u32
        let i10 ← 1#i64 <<< i9
        let i12 ← moulin_mpc.ring.int192.I192.low_i64 nz
        k i4 i6 i10 i12) ⦃ post ⦄ := by
  have := cut_val
  step as ⟨a, e⟩
  have ea : (a.val : ℤ) = A % 2 ^ 64 := by rw [← ha, ← MoulinUnaided.Ring.big_word, e, getElem!_pos sa.val 0 (by scalar_tac)]
  step as ⟨b, hb⟩
  have hb : b.val = 2 ^ 57 := by rw [hb, cut_val]; simp [U64.size, U64.numBits]
  step as ⟨c, hc⟩; step as ⟨d, hd⟩; step as ⟨f, hf⟩
  have hf : f.val = 2 ^ 56 := by rw [hf, show d.val = 56 by omega]; simp only [I64.size, I64.numBits, IScalarTy.numBits]; decide +kernel
  have low : (a &&& c).val = A % 2 ^ 57 := by rw [UScalar.val_and, show c.val = 2 ^ 57 - 1 by omega, Nat.and_two_pow_sub_one_eq_mod]; omega
  have cast : (UScalar.hcast .I64 (a &&& c)).val = A % 2 ^ 57 := by
    rw [UScalar.hcast_val_eq, low]; exact (bmod64 (by rw [abs_lt]; omega)).trans (by simp)
  have r := wrap_sub (UScalar.hcast .I64 (a &&& c)) f (by rw [abs_lt]; omega)
  rw [abs_lt] at hN
  refine spec_bind (MoulinUnaided.Ring.low_i64_spec nz) fun g hg => ?_
  rw [hn, bmod64 (by rw [abs_lt]; omega)] at hg
  exact next _ _ _ _ (by rw [wrap_sub _ _ (by rw [abs_lt]; omega)]; omega)

variable [X : glaze_lasting.Ext] [Arith.Laws]
theorem noise_loop {padded : alloc.vec.Vec zq.Zq} {noise : alloc.vec.Vec _} {D : List ZQ} {N : List ℤ} (j : Usize) (ph : alloc.vec.Vec I64) (sent : alloc.vec.Vec U128)
    (hd : AreZ padded.val D) (hn : noise.val.map big = N) (ln : N.length = 256) (sn : ∀ x ∈ N, |x| < 2 ^ 59) (hj : 256 * j.val + 256 ≤ D.length) (few : D.length ≤ 16384)
    (l1 : ph.val.length = D.length) (l2 : sent.val.length = D.length) :
    session.Session.sample_loop1_loop0 ⟨0#usize, params.DEGREE⟩ ph padded sent j noise ⦃ r => r.1.val.length = D.length ∧ r.2.val.length = D.length ∧
      ∀ k, if k / 256 = j.val then let A := (D[k]! + (N[k % 256]! : ZQ)).val
        r.1.val[k]!.val = N[k % 256]! - (A % 2 ^ 57 - 2 ^ 56) ∧ r.2.val[k]!.val = A / 2 ^ 57 else r.1.val[k]! = ph.val[k]! ∧ r.2.val[k]! = sent.val[k]! ⦄ := by
  have := degree_val; have := big_size; have := cut_val; have ld := hd.length
  have l3 : noise.val.length = 256 := by simpa [← hn] using ln
  unfold session.Session.sample_loop1_loop0
  refine index_loop _ (fun i (r : alloc.vec.Vec I64 × alloc.vec.Vec U128) => r.1.val.length = D.length ∧ r.2.val.length = D.length ∧
      ∀ k, if k / 256 = j.val ∧ k % 256 < i then let A := (D[k]! + (N[k % 256]! : ZQ)).val
        r.1.val[k]!.val = N[k % 256]! - (A % 2 ^ 57 - 2 ^ 56) ∧ r.2.val[k]!.val = A / 2 ^ 57 else r.1.val[k]! = ph.val[k]! ∧ r.2.val[k]! = sent.val[k]!)
    _ _ _ _ (by simp) ⟨l1, l2, by simp⟩ ?_ ?_
  · rintro i it it' ⟨p, u⟩ hi e ⟨h1, h2, h3⟩
    have hi : i.val < 256 := by omega
    dsimp only at h1 h2 h3
    simp only [session.Session.sample_loop1_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, secret_deref, secret_mut, lift]
    step as ⟨a, ha⟩
    rw [degree_val] at ha
    step as ⟨k, hk⟩; step as ⟨z, hz⟩; step as ⟨x, hx⟩
    have ex : big x = N[i.val]! := by rw [hx]; exact get_of_map hn _
    have sx := sn N[i.val]! (by rw [getElem!_pos N _ (by omega)]; exact List.getElem_mem _)
    refine spec_bind (Arith.Laws.from_big x) fun y hy => spec_bind (Arith.Laws.add (hz ▸ hd.get (by omega)) hy) fun t ht => spec_bind (Arith.Laws.value ht) fun sa hsa => ?_
    rw [ex] at hsa
    have lt : (D[k.val]! + (N[i.val]! : ZQ)).val < 2 ^ 132 := (val_lt _).trans (by norm_num [Q])
    have same : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) noise i = ok x := by rw [MoulinUnaided.Wire.vec_at noise (by omega), hx, getElem!_pos noise.val i.val (by omega)]
    rw [alloc.vec.Vec.index_slice_index] at same
    simp only [same, bind_tc_ok]
    refine one_sample hsa lt ex sx fun _ _ _ _ hq => ?_
    generalize core.num.I64.wrapping_sub _ _ = q at hq ⊢
    step as ⟨a', ha'⟩
    rw [degree_val] at ha'
    step as ⟨k', hk'⟩
    obtain rfl : k' = k := by scalar_tac
    step as ⟨_, back, _, hback⟩
    refine spec_bind (MoulinUnaided.Ring.shr_spec sa _ (by omega)) fun hi' hhi => spec_bind (MoulinUnaided.Ring.low_i128_spec hi') fun lo hlo => ?_
    rw [hhi, hsa, cut_val, bmod_small (by rw [abs_lt]; omega)] at hlo
    step as ⟨a'', ha''⟩
    rw [degree_val] at ha''
    step as ⟨k'', hk''⟩
    obtain rfl : k'' = k' := by scalar_tac
    step as ⟨_, back', _, hback'⟩
    have c := hcast128 lo
    refine ⟨_, rfl, by simp [hback, h1], by simp [hback', h2], fun m => ?_⟩
    simp only [hback, hback', alloc.vec.Vec.set_val_eq, set_get _ (show k''.val < p.val.length by omega), set_get _ (show k''.val < u.val.length by omega)]
    by_cases c : m = k''.val
    · rw [if_pos (by omega), if_pos c, if_pos c, show m % 256 = i.val by omega, c]; exact ⟨hq, by omega⟩
    · have := h3 m
      rw [if_neg c, if_neg c]
      simpa only [show (m / 256 = j.val ∧ m % 256 < i.val + 1) ↔ (m / 256 = j.val ∧ m % 256 < i.val) by omega] using this
  · rintro it it' ⟨p, u⟩ e ⟨h1, h2, h3⟩
    simp only [session.Session.sample_loop1_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, h1, h2, fun k => ?_⟩
    have := h3 k
    simpa only [show (k / 256 = j.val ∧ k % 256 < params.DEGREE.val) ↔ (k / 256 = j.val) by omega] using this

variable [Streams.Wide]
theorem samples_loop {padded : alloc.vec.Vec zq.Zq} {D : List ZQ} {d key} (c : Usize) (ph : alloc.vec.Vec I64) (sent : alloc.vec.Vec U128) (hd : AreZ padded.val D)
    (hk : DrawsIs d key) (hc : D.length = 256 * c.val) (few : D.length ≤ 16384) (l1 : ph.val.length = D.length) (l2 : sent.val.length = D.length) :
    let nz j i := (chain key "nz" j 18 (185 * 2 ^ 42) 256)[i]!
    let sa j i : ℕ := (D[256 * j + i]! + ((nz j i : ℤ) : ZQ)).val
    session.Session.sample_loop1 ⟨0#usize, c⟩ ph d padded sent ⦃ r => r.1.val.map (·.val) = each D.length (fun j i => nz j i - (sa j i % 2 ^ 57 - 2 ^ 56)) ∧
      nats r.2.val = each D.length (fun j i => sa j i / 2 ^ 57) ∧ ∀ x ∈ r.1.val, |x.val| < 2 ^ 60 ⦄ := by
  intro nz sa
  have := degree_val
  unfold session.Session.sample_loop1
  refine index_loop _ (fun n (r : alloc.vec.Vec I64 × alloc.vec.Vec U128) => r.1.val.length = D.length ∧ r.2.val.length = D.length ∧
    ∀ k < 256 * n, r.1.val[k]!.val = nz (k / 256) (k % 256) - (sa (k / 256) (k % 256) % 2 ^ 57 - 2 ^ 56) ∧ r.2.val[k]!.val = sa (k / 256) (k % 256) / 2 ^ 57 ∧
      |nz (k / 256) (k % 256)| < 2 ^ 59) _ _ _ _ (by simp) ⟨l1, l2, by simp⟩ ?_ ?_
  · rintro j it it' ⟨p, u⟩ hj e ⟨h1, h2, h3⟩
    simp only [session.Session.sample_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind noise_spec fun ch hch => spec_bind (Streams.Wide.chain (n := 18) (last := 185 * 2 ^ 42) j _ hk (spells _ (by simp))
      ⟨hch.1, by simpa using hch.2, by omega, by norm_num⟩ (by omega)) fun noise ⟨hn, sn⟩ => ?_
    rw [degree_val] at hn
    have sN : ∀ x ∈ chain key "nz" j.val 18 (185 * 2 ^ 42) 256, |x| < 2 ^ 59 := fun x hx => by
      rw [← hn] at hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact (sn y hy).trans_lt chain_sizes.1
    refine spec_bind (noise_loop j p u hd hn (chain_length ..) sN (by omega) few h1 h2) fun ⟨p', u'⟩ ⟨g1, g2, g3⟩ => (spec_ok _).2 ⟨_, rfl, g1, g2, fun k hk => ?_⟩
    have := g3 k
    split at this
    · next q =>
      simp only [sa, nz, q, show 256 * j.val + k % 256 = k by omega]
      exact ⟨this.1, this.2, sN _ (by rw [getElem!_pos _ _ (by rw [chain_length]; omega)]; exact List.getElem_mem _)⟩
    · rw [this.1, this.2]; exact h3 k (by omega)
  · rintro it it' ⟨p, u⟩ e ⟨h1, h2, h3⟩
    simp only [session.Session.sample_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    rw [← hc] at h3
    refine (spec_ok _).2 ⟨_, rfl, map_of_get (f := fun x : I64 => x.val) h1 fun k hk => (h3 k hk).1, map_of_get (f := UScalar.val) h2 fun k hk => (h3 k hk).2.1, fun x hx => ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨a, -, b⟩ := h3 k (h1 ▸ hk)
    rw [getElem!_pos p.val k hk] at a; rw [abs_lt] at b ⊢; dsimp only; omega

omit [Arith.Laws] in
theorem pad_one {p π t l v} (hp : PairsIs p π) (hl : Spells t l) (a : Std.Array U8 64#usize) (x : Slice zq.Zq) (hx : AreZ x.val v) (few : v.length ≤ 2 ^ 24) :
    Runs (p.add_zero_q t (Array.make 1#usize [a.to_slice]).to_slice x) (π.padQ l [bytes a.val] v) fun r y => AreZ r.val y ∧ y.length = v.length := by
  simpa [parts] using Streams.Wide.add_zero_q (Array.make 1#usize [a.to_slice]).to_slice x hp hl (by simp [Parts]) hx few
variable (w : Words64) {R : Ring.Fns} [Ring.Laws R] [Ring.Slots] [Store.Laws] {s : session.Session} {L l π A W d key}
include w
theorem sample_spec (hl : IsLoaded L l) (hp : PairsIs s.pairs π) (fp : (planOf s.plan).Fits) (hv : IsVectors s.vectors 32 A) (lA : 256 * A.length = (planOf s.plan).n)
    (hw : AreZ s.weights.val W) (lW : W.length = π.set.length) (lph : s.phase.val.length = (planOf s.plan).n) (hk : DrawsIs d key) :
    let n := (planOf s.plan).n
    let keyed := (R.backward (R.inner 32 A (l.hat.take 8192))).map (· * W[π.place]!)
    Runs (s.sample L d) (π.padQ "glaze-lasting/sample" [bytes s.sid.val] keyed) fun r padded =>
      let nz j i := (chain key "nz" j 18 (185 * 2 ^ 42) 256)[i]!
      let sa j i : ℕ := (padded[256 * j + i]! + ((nz j i : ℤ) : ZQ)).val
      let phase := each n fun j i => nz j i - (sa j i % 2 ^ 57 - 2 ^ 56)
      bytes r.1.val = pack 75 (each n fun j i => sa j i / 2 ^ 57) ∧ ∃ K ph sl, r.2 = { s with keyed := K, phase := ph, slots := sl } ∧ AreZ K.val keyed ∧
        keyed.length = n ∧ ph.val.map (·.val) = phase ∧ (∀ x ∈ phase, |x| < 2 ^ 60) ∧ Holding sl.val (Ring.slotsOf (phase.map Int.cast)) := by
  intro n keyed
  have q := PairsIs.at hp; have pl := hp.2.2.2.2.1; have lw := hw.length; have lh := hl.hat.1.length; have lH := hl.hat.2
  have en : s.plan.opened.len.val = n := by simp [n, planOf, Plan.n]
  have few : n ≤ 16384 := fp.2.2.1
  have := degree_val; have := big_size; have wd := wide_of w; unfold MoulinUnaided.Wire.Wide at wd
  unfold session.Session.sample
  simp only [secret_deref, secret_mut, secret_new, lift, bind_tc_ok, Std.uncurry_apply_pair]
  refine Runs.step ?_; step as ⟨c, hc⟩
  have hc : IsZ c W[π.place]! := by rw [hc, ← q.2.1]; exact hw.get _
  refine Runs.step (spec_mono (Store.Laws.form hl) ?_)
  rintro _ rfl
  refine Runs.step (spec_mono keyed_spec fun k hk8 => Runs.step ?_)
  step as ⟨x, hx1, hx2⟩
  refine Runs.step (spec_mono (Ring.Laws.inner _ _ _ x (l.hat.take 8192) hv (by simpa [hx1, hk8, List.slice] using hl.hat.1.take _) (by simp [lH])) fun y ⟨hy, ly⟩ => ?_)
  have lY := hy.length
  simp only [alloc.vec.Vec.deref_mut, Std.uncurry_apply_pair]
  refine Runs.step (spec_mono (Ring.Laws.backward y.slice _ hy (by rw [← lY, ly]; simp) (by omega)) fun z ⟨hz, lz⟩ => ?_)
  have lZ := hz.length
  have lz : z.val.length = n := by simp only [Slice.length] at lz; omega
  have lK : keyed.length = n := by simp [keyed, ← lZ, lz]
  unfold session.Session.sample_loop0
  refine Runs.step (spec_mono (P₀ := fun K : alloc.vec.Vec zq.Zq => AreZ K.val keyed) (set_loop (fun v : alloc.vec.Vec zq.Zq => v.val) (fun i x => IsZ x keyed[i]!) (fun _ => True) _ _ _
    (by simpa [en] using lz.symm) trivial ?_ ?_) fun K hK => ?_)
  · intro i it it' t hi e _ len same
    rw [en] at hi len
    simp only [session.Session.sample_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, secret_deref, secret_mut]
    step as ⟨a, ha⟩
    have := hz.get! (i := i.val) (by omega)
    rw [show z.val[i.val]! = a by rw [ha, ← getElem!_pos t.val i.val (by omega), same]; simp] at this
    refine spec_bind (Arith.Laws.mul this hc) fun b hb => ?_
    step as ⟨_, back, _, hback⟩
    exact ⟨_, b, rfl, by simp [hback], hb.congr (by simp [keyed, show i.val < (R.backward (R.inner 32 A (l.hat.take 8192))).length by omega])⟩
  · intro it it' t e _ len all
    rw [en] at len all
    simp only [session.Session.sample_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, .of_get (by omega) fun i hi => all i (by omega)⟩
  refine Runs.step (spec_mono (to_vec_val _ (fun _ => rfl) _) fun v hv => Runs.step (spec_mono (alloc.vec.from_elem_spec _ _ _ rfl) fun sent ⟨hs, _⟩ => ?_))
  refine runs_last (pad_one hp (spells _ (by simp)) s.sid v.slice (v := keyed) (by rw [show v.slice.val = K.val from hv.trans (deref_val K)]; exact hK) (by omega)) fun pd D _ ⟨hD, lD⟩ => ?_
  step as ⟨cnt, hcnt⟩
  have dv : 256 ∣ n := fp.2.1
  refine spec_bind (samples_loop (D := D) cnt _ sent (by simpa using hD) hk (by rw [en, degree_val] at hcnt; omega) (by omega) (by omega) (by rw [hs, List.length_replicate]; omega)) fun ⟨ph, st⟩ ⟨g1, g2, g3⟩ => ?_
  rw [lD, lK] at g1 g2
  dsimp only at g1 g2 g3
  have l1 : ph.val.length = n := by simpa [Ring.each_length] using congrArg List.length g1
  have l2 : st.val.length = n := by simpa [Ring.each_length, nats] using congrArg List.length g2
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (Ring.Slots.slots _ (by simpa [l1] using dv)) fun sl hsl => ?_
  simp only [ct.open_slice, bind_tc_ok]
  refine spec_bind (samples_spec _) fun v8 h8 => ?_
  have ⟨f1, f2, f3⟩ : v8.count.val = n ∧ v8.bits.val = 75 ∧ v8.modulus.val = 0 := by simpa [formOf] using h8
  refine spec_bind (MoulinUnaided.Wire.write_wide (by simp [MoulinUnaided.Wire.Form.Fine, h8, wd]; omega) (by omega) _ (by simp [l2, f1]) ?_
    (by simp [h8, MoulinUnaided.Wire.Form.len, wd]; omega)) fun out ho => (spec_ok _).2 ⟨?_, _, _, _, rfl, hK, lK, g1, ?_, ?_⟩
  · intro a ha
    rw [deref_val, g2] at ha
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 ha
    have := (val_lt (D[256 * (k / 256) + k % 256]! + ((chain key "nz" (k / 256) 18 (185 * 2 ^ 42) 256)[k % 256]! : ℤ))).trans (show Q < 2 ^ 132 by norm_num [Q])
    rw [f2]; dsimp only; omega
  · rw [ho, f2, deref_val, g2]; simp [bytes]
  · rw [← g1]; exact List.forall_mem_map.2 g3
  · rwa [← g1, List.map_map, ← deref_val ph]

end Refine.GlazeLasting.Session
