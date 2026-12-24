import Refine.GlazeLevers.Proof.Session.Hold
/-! # The padded samples of Upload -/
noncomputable section
namespace Refine.GlazeLevers.Session
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_levers Classical
open glaze_lasting (error.Abort zq.Zq)
open Glaze (Runs Words64)
open GlazeLasting hiding degree_val Sess Plan Loaded Step Move Early SessionIs Goes Sends EarlyIs planOf moveOf IsLoaded IsWrite IsVectors Store IsStore
open GlazeLasting.Session hiding Fns Laws Base Claim Small text deref_val others_at others_count partners_at others_spec partners_spec admitted_spec passed_spec admits_inside turn_gate stopped went ended upload uploaded toward_spec
open GlazeLevers.Sums
open GlazeSamples (Loaded Macs IsLoaded IsWrite modQ onQ Bigs spanned Wide.Laws Packed.Laws Beside.Laws Load.Laws Tags.Laws Tags.Joins Inner.Laws Inner.Columns)
open GlazeSamples.Session (committed context packed holds_map short_of serves_of within_self own_rank error_spec tossed_val)
open Refine.MoulinUnaided (secret_new secret_deref secret_push secret_extend Word)
open Refine.MoulinUnaided.Engine (push_loop set_loop push_val)
open MoulinUnaided.Ring (big)
open GlazeLasting.Draws (chain near)
open moulin_mpc.ring.int192 (I192)
set_option linter.unusedSectionVars false
open MoulinUnaided.Wire (Holding pack formOf)
open GlazeLasting.Ring (each backward slotsOf)

theorem sample0_eq : @session.Session.sample_loop0 = @glaze_lasting.session.Session.sample_loop0 := by with_unfolding_all rfl
/-- One coefficient: its phase and its top bits. -/
theorem cut_sample (cut : U32) (hcut : cut.val = 59 ∨ cut.val = 60) {sa nz : moulin_mpc.ring.int192.I192} {A : ℕ} {N : ℤ} (ha : big sa = A) (hn : big nz = N) (hN : |N| < 2 ^ 60)
    {β} {k : U64 → U64 → I64 → I64 → Result β} {post} (next : ∀ a c f g,
      (core.num.I64.wrapping_sub g (core.num.I64.wrapping_sub (UScalar.hcast .I64 (a &&& c)) f)).val = N - (A % 2 ^ cut.val - 2 ^ (cut.val - 1)) → k a c f g ⦃ post ⦄) :
    (do let i4 ← Array.index_usize sa 0#usize
        let i5 ← 1#u64 <<< cut
        let i6 ← i5 - 1#u64
        let i9 ← cut - 1#u32
        let i10 ← 1#i64 <<< i9
        let i12 ← moulin_mpc.ring.int192.I192.low_i64 nz
        k i4 i6 i10 i12) ⦃ post ⦄ := by
  have : cut.val < 64 ∧ 1 ≤ cut.val := by omega
  step as ⟨a, e⟩
  have ea : (a.val : ℤ) = A % 2 ^ 64 := by rw [← ha, ← MoulinUnaided.Ring.big_word, e, getElem!_pos sa.val 0 (by scalar_tac)]
  step as ⟨b, hb⟩
  have hb : b.val = 2 ^ cut.val := by rw [hb]; rcases hcut with e | e <;> simp [e, U64.size, U64.numBits]
  have : 1 ≤ b.val := hb ▸ Nat.one_le_two_pow
  step as ⟨c, hc⟩; step as ⟨d, hd⟩; step as ⟨f, hf⟩
  have hf : f.val = 2 ^ (cut.val - 1) := by
    rw [hf, show d.val = cut.val - 1 by omega]; simp only [I64.size, I64.numBits, IScalarTy.numBits]; rcases hcut with e | e <;> rw [e] <;> decide +kernel
  have low : (a &&& c).val = A % 2 ^ cut.val := by rw [UScalar.val_and, show c.val = 2 ^ cut.val - 1 by omega, Nat.and_two_pow_sub_one_eq_mod]; rcases hcut with e | e <;> rw [e] <;> omega
  have top : A % 2 ^ cut.val < 2 ^ 60 ∧ (2 : ℤ) ^ (cut.val - 1) ≤ 2 ^ 59 ∧ 0 < (2 : ℤ) ^ (cut.val - 1) := by rcases hcut with e | e <;> rw [e] <;> omega
  have same : ((A % 2 ^ cut.val : ℕ) : ℤ) = A % 2 ^ cut.val := by simp
  have cast : (UScalar.hcast .I64 (a &&& c)).val = A % 2 ^ cut.val := by
    rw [UScalar.hcast_val_eq, low]; exact (bmod64 (by rw [abs_lt]; omega)).trans (by simp)
  have r := wrap_sub (UScalar.hcast .I64 (a &&& c)) f (by rw [abs_lt]; omega)
  rw [abs_lt] at hN
  refine spec_bind (MoulinUnaided.Ring.low_i64_spec nz) fun g hg => ?_
  rw [hn, bmod64 (by rw [abs_lt]; omega)] at hg
  exact next _ _ _ _ (by rw [wrap_sub _ _ (by rw [abs_lt]; omega)]; omega)

variable [X : glaze_lasting_levers.Ext] [Arith.Laws]
theorem noises_loop (cut : U32) (hcut : cut.val = 59 ∨ cut.val = 60) {padded : alloc.vec.Vec zq.Zq} {noise : alloc.vec.Vec _} {D : List ZQ} {N : List ℤ} (j : Usize) (ph : alloc.vec.Vec I64) (sent : alloc.vec.Vec U128)
    (hd : AreZ padded.val D) (hn : noise.val.map big = N) (ln : N.length = 256) (sn : ∀ x ∈ N, |x| < 2 ^ 60) (hj : 256 * j.val + 256 ≤ D.length) (few : D.length ≤ 65536)
    (l1 : ph.val.length = D.length) (l2 : sent.val.length = D.length) :
    session.Session.sample_loop1_loop0 ⟨0#usize, glaze_lasting_samples.params.DEGREE⟩ ph cut padded sent j noise ⦃ r => r.1.val.length = D.length ∧ r.2.val.length = D.length ∧
      ∀ k, if k / 256 = j.val then let A := (D[k]! + (N[k % 256]! : ZQ)).val
        r.1.val[k]!.val = N[k % 256]! - (A % 2 ^ cut.val - 2 ^ (cut.val - 1)) ∧ r.2.val[k]!.val = A / 2 ^ cut.val else r.1.val[k]! = ph.val[k]! ∧ r.2.val[k]! = sent.val[k]! ⦄ := by
  have := degree_val; have := big_size; have ld := hd.length
  have l3 : noise.val.length = 256 := by simpa [← hn] using ln
  unfold session.Session.sample_loop1_loop0
  refine index_loop _ (fun i (r : alloc.vec.Vec I64 × alloc.vec.Vec U128) => r.1.val.length = D.length ∧ r.2.val.length = D.length ∧
      ∀ k, if k / 256 = j.val ∧ k % 256 < i then let A := (D[k]! + (N[k % 256]! : ZQ)).val
        r.1.val[k]!.val = N[k % 256]! - (A % 2 ^ cut.val - 2 ^ (cut.val - 1)) ∧ r.2.val[k]!.val = A / 2 ^ cut.val else r.1.val[k]! = ph.val[k]! ∧ r.2.val[k]! = sent.val[k]!)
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
    refine cut_sample cut hcut hsa ex sx fun _ _ _ _ hq => ?_
    generalize core.num.I64.wrapping_sub _ _ = q at hq ⊢
    step as ⟨a', ha'⟩
    rw [degree_val] at ha'
    step as ⟨k', hk'⟩
    obtain rfl : k' = k := by scalar_tac
    step as ⟨_, back, _, hback⟩
    refine spec_bind (MoulinUnaided.Ring.shr_spec sa _ (by omega)) fun hi' hhi => spec_bind (MoulinUnaided.Ring.low_i128_spec hi') fun lo hlo => ?_
    have fit : (0 : ℤ) ≤ ((D[k'.val]! + (N[i.val]! : ZQ)).val : ℤ) / 2 ^ cut.val ∧ ((D[k'.val]! + (N[i.val]! : ZQ)).val : ℤ) / 2 ^ cut.val < 2 ^ 80 := by
      rcases hcut with e | e <;> rw [e] <;> omega
    rw [hhi, hsa, bmod_small (by rw [abs_lt]; omega)] at hlo
    step as ⟨a'', ha''⟩
    rw [degree_val] at ha''
    step as ⟨k'', hk''⟩
    obtain rfl : k'' = k' := by scalar_tac
    step as ⟨_, back', _, hback'⟩
    have c := hcast128 lo
    refine ⟨_, rfl, by simp [hback, h1], by simp [hback', h2], fun m => ?_⟩
    simp only [hback, hback', alloc.vec.Vec.set_val_eq, set_get _ (show k''.val < p.val.length by omega), set_get _ (show k''.val < u.val.length by omega)]
    by_cases c : m = k''.val
    · rw [if_pos (by omega), if_pos c, if_pos c, show m % 256 = i.val by omega, c]; exact ⟨hq, Int.natCast_inj.1 (by rw [Int.natCast_div, Nat.cast_pow, Nat.cast_ofNat, ← hlo]; omega)⟩
    · have := h3 m
      rw [if_neg c, if_neg c]
      simpa only [show (m / 256 = j.val ∧ m % 256 < i.val + 1) ↔ (m / 256 = j.val ∧ m % 256 < i.val) by omega] using this
  · rintro it it' ⟨p, u⟩ e ⟨h1, h2, h3⟩
    simp only [session.Session.sample_loop1_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, h1, h2, fun k => ?_⟩
    have := h3 k
    simpa only [show (k / 256 = j.val ∧ k % 256 < glaze_lasting_samples.params.DEGREE.val) ↔ (k / 256 = j.val) by omega] using this

variable [Streams.Wide]
theorem cuts_loop (ch : class.Constants) {cl} (hch : Consts ch (kind cl)) {padded : alloc.vec.Vec zq.Zq} {D : List ZQ} {d key} (c : Usize) (ph : alloc.vec.Vec I64) (sent : alloc.vec.Vec U128) (hd : AreZ padded.val D)
    (hk : DrawsIs d key) (hc : D.length = 256 * c.val) (few : D.length ≤ 65536) (l1 : ph.val.length = D.length) (l2 : sent.val.length = D.length) :
    let nz j i := (chain key "nz" j (kind cl).noise.1 (kind cl).noise.2 256)[i]!
    let sa j i : ℕ := (D[256 * j + i]! + ((nz j i : ℤ) : ZQ)).val
    session.Session.sample_loop1 ⟨0#usize, c⟩ ph d ch padded sent ⦃ r => r.1.val.map (·.val) = each D.length (fun j i => nz j i - (sa j i % 2 ^ (kind cl).cut - 2 ^ ((kind cl).cut - 1))) ∧
      nats r.2.val = each D.length (fun j i => sa j i / 2 ^ (kind cl).cut) ∧ ∀ x ∈ r.1.val, |x.val| < 2 ^ 60 - 2 ^ 20 ⦄ := by
  intro nz sa
  have := degree_val; have ks := kind_small cl
  have sz : (155 * (Moulin.Sampler.weights (kind cl).noise.1 (kind cl).noise.2).sum : ℤ) + 2 ^ ((kind cl).cut - 1) < 2 ^ 60 - 2 ^ 20 := (kind_sizes cl).1
  generalize hT : (155 * (Moulin.Sampler.weights (kind cl).noise.1 (kind cl).noise.2).sum : ℤ) = T at sz
  have half : (2 : ℤ) ^ 58 ≤ 2 ^ ((kind cl).cut - 1) ∧ (2 : ℤ) ^ (kind cl).cut = 2 * 2 ^ ((kind cl).cut - 1) := by
    rcases (show (kind cl).cut = 59 ∨ (kind cl).cut = 60 by omega) with e | e <;> rw [e] <;> norm_num
  unfold session.Session.sample_loop1
  refine index_loop _ (fun n (r : alloc.vec.Vec I64 × alloc.vec.Vec U128) => r.1.val.length = D.length ∧ r.2.val.length = D.length ∧
    ∀ k < 256 * n, r.1.val[k]!.val = nz (k / 256) (k % 256) - (sa (k / 256) (k % 256) % 2 ^ (kind cl).cut - 2 ^ ((kind cl).cut - 1)) ∧ r.2.val[k]!.val = sa (k / 256) (k % 256) / 2 ^ (kind cl).cut ∧
      |nz (k / 256) (k % 256)| ≤ T) _ _ _ _ (by simp) ⟨l1, l2, by simp⟩ ?_ ?_
  · rintro j it it' ⟨p, u⟩ hj e ⟨h1, h2, h3⟩
    simp only [session.Session.sample_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (Streams.Wide.chain j _ hk (spells _ (by simp)) hch.2.2.2.1 (by omega)) fun noise ⟨hn, sn⟩ => ?_
    rw [degree_val] at hn
    have sN : ∀ x ∈ chain key "nz" j.val (kind cl).noise.1 (kind cl).noise.2 256, |x| ≤ T := fun x hx => by
      rw [← hn] at hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact hT ▸ sn y hy
    refine spec_bind (noises_loop ch.cut (by have := hch.2.1; omega) j p u hd hn (chain_length ..) (fun x m => by have := sN x m; omega) (by omega) few h1 h2) fun ⟨p', u'⟩ ⟨g1, g2, g3⟩ => (spec_ok _).2 ⟨_, rfl, g1, g2, fun k hk => ?_⟩
    have := g3 k
    rw [hch.2.1] at this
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
    rw [getElem!_pos p.val k hk] at a; rw [abs_le] at b; rw [abs_lt]
    have := Int.emod_nonneg (sa (k / 256) (k % 256)) (b := 2 ^ (kind cl).cut) (by positivity); have := Int.emod_lt_of_pos (sa (k / 256) (k % 256)) (b := 2 ^ (kind cl).cut) (by positivity)
    dsimp only; omega

variable (w : Words64) [Class.Laws] [Ring.Laws] [Load.Laws] {s : session.Session} {L l π A W d key}
include w
theorem sample_spec (hl : IsLoaded L l) (hp : PairsIs s.pairs π) (fp : (planOf s.plan).Fits) (hv : Ring.IsVectors s.vectors 32 A) (lA : 256 * A.length = (planOf s.plan).n)
    (hw : AreZ s.weights.val W) (lW : W.length = π.set.length) (lph : s.phase.val.length = (planOf s.plan).n) (hk : DrawsIs d key) :
    let n := (planOf s.plan).n; let c := kind s.plan.class
    let keyed := (backward (GlazeLasting.Ring.text.inner 32 A (l.hat.take 8192))).map (· * W[π.place]!)
    Runs (s.sample L d) (π.padQ "glaze-lasting/sample" [bytes s.sid.val] keyed) fun r padded =>
      let nz j i := (chain key "nz" j c.noise.1 c.noise.2 256)[i]!
      let sa j i : ℕ := (padded[256 * j + i]! + ((nz j i : ℤ) : ZQ)).val
      let phase := each n fun j i => nz j i - (sa j i % 2 ^ c.cut - 2 ^ (c.cut - 1))
      bytes r.1.val = pack (planOf s.plan).sb (each n fun j i => sa j i / 2 ^ c.cut) ∧ ∃ K ph sl, r.2 = { s with keyed := K, phase := ph, slots := sl } ∧ AreZ K.val keyed ∧
        keyed.length = n ∧ ph.val.map (·.val) = phase ∧ (∀ x ∈ phase, |x| < 2 ^ 60 - 2 ^ 20) ∧ Holding sl.val (slotsOf (phase.map Int.cast)) := by
  intro n c keyed
  have q := Session.PairsIs.at hp; have pl := hp.2.2.2.2.1; have lw := hw.length; have lh := hl.hat.1.length; have lH := hl.hat.2
  have en : s.phase.len.val = n := by simpa using lph
  have fs := fits_small fp; have ps := Plan.small (planOf s.plan); have ks := kind_small s.plan.class
  have few : n ≤ 65536 := by omega
  have := degree_val; have := big_size; have wd := wide_of w; unfold MoulinUnaided.Wire.Wide at wd
  unfold session.Session.sample
  simp only [secret_deref, secret_mut, secret_new, lift, bind_tc_ok, Std.uncurry_apply_pair, sample0_eq, session.Session.constants]
  refine Runs.step ?_; step as ⟨c0, hc⟩
  have hc : IsZ c0 W[π.place]! := by rw [hc, ← q.2.1]; exact hw.get _
  refine Runs.step (spec_mono (class_spec _) fun ch hch => Runs.step (spec_mono (Load.Laws.form hl) ?_))
  rintro _ rfl
  refine Runs.step (spec_mono GlazeSamples.Load.keyed_spec fun k hk8 => Runs.step ?_)
  step as ⟨x, hx1, hx2⟩
  refine Runs.step (spec_mono (Ring.Laws.inner _ _ _ x (l.hat.take 8192) hv (by simpa [hx1, hk8, List.slice] using hl.hat.1.take _) (by simp [lH])) fun y hy => ?_)
  have lY : (GlazeLasting.Ring.text.inner 32 A (l.hat.take 8192)).length = n := by rw [← show _ = n from lA]; simp [GlazeLasting.Ring.text, GlazeLasting.Ring.each_length]
  simp only [alloc.vec.Vec.deref_mut, Std.uncurry_apply_pair]
  refine Runs.step (spec_mono (Ring.Laws.backward y.slice _ hy (by rw [lY]; exact ⟨_, fs.2.2.2.2.1⟩) (by omega)) fun z hz => ?_)
  have lZ := hz.length
  have lz : z.val.length = n := by rw [lZ, backward, GlazeLasting.Ring.each_length, lY]
  have lK : keyed.length = n := by simp [keyed, ← lZ, lz]
  unfold glaze_lasting.session.Session.sample_loop0
  refine Runs.step (spec_mono (P₀ := fun K : alloc.vec.Vec zq.Zq => AreZ K.val keyed) (set_loop (fun v : alloc.vec.Vec zq.Zq => v.val) (fun i x => IsZ x keyed[i]!) (fun _ => True) _ _ _
    (by simpa [en] using lz.symm) trivial ?_ ?_) fun K hK => ?_)
  · intro i it it' t hi e _ len same
    rw [en] at hi len
    simp only [glaze_lasting.session.Session.sample_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, secret_deref, secret_mut]
    step as ⟨a, ha⟩
    have := hz.get! (i := i.val) (by omega)
    rw [show z.val[i.val]! = a by rw [ha, ← getElem!_pos t.val i.val (by omega), same]; simp] at this
    refine spec_bind (Arith.Laws.mul this hc) fun b hb => ?_
    step as ⟨_, back, _, hback⟩
    exact ⟨_, b, rfl, by simp [hback], hb.congr (by simp [keyed, show i.val < (backward (GlazeLasting.Ring.text.inner 32 A (l.hat.take 8192))).length by omega])⟩
  · intro it it' t e _ len all
    rw [en] at len all
    simp only [glaze_lasting.session.Session.sample_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, .of_get (by omega) fun i hi => all i (by omega)⟩
  refine Runs.step (spec_mono (to_vec_val _ (fun _ => rfl) _) fun v hv => Runs.step (spec_mono (alloc.vec.from_elem_spec _ _ _ rfl) fun sent ⟨hs, _⟩ => ?_))
  refine runs_last (pad_one hp (spells _ (by simp)) s.sid v.slice (v := keyed) (by rw [show v.slice.val = K.val from hv.trans (deref_val K)]; exact hK) (by omega)) fun pd D _ ⟨hD, lD⟩ => ?_
  step as ⟨cnt, hcnt⟩
  have dv : 256 ∣ n := ⟨_, fs.2.2.2.2.1⟩
  refine spec_bind (cuts_loop ch hch (D := D) cnt _ sent (by simpa using hD) hk (by rw [en, degree_val] at hcnt; omega) (by omega) (by omega) (by rw [hs, List.length_replicate]; omega)) fun ⟨ph, st⟩ ⟨g1, g2, g3⟩ => ?_
  rw [lD, lK] at g1 g2
  dsimp only at g1 g2 g3
  have l1 : ph.val.length = n := by simpa [GlazeLasting.Ring.each_length] using congrArg List.length g1
  have l2 : st.val.length = n := by simpa [GlazeLasting.Ring.each_length, nats] using congrArg List.length g2
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (Ring.Laws.slots _ (by simpa [l1] using dv)) fun sl hsl => ?_
  simp only [ct.open_slice, bind_tc_ok]
  refine spec_bind (bits_spec _) fun bt hbt => spec_bind (elements_spec _ bt (by have : s.plan.samples.val = (planOf s.plan).samples := rfl; omega)) fun v8 h8 => ?_
  have h8 : formOf v8 = ⟨n, (planOf s.plan).sb, 0⟩ := hbt ▸ h8
  have room : n * (planOf s.plan).sb ≤ 65536 * 73 := Nat.mul_le_mul few (by omega)
  have ⟨f1, f2, f3⟩ : v8.count.val = n ∧ v8.bits.val = (planOf s.plan).sb ∧ v8.modulus.val = 0 := by simpa [formOf] using h8
  refine spec_bind (MoulinUnaided.Wire.write_wide (by simp [MoulinUnaided.Wire.Form.Fine, h8, wd]; omega) (by omega) _ (by simp [l2, f1]) ?_
    (by simp [h8, MoulinUnaided.Wire.Form.len, wd]; omega)) fun out ho => (spec_ok _).2 ⟨?_, _, _, _, rfl, hK, lK, g1, ?_, ?_⟩
  · intro a ha
    rw [deref_val, g2] at ha
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 ha
    have := (val_lt (D[256 * (k / 256) + k % 256]! + ((chain key "nz" (k / 256) c.noise.1 c.noise.2 256)[k % 256]! : ℤ))).trans (show Q < 2 ^ 132 by norm_num [Q])
    rw [f2]
    exact Nat.div_lt_of_lt_mul (by rw [← pow_add, show (kind s.plan.class).cut + (planOf s.plan).sb = 132 by unfold Plan.sb; show _ + (132 - (kind s.plan.class).cut) = _; omega]; exact this)
  · rw [ho, f2, deref_val, g2]; rfl
  · rw [← g1]; exact List.forall_mem_map.2 g3
  · rwa [← g1, List.map_map, ← deref_val ph]

end Refine.GlazeLevers.Session
