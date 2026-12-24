import Refine.Serac.Proof.Dealer.String
import Refine.Serac.Proof.Dealer.Values
import Refine.Serac.Proof.Dealer.Columns
import Refine.Serac.Proof.Dealer.Ring
import Refine.Serac.Proof.Dealer.Small
/-! # The strings of all holders -/
noncomputable section
namespace Refine.Serac.Proof.Dealer
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open serac.key (Group Share)
open serac.profile (Profile Kind)
open Refine.NunatakCores (deg byPlace slotF coefficients elementsF valueAt drawnK)
open Refine.NunatakCores.Proof.Points Refine.NunatakCores.Proof.Keys
open seed_engine (Abort)
open Common (Bytes)
open Fips204 (Rq ml65 real expandA matrixVectorNTT ntt intt)
open Refine.Mldsa (vq AllRed Gives used matrixOf read SignedPoly)
open _root_.MoulinCores (cross)

theorem drawnRing_shift (m : ℕ) (t : Tape) (c v g d l : ℕ) : drawnRing m t (c + 3 * (v * (g * (m * 1280)))) d l = drawnRing m t c (v * g + d) l := by
  have (e : ℕ) : c + 3 * (v * (g * (m * 1280))) + 3 * ((d * m + e) * 1280 + l) = c + 3 * (((v * g + d) * m + e) * 1280 + l) := by ring
  simp only [drawnRing, this]
/-- The points of all holders in slot a, on coefficients from place c of the stream on. -/
def RingAt (p : Profile) (t : Tape) (c : ℕ) (x : ℕ → GR (deg p.cores) 17) (a : ℕ) (r : alloc.vec.Vec (alloc.vec.Vec U64)) : Prop :=
  r.val.length = N p ∧ ∀ k < N p, (r.val[k]!).val.length = deg p.cores * 1280 ∧ Under 17 (r.val[k]!).val ∧
    ∀ l < 1280, laneG (deg p.cores) 17 1280 (r.val[k]!).val l =
      valueAt (f p) (x l) (fun d => drawnRing (deg p.cores) t c (a * f p + d) l) (pointG (deg p.cores) 17 k - slotRing p a)
theorem rings_spec (W : Words64) {t c} (p : Profile) (s : mldsa.keccak.Stream) (plain : alloc.vec.Vec U64) (x : ℕ → GR (deg p.cores) 17)
    (hp : Row p) (hl : plain.val.length = 1280) (hx : ∀ k < 1280, (((plain.val[k]!).val : ℕ) : GR (deg p.cores) 17) = x k) (h : Gives s t c) :
    dealer.strings_loop0 ⟨0#usize, p.cores.slots⟩ s p.kind p.t p.scale p.cores.form p.cores.n p.cores.f p.cores.stages p.cores.nonce_digits
      p.cores.block_digits p.cores.middle p.cores.cell_bits p.cores.masks p.cores.slots p.cores.approvers p.cores.sealed p.sealed plain (alloc.vec.Vec.new _)
      ⦃ _ r => r.val.length = slots p ∧ ∀ a < slots p, RingAt p t c x a r.val[a]! ⦄ := by
  unfold dealer.strings_loop0
  have := hp.sizes
  refine index_loop _ (fun k (y : mldsa.keccak.Stream × alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec U64))) => y.2.val.length = k ∧
    Gives y.1 t (c + 3 * (k * (f p * (deg p.cores * 1280)))) ∧ ∀ a < k, RingAt p t c x a y.2.val[a]!) _ _ _ _ (by simp)
    ⟨rfl, by simpa using h, by simp⟩ ?_ ?_
  · rintro k it it' ⟨st, r⟩ hk e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    simp only [dealer.strings_loop0.body, e, bind_tc_ok]
    step with share_ring_spec W plain.deref p k st hp hk (by rw [deref_val, hl]) h2 as ⟨v, st', v1, v2, v3⟩
    step with alloc.vec.Vec.push_spec r v (by scalar_tac) as ⟨y, hy⟩
    refine ⟨_, rfl, by simp [hy, h1], by rwa [Nat.add_mul, Nat.one_mul, Nat.mul_add, ← Nat.add_assoc], fun a ha => ?_⟩
    dsimp only
    by_cases q : a < k.val
    · rw [hy, List.getElem!_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getElem!_eq_getElem?_getD]; exact h3 a q
    · obtain rfl : a = k.val := by omega
      rw [hy, List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by omega), h1, Nat.sub_self]
      refine ⟨v1, fun j hj => ⟨(v3 j hj).1, (v3 j hj).2.1, fun l hl => ?_⟩⟩
      refine ((v3 j hj).2.2 l hl).trans ?_
      simp only [deref_val, hx l hl, drawnRing_shift]
  · rintro it it' ⟨st, r⟩ e ⟨h1, _, h3⟩
    simp only [dealer.strings_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, h3⟩

/-- The share of holder j has these own tag keys and these points, and b is its string. -/
def Handed (g : Group) (tags : List seed_engine.fq.F) (bitTags : List seed_engine.k.K) (points : List (alloc.vec.Vec U32))
    (bits : List (alloc.vec.Vec seed_engine.k.K)) (high : List (alloc.vec.Vec U64)) (rings : List (alloc.vec.Vec (alloc.vec.Vec U64))) (j : ℕ)
    (b : zeroize.Zeroizing (alloc.vec.Vec U8)) : Prop :=
  ∃ sh : Share, FitShare sh ∧ sh.group = g ∧ sh.me.val = j ∧ sh.tag.1.val = (tags.drop (256 * j)).take 256 ∧
    sh.tag.2.val = (bitTags.drop (24 * j)).take 24 ∧ sh.tags.2 = bits[j]! ∧ sh.gamma = high[j]! ∧ sh.ring.val = rings.map (·.val[j]!) ∧
    residuesOf sh = nats (points[j]!).val ∧ bytes b.val.val = sentString g sh
theorem hand_spec (W : Words64) (g : Group) (h : FitGroup g) (each : Usize) (tags : alloc.vec.Vec seed_engine.fq.F)
    (bitTags : alloc.vec.Vec seed_engine.k.K) (points : alloc.vec.Vec (alloc.vec.Vec U32)) (bits : alloc.vec.Vec (alloc.vec.Vec seed_engine.k.K))
    (high : alloc.vec.Vec (alloc.vec.Vec U64)) (rings : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec U64)))
    (he : each.val = min 1 (tagged g.profile)) (h1 : tags.val.length = tagged g.profile * 256 ∧ RedF tags.val)
    (h2 : bitTags.val.length = tagged g.profile * 24)
    (h3 : points.val.length = N g.profile ∧
      ∀ j < N g.profile, (points.val[j]!).val.length = 2816 * (1 + 2 * tagged g.profile) ∧ Red (points.val[j]!).val)
    (h4 : bits.val.length = N g.profile ∧ ∀ j < N g.profile, (bits.val[j]!).val.length = tagged g.profile * 24)
    (h5 : high.val.length = N g.profile ∧ ∀ j < N g.profile, (high.val[j]!).val.length = 128 ∧ RedP (high.val[j]!).val)
    (h6 : rings.val.length = slots g.profile ∧ ∀ a < slots g.profile, (rings.val[a]!).val.length = N g.profile ∧ ∀ j < N g.profile,
      ((rings.val[a]!).val[j]!).val.length = deg g.profile.cores * 1280 ∧ Under 17 ((rings.val[a]!).val[j]!).val) :
    dealer.strings_loop1 ⟨0#usize, g.profile.cores.n⟩ g.profile.kind g.profile.t g.profile.scale g.profile.cores.form g.profile.cores.n
      g.profile.cores.f g.profile.cores.stages g.profile.cores.nonce_digits g.profile.cores.block_digits g.profile.cores.middle
      g.profile.cores.cell_bits g.profile.cores.masks g.profile.cores.slots g.profile.cores.approvers g.profile.cores.sealed g.profile.sealed
      g.holders g.setup g.kid g.pk g.t g.a g.tr
      tags bitTags points bits high rings (alloc.vec.Vec.new _) each ⦃ r => r.val.length = N g.profile ∧
        ∀ j (hj : j < r.val.length), Handed g tags.val bitTags.val points.val bits.val high.val rings.val j r.val[j] ⦄ := by
  unfold dealer.strings_loop1
  have := h.row.sizes
  have := tagged_le h.row
  have := umax W
  have sv := slots_val
  have wv := words_val
  refine index_loop _ (fun k (x : alloc.vec.Vec (alloc.vec.Vec seed_engine.k.K) × alloc.vec.Vec (alloc.vec.Vec U64) ×
      alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec U64)) × alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec U8))) =>
    Kept k x.1.val bits.val ∧ Kept k x.2.1.val high.val ∧
    (x.2.2.1.val.length = rings.val.length ∧ ∀ a < rings.val.length, Kept k (x.2.2.1.val[a]!).val (rings.val[a]!).val) ∧
    x.2.2.2.val.length = k ∧ ∀ j (hj : j < x.2.2.2.val.length), Handed g tags.val bitTags.val points.val bits.val high.val rings.val j x.2.2.2.val[j])
    _ _ _ _ (by simp) ⟨⟨rfl, fun _ _ => rfl⟩, ⟨rfl, fun _ _ => rfl⟩, ⟨rfl, fun _ _ => ⟨rfl, fun _ _ => rfl⟩⟩, rfl, fun j hj => by simp at hj⟩ ?_ ?_
  · rintro k it it' ⟨bp, hp, rs, r⟩ hk e ⟨a1, a2, ⟨a3, a4⟩, a5, a6⟩
    dsimp only at a1 a2 a3 a4 a5 a6
    have hk : k.val < N g.profile := hk
    simp only [dealer.strings_loop1.body, e, bind_tc_ok]
    have m0 : each.val * k.val = if tagged g.profile = 0 then 0 else k.val := by split <;> [rw [show each.val = 0 by omega]; rw [show each.val = 1 by omega]] <;> simp
    have m1 : each.val * (k.val + 1) = if tagged g.profile = 0 then 0 else k.val + 1 := by
      split <;> [rw [show each.val = 0 by omega]; rw [show each.val = 1 by omega]] <;> simp
    step with Usize.mul_spec (x := each) (y := k) (by rw [m0]; split <;> omega) as ⟨i0, e0⟩
    rw [m0] at e0
    step with Usize.mul_spec (x := i0) (y := nunatak_cores.key.SLOTS) (by rw [sv, e0]; split <;> omega) as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step with Usize.mul_spec (x := each) (y := i2) (by rw [e2, m1]; split <;> omega) as ⟨i3, e3⟩
    rw [e2, m1] at e3
    step with Usize.mul_spec (x := i3) (y := nunatak_cores.key.SLOTS) (by rw [sv, e3]; split <;> omega) as ⟨i4, e4⟩
    rw [sv] at e1 e4
    step with alloc.vec.Vec.index_Range_spec tags ⟨i1, i4⟩ (by show i1.val ≤ i4.val; split at e0 <;> simp_all)
      (by have := h1.1; show i4.val ≤ tags.val.length; split at e3 <;> omega) as ⟨tag, ht, lt⟩
    step with to_vec' seed_engine.fq.F.Insts.CoreCloneClone (fun _ => rfl) tag as ⟨v1, hv1⟩
    step with Usize.mul_spec (x := each) (y := k) (by rw [m0]; split <;> omega) as ⟨i5, e5⟩
    rw [m0] at e5
    step with Usize.mul_spec (x := i5) (y := key.WORDS) (by rw [wv, e5]; split <;> omega) as ⟨i6, e6⟩
    step as ⟨i7, e7⟩
    step with Usize.mul_spec (x := each) (y := i7) (by rw [e7, m1]; split <;> omega) as ⟨i8, e8⟩
    rw [e7, m1] at e8
    step with Usize.mul_spec (x := i8) (y := key.WORDS) (by rw [wv, e8]; split <;> omega) as ⟨i9, e9⟩
    rw [wv] at e6 e9
    step with alloc.vec.Vec.index_Range_spec bitTags ⟨i6, i9⟩ (by show i6.val ≤ i9.val; split at e5 <;> simp_all)
      (by show i9.val ≤ bitTags.val.length; split at e8 <;> omega) as ⟨bt, hb, lb⟩
    step with to_vec' seed_engine.k.K.Insts.CoreCloneClone (fun _ => rfl) bt as ⟨v2, hv2⟩
    have ht' : v1.val = (tags.val.drop (256 * k.val)).take 256 := by
      rw [hv1, ht, List.slice]
      by_cases c : tagged g.profile = 0
      · rw [List.eq_nil_of_length_eq_zero (l := tags.val) (by rw [h1.1, c])]; simp
      · rw [if_neg c] at e0 e3
        rw [show i4.val - i1.val = 256 by omega, show i1.val = 256 * k.val by omega]
    have hb' : v2.val = (bitTags.val.drop (24 * k.val)).take 24 := by
      rw [hv2, hb, List.slice]
      by_cases c : tagged g.profile = 0
      · rw [List.eq_nil_of_length_eq_zero (l := bitTags.val) (by rw [h2, c])]; simp
      · rw [if_neg c] at e5 e8
        rw [show i9.val - i6.val = 24 by omega, show i6.val = 24 * k.val by omega]
    have := a1.1
    have := a2.1
    have := h3.1
    have := h4.1
    have := h5.1
    step as ⟨v3, back, hv3, hback⟩
    rw [← getElem!_pos bp.val k.val, a1.2 _ le_rfl] at hv3
    simp only [core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok, uncurry_apply_pair]
    step as ⟨v5, back', hv5, hback'⟩
    rw [← getElem!_pos hp.val k.val, a2.2 _ le_rfl] at hv5
    step as ⟨v7, hv7⟩
    rw [← getElem!_pos points.val k.val] at hv7
    simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok, uncurry_apply_pair]
    step with ring_of_spec rs.slice rings.val k a3 (by rw [h6.1]; omega)
      (fun a ha => ⟨by rw [(h6.2 a (h6.1 ▸ ha)).1]; exact hk, a4 a ha⟩) as ⟨v8, rs', b1, b2, b3⟩
    step with string_spec W g k (v1, v2) v7.deref v3 v5 v8 h hk
      ⟨by show v1.val.length = _; rw [ht', List.length_take, List.length_drop, h1.1]; omega,
        fun x hx => h1.2 x (List.mem_of_mem_drop (List.mem_of_mem_take (ht' ▸ hx))),
        by show v2.val.length = _; rw [hb', List.length_take, List.length_drop, h2]; omega⟩
      (by rw [deref_val, hv7]; exact h3.2 _ hk) (by rw [hv3]; exact h4.2 _ hk) (by rw [hv5]; exact h5.2 _ hk)
      ⟨by rw [b1, List.length_map, h6.1], fun v hv => by
        rw [b1] at hv
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hv
        obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hy
        rw [← getElem!_pos rings.val a ha]
        exact (h6.2 a (h6.1 ▸ ha)).2 _ hk⟩ as ⟨sh, z, c1, c2, c3, c4, c5, c6, c7, c8, c9⟩
    step as ⟨r', hr⟩
    refine ⟨_, rfl, by rw [hback, alloc.vec.Vec.set_val_eq]; exact a1.set (by omega) _,
      by rw [hback', alloc.vec.Vec.set_val_eq]; exact a2.set (by omega) _, b2, b3, by simp [hr, a5], fun j hj => ?_⟩
    simp only [hr] at hj ⊢
    by_cases c : j < r.val.length
    · rw [List.getElem_append_left c]; exact a6 j c
    · have : j = k.val := by simp at hj; omega
      subst this
      rw [List.getElem_append_right (by omega), List.getElem_singleton]
      exact ⟨sh, c1, c2, by rw [c3], by rw [c4]; exact ht', by rw [c4]; exact hb', c5.trans hv3, c6.trans hv5, by rw [c7, b1],
        by rw [c8, deref_val, hv7], c9⟩
  · rintro it it' ⟨bp, hp, rs, r⟩ e ⟨_, _, _, a5, a6⟩
    simp only [dealer.strings_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, a5, a6⟩

theorem strings_spec (W : Words64) {t i D} (g : Group) (first : Array SignedPoly 5#usize) (gamma : Array I64 128#usize)
    (s1 : Array Mldsa.Poly 5#usize) (s2 : Array Mldsa.Poly 6#usize) (st : mldsa.keccak.Stream) (s : List ℤ) (h : FitGroup g)
    (hx : Hold first.val 5 (s[·]!)) (hg : IsHalf gamma (cross (firstPart s) (firstPart s))) (hb : ∀ k : ℕ, |s[k]!| ≤ 4)
    (r1 : AllRed s1.val 5) (r2 : AllRed s2.val 6) (q1 : vq s1.val 5 = (keyS1 s).map ntt) (q2 : vq s2.val 6 = (keyS2 s).map ntt)
    (hs : Gives st t i) (hD : draws g.profile t i = some D) :
    dealer.strings g first gamma s1 s2 st ⦃ all _ => all.val.length = N g.profile ∧ ∀ j (hj : j < all.val.length),
      ∃ sh : Share, sh.group = g ∧ DealtShare s t D j sh ∧ bytes all.val[j].val.val = sentString g sh ⦄ := by
  obtain ⟨⟨tg, a⟩, d1, hD⟩ := Option.bind_eq_some_iff.1 hD
  obtain ⟨⟨ab, b⟩, d2, hD⟩ := Option.bind_eq_some_iff.1 hD
  obtain ⟨⟨hi, c⟩, d3, hD⟩ := Option.bind_eq_some_iff.1 hD
  obtain rfl := Option.some.inj hD
  clear hD
  dsimp only at d2 d3
  have := h.row.sizes
  have := tagged_le h.row
  have := umax W
  have sv := slots_val
  have wv := words_val
  have : N g.profile = g.profile.cores.n.val ∧ f g.profile = g.profile.cores.f.val := ⟨rfl, rfl⟩
  unfold dealer.strings
  step with tagged_spec h.row as ⟨n, hn⟩
  step with Usize.mul_spec (x := n) (y := nunatak_cores.key.SLOTS) (by rw [sv]; omega) as ⟨n1, e1⟩
  rw [sv, hn] at e1
  step with alloc.vec.from_elem_spec seed_engine.fq.F.Insts.CoreCloneClone seed_engine.fq.F.ZERO n1 rfl as ⟨tags0, _, l1⟩
  step with Usize.mul_spec (x := n) (y := key.WORDS) (by rw [wv]; omega) as ⟨n2, e2⟩
  rw [wv, hn] at e2
  step with alloc.vec.from_elem_spec seed_engine.k.K.Insts.CoreCloneClone seed_engine.k.K.ZERO n2 rfl as ⟨bits0, _, l2⟩
  have l1 : tags0.slice.val.length = tagged g.profile * 256 := e1 ▸ l1
  have l2 : bits0.slice.val.length = 24 * tagged g.profile := by rw [Nat.mul_comm, ← e2]; exact l2
  simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok, uncurry_apply_pair, draw_f_eq, draw_k_eq, share_q_eq]
  step with NunatakCores.Proof.draw_f_spec st tags0.slice hs (by rw [l1, show 11 * (tagged g.profile * 256) = 2816 * tagged g.profile by omega]; exact d1)
    as ⟨st2, tags, t1, t2, t3, hs2⟩
  step with NunatakCores.Proof.draw_k_spec st2 bits0.slice hs2 as ⟨st3, bits, k1, hs3⟩
  rw [l1] at t1
  rw [l2] at k1 hs3
  have lb : bits.val.length = 24 * tagged g.profile := by simpa [elsK] using congrArg List.length k1
  step with values_q_spec W s1 s2 (alloc.vec.Vec.deref ⟨tags⟩) s r1 r2 q1 q2 (by rw [deref_val]; exact t3)
    (by rw [deref_val]; show tags.val.length < _; omega) as ⟨z, z1, z2, z3⟩
  have z2 : z.val.length = 2816 + 22 * tags.val.length := by rw [z2, deref_val]; rfl
  have z3 : nats z.val = atZero s tg := by rw [z3, deref_val, ← t2]; rfl
  have lz : z.val.length = 2816 * (1 + 2 * tagged g.profile) := by omega
  step with values_wide_spec first gamma hx hg (cross_le fun k => hb k.val) as ⟨plain, high, w1, w2, w3, w4⟩
  step with NunatakCores.Proof.share_residues_spec W z.deref g.profile.cores.f g.profile.cores.n st3 (by rw [deref_val]; exact z1) (by omega)
    (by omega) hs3 (by rw [deref_val, lz]; exact d2) as ⟨points, st4, p1, hs4, p2⟩
  step with share_k_spec W (alloc.vec.Vec.deref ⟨bits⟩) g.profile st4 h.row hs4 as ⟨bp, st5, u1, hs5, u2⟩
  simp only [deref_val, show (⟨bits⟩ : alloc.vec.Vec seed_engine.k.K).val = bits.val from rfl, lb] at p2 u2 hs5
  have rh : RedP high.val := fun x hx => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    rw [← getElem!_pos high.val k hk]; exact (w4 ⟨k, by omega⟩ (w3 ▸ hk)).1
  step with share_p_spec W high.deref g.profile.cores.f g.profile.cores.n st5 (by rw [deref_val]; exact rh) (by omega) (by omega) hs5
    (by rw [deref_val, w3]; exact d3) as ⟨hp, st6, y1, hs6, y2⟩
  simp only [deref_val, w3] at y2
  step with rings_spec W g.profile st6 plain (fun k => (s[k]! : GR _ 17)) h.row w1 (fun k hk => w2 k hk _) hs6 as ⟨st7, rings, x1, x2⟩
  step with hand_spec W g h (UScalar.cast_fromBool .Usize (decide (n > 0#usize))) ⟨tags⟩ ⟨bits⟩ points bp hp rings
    (by by_cases c : n > 0#usize <;> simp [c] <;> scalar_tac) ⟨t1, t3⟩ (by show bits.val.length = _; omega)
    ⟨p1, fun j hj => by
      rw [getElem!_pos _ j (by omega)]
      have := p2 j (by omega)
      exact ⟨by rw [← nats_length, this, List.length_mapIdx, nats_length, lz], red_of_nats this⟩⟩
    ⟨u1, fun j hj => by simpa [elsK, Nat.mul_comm] using congrArg List.length (u2 j hj)⟩
    ⟨y1, fun j hj => ⟨(y2 j hj).1, fun x hx => by
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
      rw [← getElem!_pos _ k hk]; exact ((y2 j hj).2 k ((y2 j hj).1 ▸ hk)).1⟩⟩
    ⟨x1, fun a ha => ⟨(x2 a ha).1, fun j hj => ⟨((x2 a ha).2 j hj).1, ((x2 a ha).2 j hj).2.1⟩⟩⟩ as ⟨all, a1, a2⟩
  step with wipe (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes) (fun _ => ⟨_, rfl⟩) z
  step with wipe (zeroize.Zeroize.Blanket seed_engine.fq.F.Insts.ZeroizeDefaultIsZeroes) f_returns ⟨tags⟩
  step with wipe (zeroize.Zeroize.Blanket seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes) k_returns ⟨bits⟩
  step with wipe (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes) (fun _ => ⟨_, rfl⟩) plain
  step with wipe (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes) (fun _ => ⟨_, rfl⟩) high
  step with wipe (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))
    (vec_returns _ fun _ => ⟨_, rfl⟩) points
  refine ⟨a1, fun j hj => ?_⟩
  obtain ⟨sh, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := a2 j hj
  have hj' : j < N g.profile := by omega
  subst c2
  refine ⟨sh, rfl, ⟨c1, c3, ⟨?_, ?_⟩, ?_, ?_, fun k hk => ?_, fun a ha l hl => ?_⟩, c10⟩
  · rw [c4, ← t2, elementsF_flat, elsF, elsF, List.map_take, List.map_drop]; rfl
  · rw [c5, elsK, List.map_take, List.map_drop]
    show ((elsK bits.val).drop _).take _ = _
    rw [k1]
    refine List.ext_getElem (by simp; omega) fun i _ _ => ?_
    simp
  · dsimp only
    rw [c9, getElem!_pos _ j (by omega), p2 j (by omega), ← z3, nats_length]
  · dsimp only
    rw [c6, u2 j hj']
    refine List.map_congr_left fun l hl => ?_
    have hl := List.mem_range.1 hl
    rw [← elsK_getD _ (by omega), k1]
    simp [hl]
  · rw [c7, ((y2 j hj').2 k hk).2, (w4 k hk).2]
  · rw [c8, getElem!_pos _ a (by simp; omega), List.getElem_map, ← getElem!_pos rings.val a]
    exact ((x2 a ha).2 j hj').2.2 l hl

end Refine.Serac.Proof.Dealer
