import Refine.RimeEarned.Proof.Respond.Sum
import Refine.RimeEarned.Proof.View
/-! # The test on a response in the clear -/
noncomputable section
namespace Refine.RimeEarned.Resp
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group} {T : Type}
theorem pair_val : view.PAIR.val = 128 := by simp [view.PAIR]
theorem seed_val : view.SEED.val = 48 := by simp [view.SEED]
theorem point_loop_spec (h : IsRow x ρ) (j : Usize) (hj : j.val < ρ.K) (sent : alloc.vec.Vec U16) (low : view.Low) (high : view.High)
    {a b : List ℕ} {c : ℕ → ℤ} (ha : nats sent.val = a) (ra : Coarse ρ ρ.nP a) (hb : nats low.pads.val = b) (lb : b.length = ρ.nP * ρ.K)
    (rb : ∀ p < ρ.nP * ρ.K, b[p]! < ρ.steps (p % ρ.nP)) (lt : high.top.val.length = ρ.nP / 2 * ρ.K) (hc : unpacked 4 (bytes high.top.val) = c)
    (out : alloc.vec.Vec U32) (ho : out.val = []) (n : Usize) (hn : n.val = ρ.nP) :
    respond.point_loop ⟨0#usize, n⟩ j x.number x.kind x.set x.t x.n x.h x.b1 x.bw x.ba x.bb x.l0 x.l x.ratio x.fine x.m x.hw x.ha x.hb x.cw x.ca
      x.cb x.d0 x.cap x.s0 x.ng x.nk x.listed x.peak x.squares x.k x.price x.ceiling x.lm x.x1 x.x2 x.p1 x.p2 x.gam x.nb1 x.nb2 x.chi x.a1 x.a2
      x.nr x.fm x.fe x.nc x.lv x.dl x.counts x.sizes sent low high out ⦃ o => o.val.length = ρ.nP ∧ ∀ p < ρ.nP, (o.val[p]!).val < q ∧ ((o.val[p]!).val : ℤ) =
        (nth a p - nth b (ρ.nP * j.val + p) - ρ.steps p * c (ρ.nP * j.val + p)) % (16 * ρ.steps p) * (ρ.grid p).dA ⦄ := by
  have big := usize_big; have sz := h.sizes; have ⟨_, _⟩ := sz.K; have la := ra.1; have cell := cell_val
  have ⟨_, _, nP⟩ := sz.nP
  have jK : ρ.nP * (j.val + 1) ≤ ρ.nP * ρ.K := Nat.mul_le_mul_left _ hj
  have KP : ρ.nP * ρ.K ≤ 2048 * 129 := Nat.mul_le_mul ‹_› ‹_›
  have half : 2 * (ρ.nP / 2 * ρ.K) = ρ.nP * ρ.K := by rw [← Nat.mul_assoc]; congr 1; omega
  rw [Nat.mul_succ] at jK
  unfold respond.point_loop
  refine index_loop _ (fun k (o : alloc.vec.Vec U32) => o.val.length = k ∧ ∀ p < k, (o.val[p]!).val < q ∧ ((o.val[p]!).val : ℤ) =
    (nth a p - nth b (ρ.nP * j.val + p) - ρ.steps p * c (ρ.nP * j.val + p)) % (16 * ρ.steps p) * (ρ.grid p).dA) _ _ _ _ (by simp)
    ⟨by simp [ho], fun _ h => absurd h (Nat.not_lt_zero _)⟩ ?_ ?_
  · rintro p it it' o hp e ⟨o1, o2⟩
    have hp : p.val < ρ.nP := by omega
    obtain ⟨g1, g2, g3, -⟩ := sz.grid p.val
    unfold respond.point_loop.body
    simp only [e, bind_tc_ok, lift]
    refine spec_bind (row_places_spec h) fun m hm => spec_bind (Usize.mul_spec (x := m) (y := j) (by rw [hm]; omega)) fun n' en => ?_
    rw [hm] at en
    refine spec_bind (Usize.add_spec (x := n') (y := p) (by omega)) fun pos ep => ?_
    rw [en] at ep
    refine spec_bind (steps_spec h p) fun st hL => ?_
    have lp : low.pads.val.length = ρ.nP * ρ.K := by rw [← nats_length, hb, lb]
    refine spec_bind (vec_index low.pads pos (by omega)) fun x1 h1 => ?_
    have v1 : x1.val = b[ρ.nP * j.val + p.val]! := by rw [← hb, nats_at, h1, ep]
    have r1 : x1.val < ρ.steps p.val := by
      have := rb (ρ.nP * j.val + p.val) (by omega); rwa [← v1, Nat.mul_add_mod, Nat.mod_eq_of_lt hp] at this
    refine spec_bind (nibble_spec high.top.deref pos (by simp; omega)) fun x2 ⟨v2, r2⟩ => ?_
    rw [deref_val, hc, ep] at v2
    have r4 := ra.2 _ hp
    rw [Nat.mod_eq_of_lt hp] at r4
    generalize eL : ρ.steps p.val = L at *
    have m15 : L * x2.val ≤ L * 15 := Nat.mul_le_mul_left _ (by omega)
    refine spec_bind (U32.mul_spec (by rw [hL, U32.max_eq]; simp; omega)) fun x3 h3 => ?_
    replace h3 : x3.val = L * x2.val := by rw [h3, hL]; simp
    refine spec_bind (U32.add_spec (by rw [h3, U32.max_eq]; simp; omega)) fun pad hpad => ?_
    replace hpad : pad.val = x1.val + L * x2.val := by rw [hpad, h3]; simp
    refine spec_bind (vec_index sent p (by rw [← nats_length, ha]; omega)) fun x4 h4 => ?_
    have v4 : x4.val = a[p.val]! := by rw [← ha, nats_at, h4]
    refine spec_bind (U32.mul_spec (x := 16#u32) (by rw [hL, U32.max_eq]; simp; omega)) fun turn hturn => ?_
    replace hturn : turn.val = 16 * L := by rw [hturn, hL]; rfl
    refine spec_bind (U32.add_spec (by rw [hturn, U32.max_eq]; simp; omega)) fun x5 h5 => ?_
    replace h5 : x5.val = x4.val + 16 * L := by rw [h5, hturn]; simp
    refine spec_bind (U32.sub_spec (by omega)) fun x6 h6 => ?_
    refine spec_bind (U32.mul_spec (x := 16#u32) (by rw [hL, U32.max_eq]; simp; omega)) fun turn' hturn' => ?_
    replace hturn' : turn'.val = 16 * L := by rw [hturn', hL]; rfl
    refine spec_bind (U32.rem_spec _ (by omega)) fun x7 h7 => spec_bind (U32.div_spec _ (by omega)) fun d hd => ?_
    replace hd : d.val = (ρ.grid p.val).dA := by
      rw [hd, hL, cell, show 523776 = G from rfl, ← g3, Nat.mul_div_cancel_left _ (by omega)]
    have r7 : x7.val < 16 * L := by rw [h7, hturn']; exact Nat.mod_lt _ (by omega)
    have small : x7.val * d.val < q := by
      have := Nat.mul_le_mul_right d.val r7.le
      rw [hd, Nat.mul_assoc, g3] at this; rw [hd]; unfold G at this; unfold Common.q; omega
    refine spec_bind (U32.mul_spec (by rw [U32.max_eq]; unfold Common.q at small; omega)) fun x8 h8 => ?_
    refine spec_bind (alloc.vec.Vec.push_spec o x8 (by omega)) fun o' ho' => (spec_ok _).2 ⟨_, rfl, by simp [ho', o1], fun k hk => ?_⟩
    rw [ho', get_concat, o1]
    split
    · subst k
      refine ⟨h8 ▸ small, ?_⟩
      rw [h8, h7, h6.1, h5, hpad, hturn', hd, nth, nth, ← v4, ← v1, ← v2, eL]
      push_cast [Nat.cast_sub (show x1.val + L * x2.val ≤ x4.val + 16 * L by omega)]
      congr 1
      rw [← Int.add_emod_right (_ - _ - _)]; congr 1; ring
    · exact o2 k (by omega)
  · rintro it it' o e ho
    unfold respond.point_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hn ▸ ho⟩
theorem point_spec (C : Laws φ) (h : IsGroup gx g) (commit seeds : Slice U8) (lv : commit.val.length = 128 + g.ρ.K * g.ρ.lenA) {lo hi : Bytes}
    (hs : bytes seeds.val = lo ++ hi ∧ lo.length = 48 * g.ρ.T ∧ hi.length = 48 * g.ρ.T) (l j : Usize) (hl : l.val < g.ρ.T) (hj : j.val < g.ρ.K) :
    respond.point gx commit seeds l j ⦃ r =>
      let sent := g.ρ.decA (part (bytes commit.val) (128 + g.ρ.lenA * j.val) g.ρ.lenA)
      let low := g.low φ (l.val + 1) (part lo (48 * l.val) 48); let high := g.high φ (l.val + 1) (part hi (48 * l.val) 48)
      match r with
      | .Err _ => sent = none ∨ low = none ∨ high = none
      | .Ok v => ∃ a b c, sent = some a ∧ low = some b ∧ high = some c ∧ v.val.length = g.ρ.nP ∧ ∀ p < g.ρ.nP,
        (v.val[p]!).val < q ∧ ((v.val[p]!).val : ℤ) =
        (nth a p - nth b.2 (g.ρ.nP * j.val + p) - g.ρ.steps p * c.2.1 (g.ρ.nP * j.val + p)) % (16 * g.ρ.steps p) * (g.ρ.grid p).dA ⦄ := by
  have big := usize_big; have pv := pair_val; have sv := seed_val; have sz := h.row.sizes; have hT := h.row.t
  have ⟨_, _⟩ := sz.T; have ⟨_, _⟩ := sz.K; have ⟨_, _⟩ := sz.len
  obtain ⟨s0, l1, l2⟩ := hs
  have ls : seeds.val.length = 96 * g.ρ.T := by rw [← bytes_length, s0, List.length_append]; omega
  have jA : g.ρ.lenA * (j.val + 1) ≤ g.ρ.lenA * g.ρ.K := Nat.mul_le_mul_left _ hj
  have KA : g.ρ.lenA * g.ρ.K ≤ 2432 * 129 := Nat.mul_le_mul ‹_› ‹_›
  rw [Nat.mul_succ] at jA
  rw [Nat.mul_comm] at lv
  have cast : (UScalar.cast .U16 l).val = l.val := by scalar_tac
  unfold respond.point
  refine spec_bind (coarse_len_spec h.row) fun len hlen => ?_
  refine spec_bind (Usize.add_spec (x := gx.row.t) (y := l) (by omega)) fun tl etl => ?_
  refine spec_bind (Usize.mul_spec (x := view.SEED) (y := tl) (by rw [sv]; omega)) fun sec esec => ?_
  rw [sv] at esec
  refine spec_bind (Usize.mul_spec (x := len) (y := j) (by rw [hlen]; omega)) fun i e0 => ?_
  rw [hlen] at e0
  refine spec_bind (Usize.add_spec (x := view.PAIR) (y := i) (by omega)) fun i1 e1 => ?_
  refine spec_bind (Usize.add_spec (x := j) (y := 1#usize) (by simp; omega)) fun i2 e2 => ?_
  replace e2 : i2.val = j.val + 1 := e2
  refine spec_bind (Usize.mul_spec (x := len) (y := i2) (by rw [hlen, e2, Nat.mul_succ]; omega)) fun i3 e3 => ?_
  rw [hlen, e2, Nat.mul_succ] at e3
  refine spec_bind (Usize.add_spec (x := view.PAIR) (y := i3) (by omega)) fun i4 e4 => ?_
  refine spec_bind (slice_part commit i1 i4 g.ρ.lenA (by omega) (by omega)) fun s hs => ?_
  refine spec_bind (take_coarse_spec h.row s (by show s.val.length = _; rw [hs, part_length _ _ _ (by omega)])) fun r hr => ?_
  rw [hs, bytes_part, e1, e0, pv] at hr
  rcases gives_must hr with ⟨sent, a, rfl, ea, ha⟩ | ⟨_, rfl, ea⟩
  swap; · simp only [try_err, bind_tc_ok, passed_on]; exact (spec_ok _).2 (.inl ea)
  simp only [try_ok, bind_tc_ok, lift]
  refine spec_bind (U16.add_spec (y := 1#u16) (by rw [cast, U16.max_eq]; simp; omega)) fun i6 e6 => ?_
  replace e6 : i6.val = l.val + 1 := by rw [e6, cast]; rfl
  refine spec_bind (Usize.mul_spec (x := view.SEED) (y := l) (by rw [sv]; omega)) fun i7 e7 => ?_
  refine spec_bind (Usize.add_spec (x := l) (y := 1#usize) (by simp; omega)) fun i8 e8 => ?_
  replace e8 : i8.val = l.val + 1 := e8
  refine spec_bind (Usize.mul_spec (x := view.SEED) (y := i8) (by rw [sv]; omega)) fun i9 e9 => ?_
  rw [sv] at e7 e9
  refine spec_bind (slice_part seeds i7 i9 48 (by omega) (by omega)) fun s1 hs1 => ?_
  refine spec_bind (low_spec C h i6 s1 (by show s1.val.length = _; rw [hs1, part_length _ _ _ (by omega)])) fun r hr => ?_
  have p1 : part (lo ++ hi) (48 * l.val) 48 = part lo (48 * l.val) 48 := by
    rw [part, part, List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by rw [List.length_drop]; omega)]
  rw [hs1, bytes_part, s0, e6, e7, p1] at hr
  rcases gives_must hr with ⟨low, b, rfl, eb, -, hb⟩ | ⟨_, rfl, eb⟩
  swap; · simp only [try_err, bind_tc_ok, passed_on]; exact (spec_ok _).2 (.inr (.inl eb))
  simp only [try_ok, bind_tc_ok]
  refine spec_bind (U16.add_spec (y := 1#u16) (by rw [cast, U16.max_eq]; simp; omega)) fun i6 e6 => ?_
  replace e6 : i6.val = l.val + 1 := by rw [e6, cast]; rfl
  refine spec_bind (Usize.add_spec (x := sec) (y := view.SEED) (by omega)) fun i9 e9 => ?_
  refine spec_bind (slice_part seeds sec i9 48 (by omega) (by omega)) fun s2 hs2 => ?_
  refine spec_bind (high_spec C h i6 s2 (by show s2.val.length = _; rw [hs2, part_length _ _ _ (by omega)])) fun r hr => ?_
  have p2 : part (lo ++ hi) sec.val 48 = part hi (48 * l.val) 48 := by
    rw [part, part, show sec.val = lo.length + 48 * l.val by omega, ← List.drop_drop, List.drop_left]
  rw [hs2, bytes_part, s0, e6, p2] at hr
  rcases gives_must hr with ⟨high, c, rfl, ec, -, lt, hc, -⟩ | ⟨_, rfl, ec⟩
  swap; · simp only [try_err, bind_tc_ok, passed_on]; exact (spec_ok _).2 (.inr (.inr ec))
  simp only [try_ok, bind_tc_ok]
  have ⟨_, lb, rb⟩ := low_range h.row.1 eb
  refine spec_bind (row_places_spec h.row) fun _ _ => spec_bind (row_places_spec h.row) fun n hn => ?_
  exact spec_bind (point_loop_spec h.row j hj sent low high ha (decA_range ea) hb lb rb lt hc _ rfl n hn)
    fun o ho => (spec_ok _).2 ⟨a, b, c, ea, eb, ec, ho⟩

theorem modpm_congr {a b : ℤ} (h : (a : Fq) = b) : modpm a q = modpm b q := by
  rw [modpm, modpm, (ZMod.intCast_eq_intCast_iff' a b q).1 h]
theorem near_spec (h : IsGroup gx g) (fx : g.ρ.kind = .fixed) (pt : Slice U32) (lp : pt.val.length = g.ρ.nP)
    (hp : ∀ p < g.ρ.nP, (pt.val[p]!).val < q) (l : Usize) (hl : l.val < g.ρ.T) {c z} (hc : IsBall c z) (zs : Slice Poly) {Z}
    (hz : AllRed zs.val g.ρ.l ∧ vq zs.val g.ρ.l = modq (polys g.ρ.l Z)) : respond.near gx pt l c zs ⦃ r => r = true ↔
      ∀ p < g.ρ.nP, |modpm (entries (sub (g.A.times Z) (g.images[l.val]!.map (ringProduct (toRq z)))) p - (pt.val[p]!).val) q| ≤
        (g.ρ.grid p).hA * (g.ρ.grid p).dA + 1 + (g.ρ.P.tau - 1 : ℕ) * 2 ^ (g.ρ.nb2 - 10) ⦄ := by
  have hρ := h.row
  have hA : IsMatrix gx.a g.A := h.matrix.1
  have sz := hρ.sizes; have ⟨_, _⟩ := sz.h; have ⟨nb, _, _⟩ := sz.nb; have ⟨_, _⟩ := sz.L; have ⟨_, _, _⟩ := sz.k; have ⟨_, _, nP⟩ := sz.nP
  replace nb := nb fx
  have tau : g.ρ.P.tau - 1 ≤ 59 := by have := sz.shape; omega
  have ⟨_, _, w0⟩ := sz.L0; have ⟨_, _, _⟩ := sz.W; have cell := cell_val; have l0 := hρ.l0
  have dA : g.ρ.dA ≤ 65472 := by have := sz.steps.1; have := Nat.mul_le_mul_right g.ρ.dA (show 8 ≤ g.ρ.L by omega); unfold G at *; omega
  have dW : g.ρ.wide.dA ≤ 65472 := by have := Nat.mul_le_mul_right g.ρ.wide.dA (show 8 ≤ g.ρ.L0 by omega); unfold G at *; omega
  have hd : g.ρ.hA * g.ρ.dA ≤ 9 * 65472 := Nat.mul_le_mul ‹_› dA
  have hw : g.ρ.hW * g.ρ.wide.dA ≤ 9 * 65472 := Nat.mul_le_mul ‹_› dW
  have cast : (UScalar.cast .U32 gx.row.ha).val = g.ρ.hA := by have := hρ.ha; scalar_tac
  have cast' : (UScalar.cast .U32 gx.row.hw).val = g.ρ.hW := by have := hρ.hw; scalar_tac
  unfold respond.near
  simp only [bind_tc_ok, lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  refine spec_bind (k2_spec hρ) fun k2 hk2 => spec_bind (zero_rows _) fun w ⟨lw, _⟩ => spec_bind (row_terms_spec hρ) fun tm htm => ?_
  rw [hk2] at lw
  have ct : (UScalar.cast .U32 tm).val = g.ρ.P.tau - 1 := by scalar_tac
  refine spec_bind (U32.sub_spec (y := 10#u32) (by rw [hρ.nb2]; simpa)) fun i4 h4 => ?_
  replace h4 : i4.val = g.ρ.nb2 - 10 := by rw [h4.1, hρ.nb2]; rfl
  have p5 : 2 ^ i4.val ≤ 2 ^ 5 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have p6 : (g.ρ.P.tau - 1) * 2 ^ i4.val ≤ 59 * 2 ^ 5 := Nat.mul_le_mul tau p5
  refine spec_bind (Pₘ := fun s : U32 => s.val = (g.ρ.P.tau - 1) * 2 ^ i4.val) ?_ fun i5 h5 => ?_
  · step as ⟨s, hs, _⟩
    rw [hs, ct, Nat.shiftLeft_eq, U32.size, U32.numBits]; exact Nat.mod_eq_of_lt (by simp; omega)
  refine spec_bind (U32.add_spec (x := 1#u32) (by rw [h5, U32.max_eq]; simp; omega)) fun key hkey => ?_
  replace hkey : key.val = 1 + (g.ρ.P.tau - 1) * 2 ^ i4.val := by rw [hkey, h5]; rfl
  refine spec_bind (U32.div_spec _ (by omega)) fun d' ed' => ?_
  replace ed' : d'.val = g.ρ.wide.dA := by rw [ed', l0, cell, show 523776 = G from rfl, ← w0, Nat.mul_div_cancel_left _ (by omega)]
  refine spec_bind (U32.mul_spec (by rw [cast', ed', U32.max_eq]; omega)) fun i1 h1 => ?_
  rw [cast', ed'] at h1
  refine spec_bind (U32.add_spec (by rw [h1, hkey, U32.max_eq]; omega)) fun wide hwide => ?_
  refine spec_bind (coarse_step_spec hρ) fun d ed => spec_bind (U32.mul_spec (by rw [cast, ed, U32.max_eq]; omega)) fun i2 h2 => ?_
  rw [cast, ed] at h2
  refine spec_bind (U32.add_spec (by rw [h2, hkey, U32.max_eq]; omega)) fun other hother => ?_
  have bound (p : ℕ) : (if p < 256 then wide else other).val =
      (g.ρ.grid p).hA * (g.ρ.grid p).dA + 1 + (g.ρ.P.tau - 1) * 2 ^ (g.ρ.nb2 - 10) := by
    unfold RimeCappedLevers.Row.grid
    split
    · rw [hwide, h1, hkey, h4, ← Nat.add_assoc]; rfl
    · rw [hother, h2, hkey, h4, ← Nat.add_assoc]
  refine spec_bind (Mldsa.times_spec gx.a g.A zs w.slice hA hz.1 (by exact lw.ge)) fun w1 ⟨r1, v1, l1, _⟩ => ?_
  rw [hz.2] at v1
  have l1 : w1.val.length = g.ρ.k := l1.trans lw
  have lg : g.images.length = g.ρ.T := h.images.1.trans (if_pos fx)
  have li : gx.images.val.length = g.ρ.T := h.images.2.length_eq.trans lg
  have ⟨m1, m2, m3⟩ := (List.forall₂_iff_get.1 h.images.2).2 l.val (by omega) (by omega)
  simp only [List.get_eq_getElem] at m1 m2 m3
  rw [← getElem!_pos gx.images.val l.val (by omega)] at m1 m2 m3
  rw [← getElem!_pos g.images l.val (by omega)] at m3
  refine spec_bind (Pₘ := fun o : alloc.vec.Vec Poly => o.val.length = g.ρ.k ∧ ∀ k < g.ρ.k, Red o.val[k]! ∧
    rq o.val[k]! = Vector.zipWith (· - ·) (rq w1.val[k]!) (ringProduct (rq c) (rq (gx.images.val[l.val]!).val[k]!))) ?_ fun w2 ⟨l2, v2⟩ => ?_
  · unfold respond.near_loop0
    have ln : (alloc.vec.Vec.len (⟨w1⟩ : alloc.vec.Vec Poly)).val = g.ρ.k := (vec_len_val _).trans l1
    refine spec_mono (fill_list (fun o : alloc.vec.Vec Poly => o.val) _ (fun k (o : Poly) => Red o ∧
      rq o = Vector.zipWith (· - ·) (rq w1.val[k]!) (ringProduct (rq c) (rq (gx.images.val[l.val]!).val[k]!))) _ _ ⟨w1⟩ (by simp)
      (ln.trans l1.symm).le ?_ ?_) fun o ho => ⟨ho.1.trans l1, fun k hk => ho.2.1 k (by simp) (by omega)⟩
    · intro k it it' o _ hk e lo _ ho
      have lo : o.val.length = g.ρ.k := lo.trans l1
      have ho : o.val[k.val]! = w1.val[k.val]! := ho _ (.inr le_rfl)
      have hk : k.val < g.ρ.k := by omega
      unfold respond.near_loop0.body
      simp only [e, bind_tc_ok]
      refine spec_bind (Signed.vec_write o k (by omega)) ?_
      rintro ⟨y, back⟩ ⟨hy, hb⟩
      refine spec_bind (vec_index gx.images l (by omega)) fun im him =>
        spec_bind (vec_index im k (by rw [him]; exact hk.trans_eq m1.symm)) fun y1 h1 => ?_
      rw [him] at h1
      refine spec_bind (Mldsa.multiply_spec c y1 hc.1 (h1 ▸ m2.2 _ hk)) fun y2 ⟨p1, p2⟩ => ?_
      refine spec_bind (Mldsa.sub_assign_spec y y2 (by rw [hy, ho]; exact r1.2 _ hk) p1) fun y3 ⟨q1, q2⟩ =>
        (spec_ok _).2 ⟨_, y3, ⟨q1, by rw [q2, p2, hy, ho, h1]⟩, hb _, rfl⟩
    · intro it it' o e
      simp [respond.near_loop0.body, e]
  generalize hW : sub (g.A.times Z) (g.images[l.val]!.map (ringProduct (toRq z))) = W
  have ent (p : ℕ) (hp : p < g.ρ.nP) : entries W p = ((w2.val[p / 256]!).val[p % 256]!).val := by
    have k6 : p / 256 < g.ρ.k := by omega
    have i256 : p % 256 < 256 := by omega
    have : W[p / 256] = rq w2.val[p / 256]! := by
      rw [(v2 _ k6).2, ← hW, sub, Vector.getElem_zipWith, Vector.getElem_map, ← m3, Matrix.times, ← v1, Mldsa.vq_getElem, Mldsa.vq_getElem, hc.2.1]
    rw [entries, getElem!_pos W _ k6, this, getElem!_pos (rq _) _ i256, rq_at _ i256, ZMod.val_cast_of_lt ((v2 _ k6).1 _ i256)]
  have ln : pt.len.val = g.ρ.nP := by simpa using lp
  refine spec_mono (P₀ := fun f : Bool => f = true ↔ true = true ∧ ∀ p, (0#usize).val ≤ p → p < pt.len.val →
    (modpm (entries W p - (pt.val[p]!).val) q).natAbs ≤ (if p < 256 then wide else other).val) ?_ fun f hf => ?_
  · unfold respond.near_loop1
    refine all_loop _ _ _ _ _ (by simp) ?_ ?_
    · intro p it it' f _ hp' e
      have hp' : p.val < g.ρ.nP := by omega
      unfold respond.near_loop1.body
      simp only [e, bind_tc_ok]
      refine spec_bind (div_spec p) fun i hi => spec_bind (vec_index w2 i (by omega)) fun y hy => spec_bind (rem_spec p) fun i1 hi1 => ?_
      refine spec_bind (Mldsa.read_spec y i1 (by show _ < 256; omega)) fun x2 h2 => spec_bind (slice_index pt p (by omega)) fun x3 h3 => ?_
      have e2 : x2.val = entries W p.val := by rw [ent _ hp', h2, hy, hi, hi1]
      refine spec_bind (Mldsa.sub_spec x2 x3 (by rw [h2, hy]; exact (v2 _ (by omega)).1 _ (by omega)) (h3 ▸ hp _ hp')) fun x4 ⟨s1, s2⟩ => ?_
      refine spec_bind (Mldsa.centre_spec x4 s1) fun x5 h5 => spec_bind (Mldsa.size_spec x5) fun x6 h6 => ?_
      refine spec_bind (Pₘ := fun u : U32 => u = if p.val < 256 then wide else other) ?_ fun u hu => (spec_ok _).2 ⟨_, rfl, ?_⟩
      · split <;> rename_i d
        · exact (spec_ok _).2 (if_pos (by scalar_tac)).symm
        · exact (spec_ok _).2 (if_neg (by scalar_tac)).symm
      rw [Bool.and_eq_true, decide_eq_true_eq, ← e2, ← h3, ← modpm_congr (a := x4.val) (by push_cast; exact s2), ← h5, ← h6, ← hu]; rfl
    · intro it it' f e
      simp [respond.near_loop1.body, e]
  rw [ln] at hf
  refine hf.trans ⟨fun z p h' => ?_, fun z => ⟨rfl, fun p _ h' => ?_⟩⟩
  · have := z.2 p (Nat.zero_le _) h'
    rw [Int.abs_eq_natAbs]; rw [bound] at this; exact_mod_cast this
  · have := z p h'
    rw [Int.abs_eq_natAbs] at this; rw [bound]; exact_mod_cast this
theorem close_spec (C : Laws φ) (h : IsGroup gx g) (fx : g.ρ.kind = .fixed) (commit seeds : Slice U8)
    (lv : commit.val.length = 128 + g.ρ.K * g.ρ.lenA) {lo hi : Bytes}
    (hs : bytes seeds.val = lo ++ hi ∧ lo.length = 48 * g.ρ.T ∧ hi.length = 48 * g.ρ.T) (l j : Usize) (hl : l.val < g.ρ.T) (hj : j.val < g.ρ.K)
    {c z} (hc : IsBall c z) (b : Slice U8) (hb : b.val.length = 1 + 608 * g.ρ.l) : respond.close gx commit seeds l j c b ⦃ r => r = true ↔
      g.Near φ (bytes commit.val) (part lo (48 * l.val) 48) (part hi (48 * l.val) 48) l.val j.val z (bytes b.val) ⦄ := by
  have ne : bytes b.val ≠ [0] := fun e => by have := congrArg List.length e; have := h.row.sizes.k; simp at *; omega
  unfold respond.close Group.Near
  simp only [fx, ne, ne_eq, not_false_eq_true, forall_const]
  refine spec_bind (point_spec C h commit seeds lv hs l j hl hj) fun r hr => ?_
  cases r with
  | Err e =>
    exact (spec_ok _).2 ⟨fun z => absurd z (by simp), fun ⟨_, p1, _, p2, _, p3, _⟩ => by
      rcases hr with e | e | e <;> [rw [e] at p1; rw [e] at p2; rw [e] at p3] <;> contradiction⟩
  | Ok pt =>
  obtain ⟨a1, a2, a3, e1, e2, e3, lp, hp⟩ := hr
  simp only [e1, e2, e3, Option.mem_def, Option.some.injEq, exists_eq_left']
  refine spec_bind (clear_spec h.row b hb) fun zs hz => ?_
  have hz' := (hz.mod_q (f := Group.opened (bytes b.val)) fun p _ => ⟨Int.emod_lt_of_pos _ (by decide), ZMod.intCast_mod _ _⟩).2
  refine spec_mono (near_spec h fx pt.deref (by simpa using lp) (by rw [deref_val]; exact fun p h => (hp p h).1) l hl hc _
    (by rw [deref_val]; exact hz')) fun r hr => ?_
  rw [hr, deref_val]
  exact forall₂_congr fun p h => by rw [(hp p h).2]; rfl
theorem far_spec (C : Laws φ) (h : IsGroup gx g) (commits : Slice (alloc.vec.Vec U8))
    (hc : commits.length = g.ρ.T ∧ ∀ b ∈ owned commits.val, b.length = 128 + g.ρ.K * g.ρ.lenA) (seeds : Slice U8) {lo hi : Bytes}
    (hs : bytes seeds.val = lo ++ hi ∧ lo.length = 48 * g.ρ.T ∧ hi.length = 48 * g.ρ.T) (j : Usize) (hj : j.val < g.ρ.K) {c z}
    (hz : IsBall c z) (v : Slice (alloc.vec.Vec U8)) (hv : v.length = g.ρ.T ∧ ∀ b ∈ owned v.val, g.Framed b) :
    respond.far gx commits seeds j c v ⦃ f => f.val = least (fun l => g.Near φ (owned commits.val)[l - 1]! (part lo (48 * (l - 1)) 48)
      (part hi (48 * (l - 1)) 48) (l - 1) j.val z (owned v.val)[l - 1]!) g.ρ.T ⦄ := by
  have big := v.property
  have lv : v.val.length = g.ρ.T := hv.1
  have lc : commits.val.length = g.ρ.T := hc.1
  have li : gx.images.len.val = if g.ρ.kind = .fixed then g.ρ.T else 0 := (vec_len_val _).trans (h.images.2.length_eq.trans h.images.1)
  unfold respond.far respond.far_loop
  refine index_loop _ (fun k (f : Usize) => f.val = least (fun l => g.Near φ (owned commits.val)[l - 1]! (part lo (48 * (l - 1)) 48)
    (part hi (48 * (l - 1)) 48) (l - 1) j.val z (owned v.val)[l - 1]!) k) _ _ _ _ (by simp) rfl ?_ ?_
  · intro l it it' f hl e hf
    have fx : g.ρ.kind = .fixed := by by_contra c; rw [if_neg c] at li; omega
    rw [if_pos fx] at li
    have hl : l.val < v.val.length := by omega
    unfold respond.far_loop.body
    simp only [e, bind_tc_ok]
    split <;> rename_i d
    swap; · exact (spec_ok _).2 ⟨_, rfl, least_keep hf (.inl d)⟩
    refine spec_bind (slice_index v l hl) fun y hy => ?_
    have ey : (owned v.val)[l.val + 1 - 1]! = bytes y.val := by rw [Nat.add_sub_cancel, owned_get _ hl, hy]
    have ly := hv.2 _ (get_mem (j := l.val + 1 - 1) (by rwa [owned_length]))
    simp only [ey, Group.Framed, fx, bytes_length] at ly
    split <;> rename_i d'
    · have ly : y.val.length = 1 + 608 * g.ρ.l := (ly.resolve_right fun e => by
        have : y.val.length = 1 := by simpa using congrArg List.length e
        scalar_tac).1
      refine spec_bind (slice_index commits l (by omega)) fun u hu => spec_bind (slice_index v l hl) fun y' hy' => ?_
      rw [← hy] at hy'; subst hy'
      have eu : (owned commits.val)[l.val]! = bytes u.val := by rw [owned_get _ (by omega), hu]
      have lu := hc.2 _ (get_mem (j := l.val) (by rw [owned_length]; omega))
      rw [eu, bytes_length] at lu
      refine spec_bind (close_spec C h fx u.deref seeds (by simpa using lu) hs l j (by omega) hj hz y'.deref (by simpa using ly)) fun b hb => ?_
      rw [deref_val, deref_val, ← ey, ← eu] at hb
      split <;> rename_i d''
      · exact (spec_ok _).2 ⟨_, rfl, least_keep hf (.inr (hb.1 d''))⟩
      · refine spec_bind (Usize.add_spec (x := l) (y := 1#usize) (by simp; omega)) fun n hn => (spec_ok _).2 ⟨_, rfl, ?_⟩
        rw [least_succ, if_pos ⟨by rw [← hf, d]; rfl, fun z => d'' (hb.2 z)⟩]; exact hn
    · refine (spec_ok _).2 ⟨_, rfl, least_keep hf (.inr fun _ z => absurd (ey.trans (ly.resolve_left fun c => d' ?_)) z)⟩
      have := c.1; have := h.row.sizes.k
      scalar_tac
  · intro it it' f e hf
    unfold respond.far_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    by_cases fx : g.ρ.kind = .fixed
    · rwa [li, if_pos fx] at hf
    · exact hf.trans ((least_all (fun _ c => absurd c fx) _).trans (least_all (fun _ c => absurd c fx) _).symm)
end Refine.RimeEarned.Resp
