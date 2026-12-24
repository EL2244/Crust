import Refine.NunatakCores.Proof.Batch.Ring.Base
/-! # Differences and the shared part -/
noncomputable section
namespace Refine.NunatakCores.Prep
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Classical
open nunatak_cores.profile (Profile Form Roles)
open nunatak_cores.layout (Origin)
open Refine.NunatakCores.Proof
open Fips204 (Rq ntt)
open Refine.Mldsa (IsMatrix AllRed vq rq)

theorem copy32 (s : Slice U32) : alloc.slice.Slice.to_vec core.clone.CloneU32 s ⦃ r => r.val = s.val ⦄ := by
  refine spec_mono (alloc.slice.Slice.to_vec_spec _ s fun _ _ => rfl) fun r h => ?_
  rw [h]; rfl
/-- The words of a vector from place a on, and their way back. -/
theorem tail_at (v : alloc.vec.Vec U32) (a : Usize) {n : ℕ} {f : ℕ → Fq} (h : At v.val n f) (ha : a.val ≤ n) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice U32) v ⟨a⟩ ⦃ s back => At s.val (n - a.val) (fun i => f (a.val + i)) ∧
      ∀ (s' : Slice U32) g, At s'.val (n - a.val) g → At (back s').val n fun i => if i < a.val then f i else g (i - a.val) ⦄ := by
  have hn := h.1
  unfold alloc.vec.Vec.index_mut
  refine spec_bind (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec ⟨a⟩ v.slice (show a.val ≤ v.val.length by omega)) ?_
  rintro ⟨s, back⟩ ⟨e, -, eb⟩
  refine (spec_ok _).2 ⟨(show s.val = v.val.drop a.val from e) ▸ h.drop _, fun s' g hs => ?_⟩
  have e1 : (⟨back s'⟩ : alloc.vec.Vec U32).val = v.val.setSlice! a.val s'.val := eb s'
  have e2 : v.val.setSlice! a.val s'.val = v.val.take a.val ++ s'.val := by
    have := hs.1
    simp only [List.setSlice!]
    rw [show min s'.val.length (v.val.length - a.val) = s'.val.length by omega, List.take_length,
      List.drop_of_length_le (by omega), List.append_nil]
  have := (h.take ha).append hs
  rw [show a.val + (n - a.val) = n by omega, ← e2, ← e1] at this
  exact this
theorem signed_cast {r : U32} {x : ℤ} (h : (r.val : ℤ) = x % (Common.q : ℕ)) : r.val < q ∧ (r.val : Fq) = (x : Fq) := by
  have h' : (r.val : ℤ) = x % 8380417 := h
  refine ⟨by show r.val < 8380417; omega, ?_⟩
  rw [← Int.cast_natCast, h']
  exact ZMod.intCast_mod x q
theorem g_val : profile.G.val = 523776 := by unfold profile.G; rfl
theorem range_at {v : List profile.Range} {n : ℕ} {f : ℕ → Ranges} (h : v.map ranges = (List.range n).map f) {l : ℕ} (hl : l < n) :
    ∃ h' : l < v.length, ranges v[l] = f l := by
  have e : v.length = n := by simpa using congrArg List.length h
  refine ⟨by omega, ?_⟩
  have := List.getElem_of_eq h (i := l) (by simpa using e ▸ hl)
  simpa using this

/-! ## Differences -/
theorem shifted_spec (out : alloc.vec.Vec U32) (m c : Usize) (hr : Red out.val) (h1 : m.val + 4 ≤ c.val) (h2 : c.val - m.val - 4 ≤ 8) :
    batch.differences_loop0 ⟨0#usize, out.len⟩ m c out ⦃ r => nats r.val = (nats out.val).map (· * 2 ^ (c.val - m.val - 4)) ⦄ := by
  unfold batch.differences_loop0
  refine index_loop _ (fun k (x : alloc.vec.Vec U32) => x.val.length = out.val.length ∧ ∀ i < out.val.length,
    (x.val[i]!).val = if i < k then (out.val[i]!).val * 2 ^ (c.val - m.val - 4) else (out.val[i]!).val) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro l it it' x hl e ⟨h, h'⟩
    have hl : l.val < out.val.length := by simpa using hl
    unfold batch.differences_loop0.body
    simp only [e, bind_tc_ok]
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨y, back, hy, hb⟩
    step as ⟨z, hz, _⟩
    refine ⟨_, rfl, by simp [hb, h], fun i hi => ?_⟩
    have y1 : y.val = (out.val[l.val]!).val := by rw [hy, ← getElem!_pos x.val _ (by omega), h' _ hl, if_neg (by omega)]
    have y2 := red_get hr l.val
    have p8 : 2 ^ i3.val ≤ 2 ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
    have z1 : z.val = y.val * 2 ^ i3.val := by
      have : y.val * 2 ^ i3.val < 2 ^ 32 := lt_of_le_of_lt (Nat.mul_le_mul (y1 ▸ y2.le) p8) (by decide)
      rw [hz, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by simpa [U32.size, U32.numBits] using this)]
    rw [hb, alloc.vec.Vec.set_val_eq, getElem!_pos _ i (by simp; omega), List.getElem_set]
    by_cases c' : l.val = i
    · rw [if_pos c', if_pos (by omega), z1, y1, c', e3, e2]
    · rw [if_neg c', ← getElem!_pos x.val i (by omega), h' i hi]; split_ifs <;> first | rfl | omega
  · rintro it it' x e ⟨h, h'⟩
    unfold batch.differences_loop0.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, List.ext_getElem (by simp [h]) fun i h1 h2 => ?_⟩
    have hi : i < out.val.length := by simpa using h2
    rw [← getElem!_pos _ i h1, nats_get, h' i hi, if_pos (by simpa using hi), List.getElem_map, ← getElem!_pos _ i (by simpa using hi), nats_get]

theorem centres_spec {p : Profile} (hp : Row p) (first : alloc.vec.Vec profile.Range) (v : alloc.vec.Vec U32) (hv : v.val = [])
    (h : first.val.map ranges = (List.range 1280).map (atNonce p)) :
    batch.differences_loop1 ⟨0#usize, profile.NONCE⟩ first v ⦃ r => At r.val 1280 fun l => (((atNonce p l).centres.1 - G : ℤ) : Fq) ⦄ := by
  unfold batch.differences_loop1
  refine index_loop _ (fun k (x : alloc.vec.Vec U32) => At x.val k fun l => (((atNonce p l).centres.1 - G : ℤ) : Fq)) _ _ _ _ (by simp)
    ⟨by simp [hv], by simp⟩ ?_ ?_
  · intro l it it' x hl e hx
    rw [nonce_val] at hl
    obtain ⟨hl', er⟩ := range_at h hl
    have small := (hp.atNonce_small hl).2.2.2.2.1
    have hx1 := hx.1
    have := @usize_big
    have := g_val
    unfold batch.differences_loop1.body
    simp only [e, bind_tc_ok]
    step as ⟨r, hr⟩
    have e1 : r.centres.1.val = (atNonce p l.val).centres.1 := by rw [← er, hr]; rfl
    rw [abs_lt] at small
    show (r.centres.1 - profile.G >>= _) ⦃ _ ⦄
    step as ⟨i1, h1⟩
    refine spec_bind (Mldsa.reduce_signed_spec i1 (by omega)) fun i2 h2 => ?_
    obtain ⟨a1, a2⟩ := signed_cast h2
    step as ⟨x', hx'⟩
    refine ⟨_, rfl, ?_⟩
    rw [hx']
    refine (hx.append (w := [i2]) (m := 1) (g := fun _ => (i2.val : Fq)) ⟨rfl, fun i hi => ?_⟩).congr fun i hi => ?_
    · obtain rfl : i = 0 := by omega
      exact ⟨a1, rfl⟩
    · split_ifs with c
      · rfl
      · rw [a2, h1, e1, g_val, show i = l.val by omega]
  · intro it it' x e hx
    unfold batch.differences_loop1.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, nonce_val ▸ hx⟩

theorem offsets_spec {p : Profile} (hp : Row p) (second : alloc.vec.Vec profile.Range) (out : alloc.vec.Vec U32) (k : Usize) {n : ℕ} {f : ℕ → Fq}
    (h : second.val.map ranges = (List.range 1536).map (atCore p)) (ho : At out.val n f) (hk : 1536 * (k.val + 1) ≤ n) :
    batch.differences_loop2_loop0 ⟨0#usize, profile.CORE⟩ out second k ⦃ r => At r.val n fun i =>
      if i / 1536 = k.val then f i + ((γ₂ - (atCore p (i % 1536)).centres.2 : ℤ) : Fq) else f i ⦄ := by
  unfold batch.differences_loop2_loop0
  refine index_loop _ (fun j (x : alloc.vec.Vec U32) => At x.val n fun i =>
    if i / 1536 = k.val ∧ i % 1536 < j then f i + ((γ₂ - (atCore p (i % 1536)).centres.2 : ℤ) : Fq) else f i) _ _ _ _ (by simp)
    (ho.congr (by simp)) ?_ ?_
  · intro l it it' x hl e hx
    rw [core_val] at hl
    obtain ⟨hl', er⟩ := range_at h hl
    have small := (hp.atCore_small l.val).2.2.2.2.2
    have hx1 := hx.1
    have hmax := x.property
    have := core_val
    have := g_val
    unfold batch.differences_loop2_loop0.body
    simp only [e, bind_tc_ok]
    step as ⟨i, hi⟩
    rw [core_val] at hi
    step as ⟨i1, h1⟩
    step as ⟨y, hy⟩
    step as ⟨i3, h3⟩
    step as ⟨r, hr⟩
    have e1 : r.centres.2.val = (atCore p l.val).centres.2 := by rw [← er, hr]; rfl
    have e3 : i3.val = 261888 := by rw [h3, g_val]; rfl
    rw [abs_lt] at small
    show (i3 - r.centres.2 >>= _) ⦃ _ ⦄
    step as ⟨i5, h5⟩
    refine spec_bind (Mldsa.reduce_signed_spec i5 (by omega)) fun i6 h6 => ?_
    obtain ⟨a1, a2⟩ := signed_cast h6
    obtain ⟨y1, y2⟩ := hx.get (i := i1.val) (hi := by omega)
    refine spec_bind (Mldsa.add_spec y i6 (hy ▸ y1) a1) fun u ⟨u1, u2⟩ => ?_
    step as ⟨i8, h8⟩
    rw [core_val] at h8
    step as ⟨i9, h9⟩
    step as ⟨_, back, _, hb⟩
    refine ⟨_, rfl, ?_⟩
    rw [hb, alloc.vec.Vec.set_val_eq]
    refine (hx.set u1 u2).congr fun j _ => ?_
    by_cases c : j = i9.val
    · rw [if_pos c, if_pos (by omega), hy, y2, if_neg (by omega), a2, h5, e3, e1, show j % 1536 = l.val by omega, show i1.val = j by omega]
    · rw [if_neg c]; split_ifs <;> first | rfl | omega
  · intro it it' x e hx
    unfold batch.differences_loop2_loop0.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, hx.congr fun i _ => ?_⟩
    have := core_val
    split_ifs <;> first | rfl | omega

@[step] theorem differences_spec (W : Words64) (group : key.Group) (reply : Slice U32) (g : Slice U8) (n : ℕ) (hf : FitGroup group) (hn : n ≤ 64)
    (hl : reply.val.length = n * 1536) (hr : Red reply.val) (hg : g.val.length = n * 1280) :
    batch.differences group reply g ⦃ r => nats r.val = differences group.profile (matrix group) (reply.val.map res) (nats g.val) ∧
      (group.profile.form = .Exact → Red r.val) ⦄ := by
  have hp := hf.row
  unfold batch.differences
  refine spec_bind (copy32 reply) fun out ho => spec_bind (formEq_spec _ _) fun b hb => ?_
  split
  · rename_i c
    have c := hb.1 c
    obtain ⟨c1, c2, -⟩ := hp.coarse c
    have := hp.digits
    refine spec_mono (shifted_spec out _ _ (ho ▸ hr) c2 (by omega)) fun r h => ⟨?_, fun e => by simp [c] at e⟩
    rw [h, differences, if_pos c, ho, nats, List.map_map, List.map_map]
    exact List.map_congr_left fun x hx => by simp only [Function.comp, res, ZMod.val_natCast, Nat.mod_eq_of_lt (hr x hx)]
  · rename_i c
    have c : ¬ group.profile.form = .Coarse := fun e => c (hb.2 e)
    refine spec_bind (places_spec W hp) ?_
    rintro ⟨first, second⟩ ⟨h1, h2⟩
    refine spec_bind (centres_spec hp first _ rfl h1) fun centres hc => ?_
    have := core_val
    have := nonce_val
    have := @usize_big
    step as ⟨m, hm⟩
    have hm : m.val = n := by rw [hm, core_val, vec_len_val, ho, hl]; omega
    let add (i : ℕ) : Fq := place (mulA (matrix group) (byPlace 5 fun l => eighth * ((nats g.val)[1280 * (i / 1536) + l]! : ℕ) +
      (((atNonce group.profile l).centres.1 - G : ℤ) : Fq))) (i % 1536) + ((γ₂ - (atCore group.profile (i % 1536)).centres.2 : ℤ) : Fq)
    refine spec_mono (P₀ := fun r : alloc.vec.Vec U32 => At r.val (n * 1536) fun i => res reply.val[i]! + add i) ?_ fun r h => ⟨?_, fun _ => h.red⟩
    · unfold batch.differences_loop2
      refine index_loop _ (fun k (x : alloc.vec.Vec U32) => At x.val (n * 1536) fun i =>
        if i / 1536 < k then res reply.val[i]! + add i else res reply.val[i]!) _ _ _ _ (by simp) (by rw [ho, ← hl]; exact (At.of hr).congr fun i _ => (if_neg (by simp)).symm) ?_ ?_
      · intro k it it' x hk e hx
        rw [hm] at hk
        unfold batch.differences_loop2.body
        simp only [e, bind_tc_ok]
        step as ⟨i, hi⟩
        step as ⟨s, hs, ls⟩
        step as ⟨i1, h1'⟩
        rw [nonce_val] at hi
        rw [core_val] at h1'
        refine spec_bind (tail_at x i1 hx (by omega)) ?_
        rintro ⟨s2, back⟩ ⟨t1, t2⟩
        refine spec_bind (add_rounding_at _ s _ s2 (fun l => (atNonce group.profile l).centres.1 - G) hf.matrix.2 (by rw [hs]; simp; omega)
          (by simp [hc.1]) (by simpa using hc.red) (fun l hl => by simpa using (hc.2 l hl).2) (by omega) t1) fun s3 t3 => ?_
        refine spec_bind (offsets_spec hp second _ k h2 (t2 s3 _ t3) (by omega)) fun x' hx' => ?_
        refine (spec_ok _).2 ⟨_, rfl, hx'.congr fun j hj => ?_⟩
        by_cases c1 : j / 1536 = k.val
        · rw [if_pos c1, if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega), show i1.val + (j - i1.val) = j by omega,
            show j - i1.val = j % 1536 by omega, add_assoc]
          refine congrArg (fun w => _ + (place (mulA _ w) _ + _)) (byPlace_congr fun l hl => ?_)
          rw [hs, nats_get, getElem!_pos _ l (by simp; omega), List.getElem_drop, getElem!_pos g.val _ (by omega)]
          simp only [c1, hi]
        · rw [if_neg c1]
          by_cases c2 : j < i1.val
          · rw [if_pos c2, if_pos (by omega), if_pos (by omega)]
          · rw [if_neg c2, if_neg (by omega), show i1.val + (j - i1.val) = j by omega, if_neg (by omega), if_neg (by omega)]
      · intro it it' x e hx
        unfold batch.differences_loop2.body
        simp only [e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, hx.congr fun i hi => if_pos (by omega)⟩
    · have l1 : (rounding (matrix group) (nats g.val) fun l => (atNonce group.profile l).centres.1 - G).length = n * 1536 := by
        rw [rounding_length, nats_length, hg]; simp
      rw [differences, if_neg c]
      refine List.ext_getElem (by simp [h.1, l1, hl]) fun i i1 i2 => ?_
      have hi : i < n * 1536 := by simpa [h.1] using i1
      rw [List.getElem_mapIdx, ← getElem!_pos _ i i1, nats_get, ← getElem!_pos (plus _ _) i (by simp [l1, hl, hi]),
        plus_get _ _ (by simp [hl, hi]) (by omega), rounding_get _ _ _ (by rw [← rounding_length, l1]; exact hi), map_res_get, add_assoc,
        ← show res r.val[i]! = res reply.val[i]! + add i from (h.2 i hi).2, res, ZMod.val_natCast, Nat.mod_eq_of_lt (h.2 i hi).1]

/-! ## The shared part -/
theorem less_core (z z1 : zeroize.Zeroizing (alloc.vec.Vec U32)) {n : ℕ} {f g : ℕ → Fq} (h : At z.val.val n f) (h1 : At z1.val.val n g) :
    batch.Batch.share_part_loop0 ⟨0#usize, z.val.len⟩ z z1 ⦃ r => At r.val.val n fun i => g i - sixteenth * f i ⦄ := by
  have hn := h.1
  unfold batch.Batch.share_part_loop0
  refine index_loop _ (fun k (x : zeroize.Zeroizing (alloc.vec.Vec U32)) => At x.val.val n fun i => if i < k then g i - sixteenth * f i else g i)
    _ _ _ _ (by simp) (h1.congr (by simp)) ?_ ?_
  · intro l it it' x hl e hx
    have hl : l.val < n := by simpa [hn] using hl
    have hx1 := hx.1
    unfold batch.Batch.share_part_loop0.body
    simp only [e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    step as ⟨y, hy⟩
    step as ⟨w, hw⟩
    obtain ⟨y1, y2⟩ := hx.get (i := l.val) (hi := by omega)
    obtain ⟨w1, w2⟩ := h.get (i := l.val) (hi := by omega)
    refine spec_bind (Mldsa.mul_spec w _ (hw ▸ w1) (by rw [sixteenth_val]; decide)) fun u ⟨u1, u2⟩ => ?_
    refine spec_bind (Mldsa.sub_spec y u (hy ▸ y1) u1) fun t ⟨t1, t2⟩ => ?_
    step as ⟨_, back, _, hb⟩
    refine ⟨_, rfl, ?_⟩
    rw [hb, alloc.vec.Vec.set_val_eq]
    refine (hx.set t1 t2).congr fun k _ => ?_
    by_cases c : k = l.val
    · rw [if_pos c, if_pos (by omega), hy, y2, if_neg (by omega), u2, hw, w2, sixteenth_val, ← sixteenth_eq, c, mul_comm]
    · rw [if_neg c]; split_ifs <;> first | rfl | omega
  · intro it it' x e hx
    unfold batch.Batch.share_part_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hx.congr fun i hi => if_pos (by simpa [hn] using hi)⟩
/-- The five polynomials hold f by place. -/
def Five (v : Array Mldsa.Poly 5#usize) (f : ℕ → Fq) : Prop := ∀ l < 1280, wordAt v.val l < q ∧ (wordAt v.val l : Fq) = f l
theorem Five.red {v f} (h : Five v f) : AllRed v.val 5 := allUnder_iff.2 ⟨v.property.ge, fun l hl => (h l hl).1⟩
theorem Five.vq {v f} (h : Five v f) : vq v.val 5 = byPlace 5 f := by rw [vq_eq]; exact byPlace_congr fun l hl => (h l hl).2
theorem eighths (z : zeroize.Zeroizing (alloc.vec.Vec U32)) (k : Usize) (v : Array Mldsa.Poly 5#usize) {n : ℕ} {f : ℕ → Fq}
    (h : At z.val.val n f) (hk : 1280 * (k.val + 1) ≤ n) :
    batch.Batch.share_part_loop1_loop0 ⟨0#usize, profile.NONCE⟩ z k v ⦃ r => Five r fun l => eighth * f (1280 * k.val + l) ⦄ := by
  have hn := h.1
  have hmax := z.val.property
  have := nonce_val
  unfold batch.Batch.share_part_loop1_loop0
  refine index_loop _ (fun j (x : Array Mldsa.Poly 5#usize) => ∀ l < j, wordAt x.val l < q ∧ (wordAt x.val l : Fq) = eighth * f (1280 * k.val + l))
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro l it it' x hl e hx
    unfold batch.Batch.share_part_loop1_loop0.body
    simp only [e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    step as ⟨i, hi⟩
    rw [nonce_val] at hi
    step as ⟨i1, h1⟩
    step as ⟨y, hy⟩
    obtain ⟨y1, y2⟩ := h.get (i := i1.val) (hi := by omega)
    refine spec_bind (Mldsa.mul_spec y _ (hy ▸ y1) (by rw [eighth_val]; decide)) fun u ⟨u1, u2⟩ => ?_
    step as ⟨a, ha⟩
    step as ⟨c, hc⟩
    step as ⟨b, back, hb, hback⟩
    step as ⟨b', hb'⟩
    refine ⟨_, rfl, fun j hj => ?_⟩
    rw [wordAt_set (l := l.val) (by simp; omega) ha hc hb hback hb']
    by_cases c' : j = l.val
    · rw [if_pos c', u2, hy, y2, eighth_val, ← eighth_eq, mul_comm, show 1280 * k.val + j = i1.val by omega]
      exact ⟨u1, rfl⟩
    · rw [if_neg c']; exact hx j (by omega)
  · intro it it' x e hx
    unfold batch.Batch.share_part_loop1_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun l hl => hx l (by omega)⟩
theorem less_joint (z : zeroize.Zeroizing (alloc.vec.Vec U32)) (k m : Usize) (v : Array Mldsa.Poly 5#usize) {n : ℕ} {f g : ℕ → Fq}
    (h : At z.val.val n f) (hm : m.val ≤ 1280) (hk : 1280 * k.val + m.val ≤ n ∨ m.val = 0) (hv : Five v g) :
    batch.Batch.share_part_loop1_loop1 ⟨0#usize, m⟩ z k v ⦃ r => Five r fun l => if l < m.val then g l - f (1280 * k.val + l) else g l ⦄ := by
  have hn := h.1
  have hmax := z.val.property
  have := nonce_val
  unfold batch.Batch.share_part_loop1_loop1
  refine index_loop _ (fun j (x : Array Mldsa.Poly 5#usize) => Five x fun l => if l < j then g l - f (1280 * k.val + l) else g l)
    _ _ _ _ (by simp) (by simpa using hv) ?_ ?_
  · intro l it it' x hl e hx
    unfold batch.Batch.share_part_loop1_loop1.body
    simp only [e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    refine read_place x l (by simp; omega) fun w hw => ?_
    have hk' : profile.NONCE.val * k.val + m.val ≤ n := by rw [nonce_val]; omega
    step as ⟨i, hi⟩
    rw [nonce_val] at hi
    step as ⟨i1, h1⟩
    step as ⟨y, hy⟩
    obtain ⟨y1, y2⟩ := h.get (i := i1.val) (hi := by omega)
    obtain ⟨w1, w2⟩ := hx l.val (by omega)
    refine spec_bind (Mldsa.sub_spec w y (hw ▸ w1) (hy ▸ y1)) fun u ⟨u1, u2⟩ => ?_
    step as ⟨a, ha⟩
    step as ⟨c, hc⟩
    step as ⟨b, back, hb, hback⟩
    step as ⟨b', hb'⟩
    refine ⟨_, rfl, fun j hj => ?_⟩
    rw [wordAt_set (l := l.val) (by simp; omega) ha hc hb hback hb']
    by_cases c' : j = l.val
    · dsimp only at w2 ⊢
      rw [if_pos c', if_pos (by omega), u2, hw, w2, if_neg (by omega), hy, y2, c', show 1280 * k.val + l.val = i1.val by omega]
      exact ⟨u1, rfl⟩
    · rw [if_neg c']
      refine ⟨(hx j hj).1, (hx j hj).2.trans ?_⟩
      dsimp only
      split_ifs <;> first | rfl | omega
  · intro it it' x e hx
    unfold batch.Batch.share_part_loop1_loop1.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hx⟩
/-- One product for attempt k, added to the words from place 1536 k on. -/
theorem At.step {r : List U32} {n k a : ℕ} {f add : ℕ → Fq} {y : Vector Rq 6} (ha : a = 1536 * k) (hy : ∀ i, i / 1536 = k → place y (i % 1536) = add i)
    (h : At r n fun i => if i < a then (if i / 1536 < k then f i + add i else f i) else
      if i - a < 1536 then (if (a + (i - a)) / 1536 < k then f (a + (i - a)) + add (a + (i - a)) else f (a + (i - a))) + place y (i - a)
      else if (a + (i - a)) / 1536 < k then f (a + (i - a)) + add (a + (i - a)) else f (a + (i - a))) :
    At r n fun i => if i / 1536 < k + 1 then f i + add i else f i := h.congr fun i _ => by
  by_cases c : i < a
  · rw [if_pos c, if_pos (by omega), if_pos (by omega)]
  · rw [if_neg c, show a + (i - a) = i by omega, if_neg (show ¬ i / 1536 < k by omega)]
    by_cases d : i - a < 1536
    · rw [if_pos d, if_pos (by omega), ← hy i (by omega), show i % 1536 = i - a by omega]
    · rw [if_neg d, if_neg (by omega)]
/-- share_part changes the shared part alone. -/
@[step] theorem share_part_spec (b : batch.Batch) (sh : key.Share) (n : ℕ) {nonce core joint shared : List Fq} (hs : FitShare sh) (hn : n ≤ 64)
    (h1 : HoldsQ b.nonce.val.val nonce) (h2 : HoldsQ b.core.val.val core) (h3 : HoldsQ b.joint.val.val joint)
    (h4 : HoldsQ b.shared.val.val shared) (l1 : nonce.length = n * 1280) (l2 : core.length = n * 1536)
    (l3 : joint = [] ∨ joint.length = nonce.length) (l4 : shared.length = core.length) :
    batch.Batch.share_part b sh ⦃ r => r = { b with shared := r.shared } ∧ HoldsQ r.shared.val.val (plus (minus shared (scaled sixteenth core))
      (times (matrix sh.group) (if joint = [] then scaled eighth nonce else minus (scaled eighth nonce) joint))) ⦄ := by
  generalize hv : (if joint = [] then scaled eighth nonce else minus (scaled eighth nonce) joint) = v
  have lv : v.length = n * 1280 := by rw [← hv]; split_ifs with c <;> simp [l1, l3.resolve_left, c]
  have := core_val
  have := nonce_val
  have := @usize_big
  unfold batch.Batch.share_part
  simp only [bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
  refine spec_bind (less_core _ _ h2.at (l4 ▸ h4.at)) fun z hz => ?_
  step as ⟨m, hm⟩
  have hm : m.val = n := by rw [hm, core_val, vec_len_val, h2.length, l2]; omega
  rw [l2] at hz
  refine spec_bind (Pₘ := fun r : zeroize.Zeroizing (alloc.vec.Vec U32) => At r.val.val (n * 1536) fun i =>
    shared[i]! - sixteenth * core[i]! + (times (matrix sh.group) v)[i]!) ?_ fun r h => (spec_ok _).2 ⟨rfl, ?_⟩
  · unfold batch.Batch.share_part_loop1
    refine index_loop _ (fun k (x : zeroize.Zeroizing (alloc.vec.Vec U32)) => At x.val.val (n * 1536) fun i =>
      if i / 1536 < k then shared[i]! - sixteenth * core[i]! + (times (matrix sh.group) v)[i]! else shared[i]! - sixteenth * core[i]!)
      _ _ _ _ (by simp) (hz.congr (by simp)) ?_ ?_
    · intro k it it' x hk e hx
      rw [hm] at hk
      unfold batch.Batch.share_part_loop1.body
      simp only [e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
      refine spec_bind (eighths _ k _ h1.at (by omega)) fun v1 f1 => ?_
      step as ⟨c, hc⟩
      have hc : c = true ↔ joint = [] := by rw [hc, ← h3.2]; simp
      refine spec_bind (Pₘ := fun i : Usize => i.val = if joint = [] then 0 else 1280) (by split <;> simp_all) fun i hi => ?_
      refine spec_bind (less_joint _ k i v1 h3.at (by split_ifs at hi <;> omega)
        (by split_ifs at hi with d; exacts [.inr hi, .inl (by have := l3.resolve_left d; omega)]) f1) fun v3 f3 => ?_
      step as ⟨i1, e1⟩
      rw [core_val] at e1
      refine spec_bind (tail_at x.val i1 hx (by omega)) ?_
      rintro ⟨s, back⟩ ⟨t1, t2⟩
      refine spec_bind (add_times_at _ v3 s hs.group.matrix.2 f3.red (by omega) t1) fun s1 t3 => ?_
      step
      refine ⟨_, rfl, At.step (by omega) (fun j hj => ?_) (t2 s1 _ t3)⟩
      rw [times_get _ _ (by omega), hj, f3.vq, polysAt]
      refine congrArg (fun w => place (mulA _ w) _) (byPlace_congr fun l hl => ?_)
      rw [← hv, hi]
      by_cases d : joint = []
      · rw [if_pos d, if_pos d, if_neg (by omega), scaled_get _ _ (by omega)]
      · rw [if_neg d, if_neg d, if_pos hl, minus_get _ _ (by simp; omega) (by have := l3.resolve_left d; omega), scaled_get _ _ (by omega)]
    · intro it it' x e hx
      unfold batch.Batch.share_part_loop1.body
      simp only [e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hx.congr fun i hi => if_pos (by omega)⟩
  · have lt : (times (matrix sh.group) v).length = n * 1536 := by rw [times_length, lv]; simp
    refine h.holds (by simp [lt, l4, l2]) fun i hi => ?_
    rw [plus_get _ _ (by simp; omega) (by omega), minus_get _ _ (by omega) (by simp; omega), scaled_get _ _ (by omega)]

end Refine.NunatakCores.Prep
