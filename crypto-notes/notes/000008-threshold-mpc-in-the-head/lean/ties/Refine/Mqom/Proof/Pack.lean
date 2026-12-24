import Refine.Mqom.Proof.Field
import Refine.Mqom.Proof.Pairs
/-! line.rs, the arithmetic on blocks -/
namespace Refine.Mqom
open Faest hiding Params
open Aeneas Aeneas.Std Aeneas.Std.WP Result Selection Selection.Mqom Selection.Eval TfCore mqom
variable {P : Params} {p : params.Params} {D : K → K → K}

theorem point_spec (h : Set P p) {i : Usize} (hi : i.val < 2 ^ P.ell) :
    line.point i ⦃ r => r = word (omega (P := P) i.val) ⦄ := by
  have hb : 2 ^ P.ell ≤ 2 ^ P.b ∧ 2 ^ P.b ≤ 2 ^ 16 := by cases h <;> decide
  have : i.val ^^^ i.val >>> 1 < 2 ^ P.ell := Nat.xor_lt_two_pow hi (by omega)
  unfold line.point
  step as ⟨j, hj⟩
  · have := System.Platform.numBits_eq; scalar_tac
  step as ⟨x, hx⟩
  refine u16_ext (BitVec.eq_of_toNat_eq ?_)
  have hx : x.val = i.val ^^^ i.val >>> 1 := by rw [hx, UScalar.val_xor, hj]
  simp only [word_bv, omega, BitVec.toNat_setWidth, BitVec.toNat_ofNat, U16.bv_toNat, UScalar.cast_val_eq, hx]
  rw [Nat.mod_eq_of_lt (b := 2 ^ P.b) (by omega)]; rfl

theorem embed_key_spec (h : Set P p) (low high : K) :
    line.embed_key low high ⦃ r => Words (P := P) r.val 64 ((solution #v[low, high]).getD · 0) ⦄ := by
  have := usize_big
  unfold line.embed_key
  step as ⟨s, hs⟩
  have hs : s.val = [low, high] := by simp [hs, Array.make]
  step with append_spec as ⟨b, hb, hl⟩
  · simp [hs, alloc.vec.Vec.with_capacity]; omega
  have e (i) (hi : i < 2) : blockAt (bits b.val) i = [low, high].getD i 0 := by
    simpa [hb, hs, alloc.vec.Vec.with_capacity] using blockAt_flatMap [low, high] [] hi
  step with embed_all_spec h as ⟨r, hr⟩
  · simpa [hs, alloc.vec.Vec.with_capacity] using hl
  simpa [e] using hr

/-- The first `k` elements in their places. -/
def packed (g : Nat → L P) (k : Nat) : BitVec 128 := bvOfFn 128 fun j => j / P.b < k && (g (j / P.b)).val.getLsbD (j % P.b)

theorem packed_succ (h : Set P p) (g : Nat → L P) (k : Nat) :
    packed g (k + 1) = packed g k ||| (word (g k)).bv.setWidth 128 <<< (P.b * k) := bv_ext fun j hj => by
  simp only [packed, word_bv, BitVec.getLsbD_or, getLsbD_bvOfFn, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  have hw := h.width
  have := Nat.div_add_mod j P.b
  have := Nat.mod_lt j (b_pos (P := P))
  rcases Nat.lt_trichotomy (j / P.b) k with c | c | c
  · have : j < P.b * k := Nat.mul_comm k _ ▸ (Nat.div_lt_iff_lt_mul b_pos).1 c
    simp [*, Nat.lt_succ_of_lt c]
  · have : j - P.b * k = j % P.b := by rw [← c]; omega
    have : P.b * k ≤ j := by rw [← c]; omega
    grind
  · have : (g k).val.getLsbD (j - P.b * k) = false :=
      BitVec.getLsbD_of_ge _ _ (by have := Nat.mul_le_mul_left P.b c; rw [Nat.mul_succ] at this; omega)
    grind

theorem pack_spec (h : Set P p) {a : Slice U16} {v : Vector (L P) P.eta} (ha : Words a.val P.eta (v.getD · 0)) :
    line.pack p a ⦃ y => y = ⟨pack v 128⟩ ⦄ := by
  have := ha.length
  have hw : P.b = 8 ∧ P.eta = 16 ∨ P.b = 16 ∧ P.eta = 8 := by cases h <;> decide
  unfold line.pack line.pack_loop
  step with bits_spec h as ⟨b, hb⟩
  refine spec_bind (index_loop _ (fun k (r : U128) => r.bv = packed (v.getD · 0) k)
    (fun r => r.bv = packed (v.getD · 0) P.eta) _ _ _ (by simp) (bv_ext fun j _ => by simp [packed]) ?_ ?_) ?_
  · intro i it it' r hi e hr
    simp only [line.pack_loop.body, e, bind_tc_ok, Std.lift]
    have : b.val * i.val < 128 := by rcases hw with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [hb, e] <;> scalar_tac
    step*
    refine ⟨_, rfl, ?_⟩
    rw [packed_succ h, ← hr]
    refine congrArg (r.bv ||| ·) (i4_post1.trans ?_)
    rw [i3_post, hb, core.convert.num.FromU128U16.from_bv_eq, i1_post, ha.getElem]
  · intro it it' r e hr
    simp only [line.pack_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [show a.len.val = P.eta by simpa] at hr⟩
  · intro r hr
    step as ⟨y, hy⟩
    rw [hy, hr]
    refine congrArg _ (bvOfFn_congr fun j hj => ?_)
    simp [show j / P.b < P.eta by rcases hw with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e'] <;> omega]

theorem scale_spec (h : Set P p) (r : L P) (u : K) : line.scale p (word r) u ⦃ y =>
    y = ⟨pack (scale r (.ofFn fun c : Fin P.eta => elem u.val c)) 128⟩ ⦄ := by
  unfold line.scale line.scale_loop
  step as ⟨a, ha⟩
  step as ⟨s, hs⟩
  have hl : s.val.length = 16 := by simp [hs]
  step with parse_spec h (k := 128) as ⟨v, hv⟩
  rw [hl, hs, Array.val_to_slice, ha, Faest.ofBits_toBits] at hv
  have : v.val.length = P.eta := hv.length
  refine spec_bind (words_loop (n := P.eta) (new := fun i => r * elem u.val i) alloc.vec.Vec.val (·) _ _ _ _
    hv.start (le_of_eq this.symm) ?_ ?_) fun w hw => pack_spec h ?_
  · intro i it it' w hi e hw
    have := hw.length
    have : i.val < w.val.length := by scalar_tac
    simp only [line.scale_loop.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    rw [hx, hw.getElem, upto_ge le_rfl]
    step with mul_spec h as ⟨y, hy⟩
    step as ⟨_, back, _, hb⟩
    refine ⟨_, rfl, ?_⟩
    rw [hb, alloc.vec.Vec.set_val_eq]
    exact hw.set hy
  · intro it it' w e
    simp only [line.scale_loop.body, e, bind_tc_ok]; rfl
  · exact deref_val w ▸ hw.congr fun i hi => by simp [scale, Vector.getD, hi]

theorem batch_spec (h : Set P p) {matrix z : Slice U16} {g : Nat → L P} {v : Vector (L P) P.m}
    (hm : Words matrix.val (P.eta * P.m) g) (hz : Words z.val P.m (v.getD · 0)) : line.batch p matrix z ⦃ y =>
    y = ⟨pack (mulVec (.ofFn fun r : Fin P.eta => .ofFn fun c : Fin P.m => g (r * P.m + c)) v) 128⟩ ⦄ := by
  have := hm.length
  have := h.sizes
  have : P.eta * P.m ≤ 16 * 32 := Nat.mul_le_mul (by omega) (by omega)
  unfold line.batch line.batch_loop
  step with eta_spec h as ⟨n, hn⟩
  step as ⟨w, hw, hl⟩
  step with equations_spec h as ⟨m, hm'⟩
  let new i := Selection.Mqom.dot (.ofFn fun c : Fin P.m => g (i * P.m + c)) v
  refine spec_bind (index_loop _ (fun k (w : alloc.vec.Vec U16) => Words w.val P.eta (upto k new fun _ => 0))
    (fun r => r.1 = p ∧ Words r.2.val P.eta new) _ _ _ (by simp) (Words.zeros (hn ▸ hw)).start ?_ ?_) ?_
  · intro i it it' w hi e hw
    have := hw.length
    have hi : i.val + 1 ≤ P.eta := by scalar_tac
    have := Nat.mul_le_mul_right P.m hi
    have := Nat.add_one_mul i.val P.m
    simp only [line.batch_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨j, hj⟩
    step as ⟨b, hb⟩
    rw [hm'] at ha
    rw [hm', hj] at hb
    step as ⟨s, hs, _⟩
    have hs : Words s.val P.m ((Vector.ofFn fun c : Fin P.m => g (i * P.m + c)).getD · 0) :=
      hs ▸ (hm.range (by omega) (by omega)).congr fun c hc => by simp [Vector.getD, hc, ha]
    step with dot_spec h hs hz as ⟨y, hy⟩
    step as ⟨_, back, _, hb⟩
    refine ⟨_, rfl, ?_⟩
    rw [hb, alloc.vec.Vec.set_val_eq]
    exact hw.set hy
  · intro it it' w e hw
    simp only [line.batch_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, hw.finish (by scalar_tac)⟩
  · rintro ⟨_, w⟩ ⟨rfl, hw⟩
    exact pack_spec h (deref_val w ▸ hw.congr fun i hi => by simp [new, mulVec, Vector.getD, hi])

theorem pack_add (u v : Vector (L P) P.eta) : (⟨pack (u + v) 128⟩ : K) = ⟨pack u 128⟩ + ⟨pack v 128⟩ :=
  GF.ext <| bv_ext fun i hi => by
    by_cases c : i / P.b < P.eta <;> simp [pack, Vector.getD, hi, c]
theorem pack_elem (u : K) : pack (.ofFn fun c : Fin P.eta => (elem u.val c : L P)) 128 = u.val :=
  bv_ext fun i hi => by
    have c : i / P.b < P.eta := by cases P <;> simp only [Mqom.Params.eta, Mqom.Params.b] <;> omega
    simp [pack, Vector.getD, hi, c, elem, Nat.mod_lt _ b_pos, Nat.div_add_mod]

end Refine.Mqom
