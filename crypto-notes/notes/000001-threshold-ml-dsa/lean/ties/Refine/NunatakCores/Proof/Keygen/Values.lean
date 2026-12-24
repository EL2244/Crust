import Refine.NunatakCores.Statement.KeyProgram
import Refine.NunatakCores.Proof.Keys
import Refine.NunatakCores.Proof.Profile
import Refine.SeedEngine.Proof.Plan
import Refine.SeedEngine.Proof.Name
import Refine.SeedEngine.Proof.Roots
import Rust.NunatakCores.Funs.Keygen
/-! # The values that a holder and the coordinator compute -/
noncomputable section
namespace Refine.NunatakCores.Keygen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Classical
open Refine.NunatakCores.Proof Refine.SeedEngine.Batch.Proof
open seed_engine (Abort)
open seed_engine.program (Plan Wire Public Form Family)
open seed_engine.keys (Terms Keys)
open nunatak_cores.profile (Profile)
open Common (Bytes)
open Fips204 (Rq ml65 real expandA matrixVectorNTT ntt intt)
open Refine.Mldsa (vq rq AllRed IsMatrix used matrixOf)
open Build (word set vec)

/-- The word at place l. -/
def wd (v : List Mldsa.Poly) (l : ℕ) : ℕ := ((v[l / 256]!).val[l % 256]!).val
theorem vq_polys {v : List Mldsa.Poly} {n : ℕ} {x : List Fq} (h : ∀ l < 256 * n, (wd v l : Fq) = x[l]!) : vq v n = polys n x := by
  refine Vector.ext fun i hi => Vector.ext fun j hj => ?_
  simp only [polys, byPlace, vq, rq, Vector.getElem_ofFn]
  rw [← h _ (by omega), wd, show (256 * i + j) / 256 = i by omega, show (256 * i + j) % 256 = j by omega]
theorem red_of_wd {n : ℕ} {v : List Mldsa.Poly} (hn : n ≤ v.length) (h : ∀ l < 256 * n, wd v l < q) : AllRed v n := by
  refine ⟨hn, fun i hi j hj => ?_⟩
  have := h (256 * i + j) (by omega)
  rwa [wd, show (256 * i + j) / 256 = i by omega, show (256 * i + j) % 256 = j by omega] at this
theorem le_wide (l : List U64) : le (8 * l.length) (wide l) = l.flatMap fun x => le 8 x.val := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have e : wide (x :: l) = x.val + 2 ^ 64 * wide l := by simp [wide, nats, Nat.ofDigits_cons]
    have hx : x.val < 2 ^ 64 := x.bv.isLt
    rw [List.flatMap_cons, ← ih, e, List.length_cons]
    apply List.ext_getElem (by simp; omega)
    intro i h1 h2
    by_cases c : i < 8
    · rw [List.getElem_append_left (by simpa using c)]
      simp only [le, List.getElem_map, List.getElem_range]
      apply Fin.ext
      show _ % 256 = _ % 256
      have : 2 ^ 64 = 256 ^ i * (256 * 256 ^ (7 - i)) := by
        rw [← pow_succ', ← pow_add, show i + (7 - i + 1) = 8 by omega]; norm_num
      rw [this, mul_assoc, Nat.add_mul_div_left _ _ (by positivity), mul_assoc, Nat.add_mul_mod_self_left]
    · rw [List.getElem_append_right (by simpa using c)]
      simp only [le, List.getElem_map, List.getElem_range, List.length_map, List.length_range]
      congr 1
      have : 256 ^ i = 2 ^ 64 * 256 ^ (i - 8) := by
        rw [show (2 : ℕ) ^ 64 = 256 ^ 8 by norm_num, ← pow_add, show 8 + (i - 8) = i by omega]
      rw [this, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hx, Nat.zero_add]

theorem seed_planes {m : ℕ} (hm : Degree m) {l : List U64} {x : List K} (h : Planes m 1 256 l x) : seed (.k x) = le 32 (wide l) := by
  have e := h.encode hm le_rfl (by have := hm.bounds; omega)
  rw [show (256 + 7) / 8 = 32 by norm_num] at e
  rw [← e, seed, encode, h.bits]
  simp only [Vec.ks, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp, pr_bitK hm]
  have no : bitK false ≠ 1 := fun e => by
    have := congrArg (pr m) e
    rw [pr_bitK hm, show (1 : K) = bitK true by simp [bitK], pr_bitK hm] at this
    cases this
  rcases Bool.eq_false_or_eq_true (bit l i) with c | c
  · rw [if_pos (by rw [c]; simp [bitK]), c]; rfl
  · rw [if_neg (by rw [c]; exact no), c]; rfl

@[step] theorem seed_of_spec (w : Slice U64) (h : w.val.length = 4) : keygen.seed_of w ⦃ r => bytes r.val = le 32 (wide w.val) ⦄ := by
  unfold keygen.seed_of keygen.seed_of_loop
  refine index_loop _ (fun k (x : Array U8 32#usize) => (bytes x.val).take (8 * k) = (w.val.take k).flatMap fun y => le 8 y.val) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · intro i it it' x hi e I
    have hi : i.val < 4 := by simpa using hi
    have hx : x.val.length = 32 := x.property
    simp only [keygen.seed_of_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step as ⟨s, back, hs, hl, hback⟩
    step as ⟨y, hy⟩
    step as ⟨z, hz⟩
    step as ⟨s1, hs1⟩
    step as ⟨s2, hs2⟩
    refine ⟨_, rfl, ?_⟩
    have e8 : bytes s2.val = le 8 y.val := by rw [hs2, hs1, to_slice_val, hz]; exact toLE_bytes 8 y.bv
    have l8 : s2.val.length = 8 := by simpa using congrArg List.length e8
    rw [hback, List.take_add_one, List.getElem?_eq_getElem (by omega), List.flatMap_append, ← I, List.setSlice!, ha, l8, hx,
      show min 8 (32 - 8 * i.val) = 8 by omega, List.take_of_length_le (l := s2.val) (by omega), bytes_append, bytes_append, e8,
      List.take_append_of_le_length (by simp; omega), List.take_of_length_le (by simp; omega), bytes_take, hy]
    simp
  · intro it it' x e I
    simp only [keygen.seed_of_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    refine ⟨x, rfl, ?_⟩
    have hx : x.val.length = 32 := x.property
    rw [show (4#usize).val = 4 from rfl, List.take_of_length_le (by simp [hx]), List.take_of_length_le (by omega)] at I
    rw [I, ← le_wide, h]

theorem group_loop_spec (t : Slice U32) (h : t.val.length = 1536) (a : Array Mldsa.Poly 6#usize) :
    keygen.group_loop ⟨0#usize, 6#usize⟩ t a ⦃ r => ∀ l < 1536, wd r.val l = (t.val[l]!).val ⦄ := by
  unfold keygen.group_loop
  refine spec_mono (fill_loop _ (fun i (y : Mldsa.Poly) => y.val = (t.val.drop (256 * i)).take 256) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · intro i it it' x _ hi e _ _
    have hi : i.val < 6 := by simpa using hi
    simp only [keygen.group_loop.body, e, bind_tc_ok]
    step as ⟨y, back, hy, hback⟩
    step as ⟨s, back2, hs, hback2⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step as ⟨d, hd⟩
    step as ⟨s1, hs1, hl1⟩
    have ly : y.val.length = 256 := y.property
    have l1 : s1.val.length = 256 := by have : s1.val.length = d.val - b.val := hl1; omega
    step with core.slice.Slice.copy_from_slice.step_spec _ s s1 (by show s.val.length = s1.val.length; rw [hs, ly, l1]) as ⟨s2, hs2⟩
    refine ⟨back2 s2, ?_, by rw [hback]⟩
    rw [hback2, hs2, Array.from_slice_val _ _ l1, hs1, List.slice, hb, hd, hc, show 256 * (i.val + 1) - 256 * i.val = 256 by omega]
  · intro it it' x e
    simp only [keygen.group_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
  · rintro r ⟨h1, -⟩ l hl
    rw [wd, h1 (l / 256) (by simp) (by show _ < 6; omega)]
    congr 1
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop]
    rw [if_pos (by omega), show 256 * (l / 256) + l % 256 = l by omega]

theorem res_get {l : List U32} {i : ℕ} (h : i < l.length) : (l.map res)[i]! = ((l[i]!).val : Fq) := by
  rw [getElem!_pos (l.map res) i (by simpa using h), getElem!_pos l i h, List.getElem_map]; rfl
theorem red_get {l : List U32} (r : Red l) {i : ℕ} (h : i < l.length) : (l[i]!).val < q := by
  rw [getElem!_pos l i h]; exact r _ (List.getElem_mem h)

theorem group_spec (p : Profile) (t : Terms) (last : Array U8 64#usize) (w : Slice U64) (v : Slice U32) {ρ y : Vec} {m : ℕ} (h : Row p)
    (hm : Degree m) (hw : Planes m 1 256 w.val ρ.ks) (hv : v.val.length = 1536) (rv : Red v.val) (ev : v.val.map res = y.qs) :
    keygen.group p t last w v ⦃ r => match r with
      | some g => IsGroup p t (bytes last.val) ρ y g ∧ expandA ml65 real used (seed ρ) ≠ none
      | none => expandA ml65 real used (seed ρ) = none ⦄ := by
  unfold keygen.group
  step as ⟨kid, hkid⟩
  refine spec_bind (group_loop_spec v hv _) fun a ha => ?_
  refine spec_bind (seed_of_spec w (by simpa using hw.words)) fun s hs => ?_
  have es : bytes s.val = seed ρ := by rw [hs, ← seed_planes hm hw]; rfl
  have ra : AllRed a.val 6 := red_of_wd (by simp) fun l hl => by rw [ha l hl]; exact red_get rv (by omega)
  refine spec_mono (group_new_spec p t.holders kid s a h ra) fun r hr => ?_
  cases r with
  | none => rwa [← es]
  | some g =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hr
    refine ⟨⟨h1, h2, h3, h4 ▸ hkid, h5.trans es, ?_⟩, by rw [← es, ← h5, h1.matrix.1]; simp⟩
    rw [tOf, h6, ← ev]
    exact vq_polys fun l hl => by rw [ha l hl, res_get (by omega)]

theorem side_loop_spec (W : Words64) (s2 : alloc.vec.Vec Mldsa.Poly) (t : Array Mldsa.Poly 6#usize) (out : alloc.vec.Vec U32)
    (h2 : AllRed s2.val 6) (ht : AllRed t.val 6) (ho : out.val = []) :
    keygen.Keygen.side_loop ⟨0#usize, 6#usize⟩ s2 t out ⦃ _ r => r.val.length = 1536 ∧ Red r.val ∧ r.val.map res =
      ((Vector.zipWith (Vector.zipWith (· + ·)) (vq t.val 6) (vq s2.val 6)).map intt).toList.flatMap (·.toList) ⦄ := by
  unfold keygen.Keygen.side_loop
  have big := umax W
  refine index_loop _ (fun k (x : Array Mldsa.Poly 6#usize × alloc.vec.Vec U32) => (∀ j, k ≤ j → x.1.val[j]! = t.val[j]!) ∧
    x.2.val.length = 256 * k ∧ Red x.2.val ∧ x.2.val.map res =
      (((Vector.zipWith (Vector.zipWith (· + ·)) (vq t.val 6) (vq s2.val 6)).map intt).toList.take k).flatMap (·.toList)) _ _ _ _
    (by simp) ⟨fun _ _ => rfl, by simp [ho], by simp [ho, Red], by simp [ho]⟩ ?_ ?_
  · rintro i it it' ⟨x, o⟩ hi e ⟨I1, I2, I3, I4⟩
    have hi : i.val < 6 := by simpa using hi
    have hx : x.val.length = 6 := x.property
    have l2 := h2.1
    dsimp only at I1 I2 I3 I4
    simp only [keygen.Keygen.side_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨a, back, ha, hback⟩
    step as ⟨b, hb⟩
    have ea : a = t.val[i.val]! := by rw [ha, ← I1 _ le_rfl, getElem!_pos x.val _ (by omega)]
    have eb : b = s2.val[i.val]! := by rw [hb, getElem!_pos s2.val _ (by omega)]
    refine spec_bind (Mldsa.add_assign_spec a b (ea ▸ ht.2 _ hi) (eb ▸ h2.2 _ hi)) fun c ⟨rc, ec⟩ => ?_
    step as ⟨a3, back1, ha3, hback1⟩
    have e3 : a3 = c := by rw [ha3, hback]; simp
    refine spec_bind (Mldsa.intt_spec a3 (e3 ▸ rc)) fun d ⟨rd, ed⟩ => ?_
    step as ⟨a5, ha5⟩
    have e5 : a5 = d := by rw [ha5, hback1]; simp
    step as ⟨s, hs⟩
    have ls : s.val = d.val := by rw [hs, to_slice_val, e5]
    have ld : d.val.length = 256 := d.property
    refine spec_bind (extend_spec' _ (fun _ => rfl) o s (by rw [ls]; omega)) fun o' eo => (spec_ok _).2 ⟨_, rfl, ?_, ?_, ?_, ?_⟩
    · intro j hj
      dsimp only
      rw [hback1, Mldsa.set_get _ _ _ _ hi, if_neg (by omega), hback, Mldsa.set_get _ _ _ _ hi, if_neg (by omega), I1 _ (by omega)]
    · dsimp only; rw [eo, List.length_append, ls]; omega
    · dsimp only; rw [eo, ls]
      intro z hz
      rcases List.mem_append.1 hz with hz | hz
      · exact I3 z hz
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
        have := rd j (by omega)
        rwa [getElem!_pos d.val j hj] at this
    · dsimp only
      rw [eo, List.map_append, I4, ls, List.take_add_one, List.getElem?_eq_getElem (by simpa using hi), List.flatMap_append]
      congr 1
      simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil, Vector.getElem_toList, Vector.getElem_map,
        Vector.getElem_zipWith, Mldsa.vq_getElem]
      rw [← ea, ← eb, ← ec, ← e3, ← ed]
      apply List.ext_getElem (by simp [ld])
      intro j h1 _
      simp only [List.getElem_map, Vector.getElem_toList, rq, Vector.getElem_ofFn]
      rw [getElem!_pos d.val j (by simpa using h1)]; rfl
  · rintro it it' ⟨x, o⟩ e ⟨-, I2, I3, I4⟩
    simp only [keygen.Keygen.side_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, I2, I3, by rw [I4, List.take_of_length_le (by simp)]⟩

theorem wd_set {v : List Mldsa.Poly} {i j : Usize} {l : ℕ} (x : U32) (hi : i.val = l / 256) (hj : j.val = l % 256) (h : i.val < v.length)
    (k : ℕ) : wd (v.set i.val ((v[i.val]).set j x)) k = if k = l then x.val else wd v k := by
  rw [wd]
  by_cases c : k / 256 = i.val
  · rw [c, getElem!_pos (v.set _ _) i.val (by simpa using h), List.getElem_set_self, Mldsa.set_get _ j x _ (by scalar_tac), wd, c, getElem!_pos v _ h]
    by_cases d : k = l
    · rw [if_pos (by omega), if_pos d]
    · rw [if_neg (by omega), if_neg d]
  · rw [if_neg (by omega), wd]
    congr 3
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)]

theorem parts_loop_spec (s1 s2 : alloc.vec.Vec Mldsa.Poly) (z : zeroize.Zeroizing (alloc.vec.Vec U32)) {y : List Fq}
    (h1 : s1.val.length = 5) (h2 : s2.val.length = 6) (hz : HoldQ z y) (hy : y.length = 5632) :
    keygen.Keygen.parts_loop ⟨0#usize, keygen.PLACES⟩ s1 s2 z ⦃ a b => (a.val.length = 5 ∧ AllRed a.val 5 ∧
      vq a.val 5 = polys 5 (coefficients y)) ∧ b.val.length = 6 ∧ AllRed b.val 6 ∧ vq b.val 6 = polys 6 ((coefficients y).drop 1280) ⦄ := by
  unfold keygen.Keygen.parts_loop
  have hP : keygen.PLACES.val = 2816 := by unfold keygen.PLACES; rfl
  have lz : z.val.val.length = 5632 := by simpa [hy] using congrArg List.length hz
  have get {i : ℕ} (h : i < z.val.val.length) : (z.val.val[i]).val < q ∧ ((z.val.val[i]).val : Fq) = y[i]! := by
    have : (z.val.val[i]).val = (y[i]'(by omega)).val := by
      simpa [nats] using List.getElem_of_eq hz (i := i) (by simpa using h)
    rw [this, getElem!_pos y i (by omega)]
    exact ⟨ZMod.val_lt _, ZMod.natCast_zmod_val _⟩
  have co {l : ℕ} (h : l < 2816) : (coefficients y)[l]! = y[l]! + 3 * y[2816 + l]! := by
    rw [getElem!_pos (coefficients y) l (by simpa [coefficients] using h)]; simp [coefficients]
  refine index_loop _ (fun k (x : alloc.vec.Vec Mldsa.Poly × alloc.vec.Vec Mldsa.Poly) => x.1.val.length = 5 ∧ x.2.val.length = 6 ∧
    (∀ l < min k 1280, wd x.1.val l < q ∧ (wd x.1.val l : Fq) = (coefficients y)[l]!) ∧
    ∀ l, 1280 + l < k → wd x.2.val l < q ∧ (wd x.2.val l : Fq) = (coefficients y)[1280 + l]!) _ _ _ _
    (by simp) ⟨h1, h2, by simp, by simp⟩ ?_ ?_
  · rintro i it it' ⟨a, b⟩ hi e ⟨I1, I2, I3, I4⟩
    rw [hP] at hi
    dsimp only at I1 I2 I3 I4
    have := @usize_big
    simp only [keygen.Keygen.parts_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨v, hv⟩
    subst hv
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    subst hv
    step as ⟨j, hj⟩
    step as ⟨u', hu'⟩
    have g1 := get (i := i.val) (by omega)
    have g2 := get (i := j.val) (by omega)
    rw [← hu] at g1; rw [← hu', hj, hP] at g2
    refine spec_bind (Mldsa.mul_spec 3#u32 u' (by decide) g2.1) fun c ⟨rc, ec⟩ => ?_
    refine spec_bind (Mldsa.add_spec u c g1.1 rc) fun x ⟨rx, ex⟩ => ?_
    have ex : (x.val : Fq) = (coefficients y)[i.val]! := by rw [co hi, ← g1.2, ← g2.2]; exact ex.trans (by rw [ec]; rfl)
    split
    · rename_i c1
      have c1 : i.val < 1280 := c1
      step as ⟨k, hk⟩
      step as ⟨p, back, hp, hback⟩
      step as ⟨k', hk'⟩
      step as ⟨p', hp'⟩
      have w := wd_set (v := a.val) x hk hk' (by omega)
      refine ⟨_, rfl, by simp [hback, I1], I2, fun l hl => ?_, fun l hl => I4 l (by omega)⟩
      dsimp only
      rw [hback, alloc.vec.Vec.set_val_eq, hp', hp, w]
      split_ifs with d
      · exact d ▸ ⟨rx, ex⟩
      · exact I3 l (by omega)
    · rename_i c1
      have c1 : ¬ i.val < 1280 := c1
      step as ⟨k0, hk0⟩
      step as ⟨k, hk⟩
      step as ⟨p, back, hp, hback⟩
      step as ⟨k', hk'⟩
      step as ⟨p', hp'⟩
      have w := wd_set (v := b.val) (i := k) (j := k') (l := i.val - 1280) x (by omega) (by omega) (by omega)
      refine ⟨_, rfl, I1, by simp [hback, I2], fun l hl => I3 l (by omega), fun l hl => ?_⟩
      dsimp only
      rw [hback, alloc.vec.Vec.set_val_eq, hp', hp, w]
      split_ifs with d
      · rw [show 1280 + l = i.val by omega]; exact ⟨rx, ex⟩
      · exact I4 l (by omega)
  · rintro it it' ⟨a, b⟩ e ⟨I1, I2, I3, I4⟩
    rw [hP] at I3 I4
    simp only [keygen.Keygen.parts_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, ⟨I1, red_of_wd I1.ge fun l hl => (I3 l (by omega)).1, vq_polys fun l hl => (I3 l (by omega)).2⟩, I2,
      red_of_wd I2.ge fun l hl => (I4 l (by omega)).1, vq_polys fun l hl => ?_⟩
    rw [(I4 l (by omega)).2]
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_drop]

@[step] theorem stand_in_spec (p : Profile) (t : Terms) (h : Row p) (ht : Valid t) :
    keygen.stand_in p t ⦃ r => bytes r.val = standIn p t ⦄ := by
  unfold keygen.stand_in
  refine spec_bind (encodeRow_spec h) fun a ha => ?_
  step as ⟨s, hs⟩
  step as ⟨v, hv⟩
  step as ⟨l, hl⟩
  refine spec_mono (digest_spec _ l ⟨by decide, by decide⟩) fun x e => ?_
  rw [e, standIn, joined, hl, to_slice_val, ← ha, ← hv, hs]
  simp [parts, Array.make]

end Refine.NunatakCores.Keygen
