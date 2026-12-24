import Refine.Serac.Proof.Keygen.Lists
import Refine.NunatakCores.Proof.Import.Values
import Refine.NunatakCores.Proof.Keygen.Finish
import Refine.SeedEngine.Proof.Galois
/-! # Polynomials, the seed, the group and the planes modulo 2^17 -/
noncomputable section
namespace Refine.Serac.Proof.Keygen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open seed_engine (Abort run.Run store.Data keys.Keys)
open seed_engine.program (Wire Public)
open Refine.Serac.Keygen Turn
open Refine.NunatakCores.Keygen (wd wd_set vq_polys red_of_wd polys image res_get red_get)
open Refine.NunatakCores (scaledF slotF)
open Refine.Mldsa (vq rq AllRed used)
open Fips204 (Rq ml65 real expandA intt)
variable {r r' : run.Run}

/-- A loop that writes place i of n polynomials at turn i. -/
theorem fillQ {ρ : Type} (body : Span × alloc.vec.Vec Mldsa.Poly → Result (ControlFlow (Span × alloc.vec.Vec Mldsa.Poly) ρ))
    (out : alloc.vec.Vec Mldsa.Poly → ρ) (y : List Fq) (n : ℕ) (m : Usize) (s : alloc.vec.Vec Mldsa.Poly) (hm : m.val = 256 * n) (hs : s.val.length = n)
    (st : ∀ (i : Usize) it it' (x : alloc.vec.Vec Mldsa.Poly), ∀ (_ : i.val < 256 * n) (h : x.val.length = n), nextOf it = ok (some i, it') →
      body (it, x) ⦃ u => ∃ (v : U32) (a b : Usize) (ha : a.val = i.val / 256), b.val = i.val % 256 ∧ v.val < q ∧ (v.val : Fq) = y[i.val]! ∧
        u = .cont (it', x.set a ((x.val[a.val]'(by omega)).set b v)) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) = ok (.done (out x))) :
    loop body (⟨0#usize, m⟩, s) ⦃ u => ∃ x, u = out x ∧ x.val.length = n ∧ AllRed x.val n ∧ vq x.val n = polys n y ⦄ := by
  refine index_loop _ (fun k (x : alloc.vec.Vec Mldsa.Poly) => x.val.length = n ∧ ∀ l < k, wd x.val l < q ∧ (wd x.val l : Fq) = y[l]!)
    _ _ _ _ (by simp) ⟨hs, by simp⟩ ?_ ?_
  · rintro i it it' x hi e ⟨I, J⟩
    refine spec_mono (st i it it' x (hm ▸ hi) I e) ?_
    rintro _ ⟨v, a, b, ha, hb, h1, h2, rfl⟩
    refine ⟨_, rfl, by simp [I], fun l hl => ?_⟩
    rw [alloc.vec.Vec.set_val_eq, wd_set v ha hb (by omega)]
    split_ifs with d
    · exact d ▸ ⟨h1, h2⟩
    · exact J l (by omega)
  · rintro it it' x e ⟨I, J⟩
    rw [hd it it' x e]
    rw [hm] at J
    exact (spec_ok _).2 ⟨_, rfl, x, rfl, I, red_of_wd I.ge fun l hl => (J l hl).1, vq_polys fun l hl => (J l hl).2⟩

theorem second_loop (s : alloc.vec.Vec Mldsa.Poly) (z : zeroize.Zeroizing (alloc.vec.Vec U32)) {y : List Fq} (hs : s.val.length = 6)
    (hz : HoldQ z y) (hy : y.length = 3072) : keygen.Keygen.second_part_loop ⟨0#usize, profile.CORE⟩ s z ⦃ x =>
      x.val.length = 6 ∧ AllRed x.val 6 ∧ vq x.val 6 = polys 6 (paired 1536 y) ⦄ := by
  have := core_val; have := @usize_big
  have lz : z.val.val.length = 3072 := by simpa [hy] using congrArg List.length hz
  have get {i : ℕ} (h : i < z.val.val.length) : (z.val.val[i]).val < q ∧ ((z.val.val[i]).val : Fq) = y[i]! := by
    have : (z.val.val[i]).val = (y[i]'(by omega)).val := by simpa [nats] using List.getElem_of_eq hz (i := i) (by simpa using h)
    rw [this, getElem!_pos y i (by omega)]
    exact ⟨ZMod.val_lt _, ZMod.natCast_zmod_val _⟩
  unfold keygen.Keygen.second_part_loop
  refine spec_mono (fillQ _ id (paired 1536 y) 6 _ s (by omega) hs ?_ ?_) fun _ ⟨x, e, h⟩ => e ▸ h
  · intro i it it' x hi hx e
    simp only [keygen.Keygen.second_part_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, zread]
    step as ⟨u, hu⟩
    step as ⟨j, hj⟩
    step as ⟨u', hu'⟩
    have g1 := get (i := i.val) (by omega)
    have g2 := get (i := j.val) (by omega)
    rw [← hu] at g1; rw [← hu', show j.val = 1536 + i.val by omega] at g2
    refine spec_bind (Mldsa.mul_spec 3#u32 u' (by decide) g2.1) fun c ⟨rc, ec⟩ => spec_bind (Mldsa.add_spec u c g1.1 rc) fun w ⟨rw, ew⟩ => ?_
    step as ⟨k, hk⟩
    step as ⟨p, back, hp, hback⟩
    step as ⟨k', hk'⟩
    step as ⟨p', hp'⟩
    exact ⟨w, k, k', hk, hk', rw, by rw [paired, get_map_range _ hi, ← g1.2, ← g2.2]; exact ew.trans (by rw [ec]; rfl), by rw [hback, hp', hp]⟩
  · intro it it' x e
    simp only [keygen.Keygen.second_part_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, id]

theorem lifts_small {x : U64} (h : x.val < wideP) : -4 ≤ lifts x ∧ lifts x < 2 ^ 49 := by
  rw [lifts_eq h]; rw [wideP_eq] at h ⊢; split <;> omega
theorem other_loop (t : Wire × Wire × alloc.vec.Vec Wire) (s : alloc.vec.Vec Mldsa.Poly) (e : alloc.vec.Vec I64) {v : Slice U32} {a : List ℤ}
    (hs : s.val.length = 5) (he : e.val.map (fun x : I64 => x.val) = a) (la : a.length = 1280) (hv : run.Run.residues r t.2.1 = ok v) (lv : v.val.length = 1280)
    (rv : Red v.val) : keygen.Keygen.other_forms_loop ⟨0#usize, profile.NONCE⟩ t s r e ⦃ t' x => t' = t ∧
      x.val.length = 5 ∧ AllRed x.val 5 ∧ vq x.val 5 = polys 5 (List.zipWith (fun (a : ℤ) b => (a : Fq) - b) a (v.val.map res)) ⦄ := by
  have := nonce_val
  have le : e.val.length = 1280 := by rw [← la, ← he, List.length_map]
  unfold keygen.Keygen.other_forms_loop
  refine spec_mono (fillQ _ (t, ·) (List.zipWith (fun (a : ℤ) b => (a : Fq) - b) a (v.val.map res)) 5 _ s (by omega) hs ?_ ?_) fun _ ⟨x, e, h⟩ => e ▸ ⟨rfl, h⟩
  · intro i it it' x hi hx en
    simp only [keygen.Keygen.other_forms_loop.body, en, bind_tc_ok, Std.uncurry, vec_at e i (by omega), lift, hv, slice_at v i (by omega)]
    have hq : (UScalar.hcast .I64 mldsa.ring.Q).val = 8380417 := by unfold mldsa.ring.Q; rfl
    refine spec_bind (Pₘ := fun y => y.val = (e.val[i.val]'(by omega)).val % 8380417) ?_ fun y hy => ?_
    · rw [core.num.I64.rem_euclid, if_neg (by rw [hq]; omega), hq]
      have e := IScalar.tryMkOpt_eq .I64 ((e.val[i.val]'(by omega)).val % 8380417)
      unfold IScalar.tryMk
      generalize IScalar.tryMkOpt .I64 _ = o at e
      cases o with
      | some r => exact (spec_ok _).2 e.1
      | none => exact absurd (by simp [IScalar.inBounds]; omega) e
    have cast : ((IScalar.hcast .U32 y).val : ℤ) = (e.val[i.val]'(by omega)).val % 8380417 := by rw [IScalar.hcast_val_eq, hy]; simp; omega
    refine spec_bind (Mldsa.sub_spec _ _ (by show _ < 8380417; omega) (rv _ (List.getElem_mem _))) fun w ⟨rw, ew⟩ => ?_
    step as ⟨k, hk⟩
    step as ⟨p, back, hp, hback⟩
    step as ⟨k', hk'⟩
    step as ⟨p', hp'⟩
    refine ⟨w, k, k', hk, hk', rw, ew.trans ?_, by rw [hback, hp', hp]⟩
    rw [getElem!_pos _ _ (by simp; omega), List.getElem_zipWith, List.getElem_map]
    congr 1
    subst he
    rw [List.getElem_map, ← Int.cast_natCast, cast]
    exact ZMod.intCast_mod _ q
  · intro it it' x e
    simp only [keygen.Keygen.other_forms_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]

theorem key_loop (s2 : alloc.vec.Vec Mldsa.Poly) (t : Array Mldsa.Poly 6#usize) (h2 : AllRed s2.val 6) (ht : AllRed t.val 6) :
    keygen.Keygen.public_key_loop ⟨0#usize, 6#usize⟩ s2 t ⦃ x => Red (x.val.flatMap (·.val)) ∧ (x.val.flatMap (·.val)).map res =
      ((Vector.zipWith (Vector.zipWith (· + ·)) (vq t.val 6) (vq s2.val 6)).map intt).toList.flatMap (·.toList) ⦄ := by
  unfold keygen.Keygen.public_key_loop
  refine spec_mono (fill_loop _ (fun i (y : Mldsa.Poly) => Mldsa.Red y ∧ rq y = intt (Vector.zipWith (· + ·) (rq t.val[i]!) (rq s2.val[i]!)))
    _ _ t (by simp) (by simp) ?_ ?_) ?_
  · intro i it it' x _ hi e _ I
    have hi : i.val < 6 := by simpa using hi
    have hx : x.val.length = 6 := x.property
    have l2 := h2.1
    simp only [keygen.Keygen.public_key_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨a, back, ha, hback⟩
    step as ⟨b, hb⟩
    have ea : a = t.val[i.val]! := by rw [ha, ← I _ (.inr le_rfl), getElem!_pos x.val _ (by omega)]
    have eb : b = s2.val[i.val]! := by rw [hb, getElem!_pos s2.val _ (by omega)]
    refine spec_bind (Mldsa.add_assign_spec a b (ea ▸ ht.2 _ hi) (eb ▸ h2.2 _ hi)) fun c ⟨rc, ec⟩ => ?_
    step as ⟨a3, back1, ha3, hback1⟩
    have e3 : a3 = c := by rw [ha3, hback]; simp
    refine spec_bind (Mldsa.intt_spec a3 (e3 ▸ rc)) fun d hd => ?_
    have e1 : rq d = intt (Vector.zipWith (· + ·) (rq t.val[i.val]!) (rq s2.val[i.val]!)) := by rw [hd.2, e3, ec, ea, eb]
    have e2 : back1 d = x.set i d := by rw [hback1, hback]; exact Std.Array.ext _ _ (by simp)
    rw [e2, spec_ok]
    exact ⟨d, by simp only [hd.1, e1, and_self]⟩
  · intro it it' x e
    simp only [keygen.Keygen.public_key_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
  · rintro x ⟨h, -⟩
    have lx : x.val.length = 6 := x.property
    have at' (i : ℕ) (hi : i < x.val.length) : Mldsa.Red x.val[i] ∧ rq x.val[i] = intt (Vector.zipWith (· + ·) (rq t.val[i]!) (rq s2.val[i]!)) := by
      have := h i (by simp) (by simpa [lx] using hi); rwa [getElem!_pos x.val i hi] at this
    refine ⟨fun z hz => ?_, ?_⟩
    · obtain ⟨p, hp, hz⟩ := List.mem_flatMap.1 hz
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
      have := (at' i hi).1 j (by simpa using hj)
      rwa [getElem!_pos _ j hj] at this
    · rw [List.map_flatMap, List.flatMap_def, List.flatMap_def]
      congr 1
      refine List.ext_getElem (by simp [lx]) fun i h1 h2 => ?_
      have hi : i < x.val.length := by simpa using h1
      simp only [List.getElem_map, Vector.getElem_toList, Vector.getElem_map, Vector.getElem_zipWith, Mldsa.vq_getElem, ← (at' i hi).2]
      refine List.ext_getElem (by simp) fun j h1 _ => ?_
      simp only [List.getElem_map, Vector.getElem_toList, rq, Vector.getElem_ofFn]
      rw [getElem!_pos _ j (by simpa using h1)]; rfl

theorem zero_cell (i s : ℕ) (hi : i < 5) (hs : s < 256) : ((polys 5 [])[i]!)[s]! = 0 := by
  rw [getElem!_pos (polys 5 []) i hi, getElem!_pos _ s hs]; simp [polys, NunatakCores.byPlace]; rfl
theorem factor_spec (s : Slice Mldsa.Poly) (h : AllRed s.val 6) :
    keygen.factor s ⦃ v => RedF v.val ∧ elsF v.val = (List.range 256).map (scaledF (polys 5 []) (vq s.val 6)) ⦄ := by
  have cs := consts; have := @usize_big
  have zz : AllRed (Array.repeat 5#usize (Array.repeat 256#usize 0#u32)).val 5 ∧
      vq (Array.repeat 5#usize (Array.repeat 256#usize 0#u32)).val 5 = polys 5 [] := by
    rw [Array.repeat_val]; exact NunatakCores.Keygen.zero_polys 5
  unfold keygen.factor keygen.factor_loop
  refine index_loop _ (fun k (x : alloc.vec.Vec seed_engine.fq.F) => RedF x.val ∧
    elsF x.val = (List.range k).map (scaledF (polys 5 []) (vq s.val 6))) _ _ _ _ (by simp) ⟨by simp [RedF, new_val], by simp [elsF, new_val]⟩ ?_ ?_
  · rintro i it it' x hi e ⟨h1, h2⟩
    rw [cs.2.2.2.2.1] at hi
    have hl : x.val.length = i.val := by simpa [elsF] using congrArg List.length h2
    simp only [keygen.factor_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, lift]
    refine spec_bind (NunatakCores.Proof.slot_spec _ s i (by simpa using zz.1) h hi) fun u hu => ?_
    have hq : mldsa.ring.Q.val = 8380417 := by unfold mldsa.ring.Q; rfl
    step as ⟨c, hc⟩
    refine spec_bind (scaleF_spec u c hu.1 (by show _ < 8380417; omega)) fun w hw => ?_
    step as ⟨y, hy⟩
    refine ⟨_, rfl, by rw [hy]; exact fun z hz => (List.mem_append.1 hz).elim (h1 z) fun c => List.mem_singleton.1 c ▸ hw.1, ?_⟩
    rw [hy, elsF, List.map_append, ← elsF, h2, List.range_succ, List.map_append]
    congr 1
    have ec : res c = -16 := by rw [res, hc, hq]; decide
    simp only [List.map_cons, List.map_nil, hw.2, hu.2, to_slice_val, zz.2, ec, scaledF, NunatakCores.Proof.Keys.slotF_eq, Finset.sum_mul]
    refine congrArg (fun x => [x]) (Finset.sum_congr rfl fun j hj => ?_)
    have hj := Finset.mem_range.1 hj
    have sc {n : ℕ} (v : Vector Rq n) (a : Fq) (j : ℕ) (hj : j < n) : ((v.map (·.map (a * ·)))[j]!)[i.val]! = a * (v[j]!)[i.val]! := by
      simp [hj, hi]
    split
    · rw [sc _ _ j ‹_›, zero_cell j _ ‹_› hi]
      simp [inF]
    · rw [sc _ _ (j - 5) (by omega)]
      simp only [inF, map_mul]; ring
  · rintro it it' x e I
    simp only [keygen.factor_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rwa [cs.2.2.2.2.1] at I⟩

theorem seed_some {L : keygen.program.Layout} {ρ} (e : seed L r = some (.ok ρ, r')) :
    ∃ s, run.Run.public_bits r L.rho = ok s ∧ keygen.seed_of s ⦃ a => bytes a.val = ρ ⦄ := by
  obtain ⟨x, e1, e⟩ := (reads_told _).bind e
  obtain ⟨y, e2, e⟩ := (reads_clear _).bind e
  obtain ⟨n, e⟩ := need_bind e
  cases pure_some e
  obtain ⟨v, a, b, -, rfl⟩ := clear_some e2
  have n : x.2 = 256 := by simpa using n
  rw [n] at b
  refine ⟨_, public_bits_eq e1 a, spec_mono (NunatakCores.Keygen.seed_of_spec v.deref (by simpa using b)) fun s hs => ?_⟩
  have lt : wide v.val < 2 ^ 256 := by
    have := Nat.ofDigits_lt_base_pow_length (b := 2 ^ 64) (l := nats v.val) (by norm_num) fun x hx => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; exact y.bv.isLt
    rwa [nats_length, b, ← pow_mul] at this
  rw [hs, n, pack, List.map_map, deref_val]
  simp only [List.length_map, List.length_range, pow_one]
  erw [Batch.ofDigits_bits, Nat.mod_eq_of_lt lt]
theorem reads_seed (L) : Reads (seed L) := (reads_told _).then fun _ => (reads_clear _).then fun _ => (reads_need _).then fun _ => reads_pure _

theorem group_spec (p : profile.Profile) (names : Array (Array U8 64#usize) 3#usize) {a b c} (w : Slice U64) (t : Slice U32) {ρ} (h : Row p)
    (hn : names.val = [a, b, c]) (hw : keygen.seed_of w ⦃ s => bytes s.val = ρ ⦄) (lt : t.val.length = 1536) (rt : Red t.val) :
    keygen.group p names w t ⦃ o => match o with
      | some g => (expandA ml65 real used ρ).isSome ∧ FitGroup g ∧ g.profile = p ∧ g.holders = a ∧ g.setup = b ∧
          bytes g.kid.val = digest "seed-engine/keyname" (bytes c.val) ∧ rho g = ρ ∧ tOf g = polys 6 (t.val.map res)
      | none => expandA ml65 real used ρ = none ⦄ := by
  have := @usize_big
  unfold keygen.group
  simp only [arr_at (n := 3#usize) _ 0#usize 0 rfl (by decide), arr_at (n := 3#usize) _ 1#usize 1 rfl (by decide),
    arr_at (n := 3#usize) _ 2#usize 2 rfl (by decide), hn, bind_tc_ok]
  step as ⟨kid, hkid⟩
  step as ⟨s, back, hs, hback⟩
  have ls : s.val.length = 6 := by simp [hs]
  unfold core.slice.SliceArray.as_flattened_mut
  obtain ⟨flat, e, hf⟩ := spec_imp_exists (NunatakCores.Proof.Values.flattened s (by rw [NunatakCores.Proof.Values.flat_length, ls]; simp; omega))
  simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
  step with core.slice.Slice.copy_from_slice.step_spec _ flat t (by
    show flat.val.length = t.val.length; rw [hf, NunatakCores.Proof.Values.flat_length, ls, lt]; rfl) as ⟨s2, h2⟩
  refine spec_bind hw fun sd hsd => ?_
  subst h2 hback
  generalize hx : Array.from_slice _ _ = x
  have ha (l) (hl : l < 256 * 6) : wd x.val l = (s2.val[l]!).val := by
    rw [← hx, Array.from_slice_val _ _ (by simp [ls]), wd, Slice.from_val, mapIdx_get _ (by omega), dif_pos (by simp; omega)]
    congr 1
    simp only [Std.Array.from_val, List.getElem!_eq_getElem?_getD]
    rw [List.getElem?_take_of_lt (by simp; omega), List.getElem?_drop]
    congr 2; simp; omega
  refine spec_mono (group_new_spec p _ sd x h (red_of_wd (by simp) fun l hl => by rw [ha l hl]; exact red_get rt (by omega))) fun o ho => ?_
  cases o with
  | none => rwa [← hsd]
  | some g =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ho
    replace h3 : g.holders = a ∧ g.setup = b ∧ g.kid = kid := by simpa [Array.make] using h3
    refine ⟨by rw [← hsd, ← h4, h1.matrix.1]; rfl, h1, h2, h3.1, h3.2.1, h3.2.2 ▸ hkid, h4.trans hsd, ?_⟩
    rw [tOf, h5]
    exact vq_polys fun l hl => by rw [ha l hl, res_get (by omega)]

end Refine.Serac.Proof.Keygen
