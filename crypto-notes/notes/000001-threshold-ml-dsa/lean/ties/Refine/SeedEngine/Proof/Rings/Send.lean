import Refine.SeedEngine.Proof.Rings.Blocks
import Refine.SeedEngine.Proof.Rings.Cover
/-! # The bundles modulo 2^n that a holder sends -/
noncomputable section
namespace Refine.SeedEngine.Batch.Words.Rings
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Finset Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open Classical
variable {P : Plan} {e : small.Small} {s : store.Store}

theorem listed_of {r : ℕ} (h : RoundOk P r) (v : alloc.vec.Vec (Usize × Usize)) (hv : v.val.map (fun b => (b.1.val, b.2.val)) = ringBundles P r) :
    Listed (degreeOf P.terms) v.deref (ringBundles P r) :=
  ⟨by simpa using hv, fun _ hb => let f := bundle_facts h hb; ⟨f.1, f.2.1, f.2.2.2.1⟩, ringLen_lt h⟩
/-- The packed places of the first k bundles. -/
def sentUpTo (P : Plan) (r k : ℕ) : List (ℕ × Step) := ((ringBundles P r).take k).flatMap fun b => sentIn P r b.1 P.terms.slots.val
theorem sentUpTo_length {r : ℕ} (h : RoundOk P r) (k : ℕ) : (sentUpTo P r k).length ≤ k * (16 * cap) := by
  have b := valid_bounds h.terms
  rw [sentUpTo, List.length_flatMap]
  refine (List.sum_le_card_nsmul _ (16 * cap) fun x hx => ?_).trans ?_
  · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
    exact (sentIn_length h _ _).trans (Nat.mul_le_mul_right _ b.2.2.1)
  · rw [List.length_map, smul_eq_mul]; exact Nat.mul_le_mul_right _ (List.length_take_le ..)

theorem bare_loop (W : Words64) (r : Usize) (h : RoundOk P r.val) (he : IsSmall e (degreeOf P.terms)) (bundles)
    (hb : Listed (degreeOf P.terms) bundles (ringBundles P r.val)) (f : alloc.vec.Vec (Array Eight 8#usize)) (j : ℕ)
    (hs : s.stars.val.length < 2 ^ 59) (there : ∀ a ∈ sentZ P r.val, RingThere (degreeOf P.terms) s.points.val a.2)
    (lf : f.val.length = P.terms.slots.val) (hf : ∀ t < P.terms.slots.val, ∀ d < degreeOf P.terms,
      G (degreeOf P.terms) (f.val[t]!).val[d]! fun n => indicator P.terms.slots.val (slotG P.terms n) t (pointG _ n j) * genG _ n ^ d) :
    bundle.send_these_loop0 ⟨0#usize, bundles.len⟩ P s r bundles e f (alloc.vec.Vec.new _) ⦃ s' v =>
      Starred (degreeOf P.terms) s s' (sentZ P r.val) ∧
      Sums _ (ringBundles P r.val) v.val fun _ n c i => barePoint P s.points.val r.val j n c i ⦄ := by
  have U := @usize_big
  have c32 := cap_eq
  have l41 := bundles_length (P := P) (r := r.val)
  unfold bundle.send_these_loop0
  refine index_loop _ (fun k (z : store.Store × alloc.vec.Vec (alloc.vec.Vec U64)) => Starred (degreeOf P.terms) s z.1 (sentUpTo P r.val k) ∧
    Sums _ ((ringBundles P r.val).take k) z.2.val fun _ n c i => barePoint P s.points.val r.val j n c i) _ _ _ _ (by simp)
    ⟨starred_refl, rfl, by simp⟩ ?_ ?_
  · rintro b it it' ⟨u, v⟩ hj nx ⟨g1, g2, g3⟩
    dsimp only at g1 g2 g3
    rw [hb.length] at hj
    rw [List.length_take, min_eq_left hj.le] at g2
    simp only [bundle.send_these_loop0.body, nx, bind_tc_ok]
    refine spec_bind (hb.at b hj) ?_
    rintro ⟨n, c⟩ ⟨eb, -⟩
    have mem : (n.val, c.val) ∈ ringBundles P r.val := eb ▸ List.getElem_mem hj
    have pts := starred_points g1
    have ls := starred_length g1
    have := sentUpTo_length h b.val
    have : b.val * (16 * cap) ≤ 41 * (16 * cap) := Nat.mul_le_mul_right _ (by omega)
    refine spec_bind (ring_bundle_spec (s := u) W r n c f.deref j h he mem (by omega)
      (fun a ha => pts ▸ there a (List.mem_flatMap.2 ⟨_, mem, ha⟩)) (by simpa using lf) (by simpa using hf)) ?_
    rintro ⟨o, u'⟩ ⟨x1, x2, x3⟩
    rw [pts] at x3
    step as ⟨v', e'⟩
    refine ⟨_, rfl, ?_, by simp [e', g2]; omega, fun b' n' c' q => ?_⟩
    · rw [sentUpTo, List.take_succ_eq_append_getElem hj, List.flatMap_append, List.flatMap_singleton, eb]
      exact starred_trans g1 x2
    · have lt : b' < b.val + 1 := by have := (List.getElem?_eq_some_iff.1 q).1; rw [List.length_take] at this; omega
      rw [List.getElem?_take_of_lt lt] at q
      rcases Nat.lt_succ_iff_lt_or_eq.1 lt with d | rfl
      · have : v'.val[b']! = v.val[b']! := by rw [e']; simp_lists
        exact this ▸ g3 b' n' c' (by rwa [List.getElem?_take_of_lt d])
      · have : v'.val[b.val]! = o := by rw [e']; simp_lists
        rw [List.getElem?_eq_getElem hj, eb] at q
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj q)
        exact this ▸ ⟨x1, x3⟩
  · rintro it it' ⟨u, v⟩ nx g
    simp only [bundle.send_these_loop0.body, nx, bind_tc_ok]
    rw [hb.length, sentUpTo, List.take_length] at g
    exact (spec_ok _).2 ⟨_, rfl, g⟩

/-- The planes of a bundle with its number. -/
def planesOf (m : ℕ) (y : ℕ → (n : ℕ) → ℕ → ℕ → GR m n) (b : (ℕ × ℕ) × ℕ) : Common.Bytes := ringPlanes m b.1.1 b.1.2 (y b.2 b.1.1 b.1.2)
theorem planes_length {m : ℕ} (L : List (ℕ × ℕ)) (y : ℕ → (n : ℕ) → ℕ → ℕ → GR m n) (a : ℕ) :
    ((L.zipIdx a).flatMap (planesOf m y)).length = ringLen m L := by
  induction L generalizing a with
  | nil => rfl
  | cons b L ih => rw [List.zipIdx_cons, List.flatMap_cons, List.length_append, ih, planesOf, ringPlanes_length]; simp [ringLen]
theorem put_loop (W : Words64) {m : ℕ} {L} (hm : Degree m) (bundles) (hb : Listed m bundles L) (v : alloc.vec.Vec (alloc.vec.Vec U64)) {y}
    (hv : Sums m L v.val y) (out : alloc.vec.Vec U8) (ho : out.val.length < 2 ^ 58) :
    bundle.send_these_loop1 ⟨0#usize, bundles.len⟩ out bundles v ⦃ o =>
      bytes o.val = bytes out.val ++ L.zipIdx.flatMap (planesOf m y) ⦄ := by
  have c32 := cap_eq
  have h8 := hm.bounds.2.1
  unfold bundle.send_these_loop1
  refine index_loop _ (fun k (o : alloc.vec.Vec U8) =>
    bytes o.val = bytes out.val ++ (L.take k).zipIdx.flatMap (planesOf m y)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro b it it' o hj nx g
    rw [hb.length] at hj
    simp only [bundle.send_these_loop1.body, nx, bind_tc_ok, alloc.vec.Vec.index_slice_index]
    refine spec_bind (cell_spec v b (hv.1 ▸ hj)) ?_
    rintro _ rfl
    refine spec_bind (hb.at b hj) ?_
    rintro ⟨n, c⟩ ⟨eb, n1, n2, n3⟩
    obtain ⟨l1, l2⟩ := hv.2 b.val n.val c.val (by rw [List.getElem?_eq_getElem hj, eb])
    have big : m * c.val ≤ 8 * c.val := Nat.mul_le_mul_right _ h8
    have lo := congrArg List.length g
    rw [List.length_append, planes_length, bytes_length, bytes_length] at lo
    have small := hb.len b.val
    refine spec_bind (put_wide_spec W o _ n (by omega) (by rw [deref_val]; omega) (by omega)) fun o' ho' => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [ho', g, deref_val, pack_planes hm n1 l1, ringPlanes_congr l2, List.take_succ_eq_append_getElem hj, List.zipIdx_append,
      List.flatMap_append, List.append_assoc, eb]
    simp [min_eq_left hj.le, planesOf]
  · intro it it' o nx g
    simp only [bundle.send_these_loop1.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [hb.length, List.take_length] at g⟩

theorem sendsRings_holds : SendsRings := by
  intro W P k s r g out h hk ht ho hs there
  refine ⟨planes_length _ (fun b n c i => barePoint P s.points.val r.val k.me.val n c i +
    coverRing P.terms k r.val (bytes g.val) (ringLen _ ((ringBundles P r.val).take b)) n c i) 0, ?_⟩
  unfold bundle.send_rings
  refine spec_bind (ringSizes_holds W P r h).1 fun v hv => spec_bind (alloc.vec.Vec.is_empty_spec _ v) fun b hb => ?_
  split
  · have : ringBundles P r.val = [] := by rw [← hv]; simp_all
    exact (spec_ok _).2 ⟨by rw [sentZ, this]; exact starred_refl, by simp [ringBytesOf, this]⟩
  have hl := listed_of h v hv
  obtain ⟨t, me, a1, a2, a3, a4, a5, a6⟩ := k
  obtain rfl : t = P.terms := ht
  unfold bundle.send_these
  refine spec_bind (small_spec _ h.terms) fun e he => spec_bind (ring_factors_spec _ h.terms hk.me) fun f ⟨lf, hf⟩ => ?_
  refine spec_bind (bare_loop W r h he _ hl f me.val hs there lf hf) ?_
  rintro ⟨s', sums⟩ ⟨x1, x2⟩
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  refine spec_bind (Pₘ := fun o => Sums _ _ o.val _) (spec_bind (ring_cover_spec W _ r g hk _ hl sums.slice x2) fun o q => (spec_ok _).2 q)
    fun o ho' => spec_bind (put_loop W he.1 _ hl o ho' out ho) fun out' h' => ?_
  obtain ⟨l, e⟩ := Refine.Mldsa.each_returns (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)).zeroize
    (fun x => (spec_imp_exists (wipe_words x)).imp fun _ h => h.1) o.val
  refine spec_bind (Pₘ := fun _ => True) (by simp [alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize, e]) fun _ _ => (spec_ok _).2 ⟨x1, h'⟩

end Refine.SeedEngine.Batch.Words.Rings
